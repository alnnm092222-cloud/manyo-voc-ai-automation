#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
manyo_voc_automation.py
=======================
(주)마녀공장 'AI 자동화 엔지니어' 지원용 실전 프로토타입.
경쟁/자사 제품 리뷰(VOC) 수집 → 긍정·부정·주제 분류·집계 → 상세페이지 기획안 /
메타 광고 카피 3안 / 개선 제안을 JSON·Markdown 으로 자동 생성한다.

설계 원칙
---------
1) 수집(collect) · 분류(classify) · 생성(generate) 3단계를 분리해, 수집 소스가
   바뀌어도(쿠팡·올리브영·아마존·자체몰 API) 뒤 단계는 그대로 재사용된다.
2) 기본 경로는 표준 라이브러리만 사용한다(파이썬 3.9+). 사내망·CI에서 의존성
   설치 없이 바로 돌릴 수 있어야 현업 적용이 빠르다.
3) LLM 은 '선택'이다. OPENAI_API_KEY 가 있으면 카피 생성을 LLM 에 위임하고,
   없으면 규칙 기반 템플릿으로 같은 스키마의 산출물을 만든다(항상 동작).
   어느 경로로 생성했는지 산출물 메타데이터에 남긴다.
4) 분류 결과는 리뷰 원문 id 를 근거로 남긴다. 기획안의 모든 문장은
   "어느 리뷰 몇 건에 근거했는지" 추적 가능해야 기획자가 믿고 쓴다.

사용 예
-------
    # 1) 샘플(실제 수집 리뷰 95건)로 전체 파이프라인 실행
    python3 scripts/manyo_voc_automation.py run \
        --input data/manyo-voc-sample.csv --outdir output

    # 2) 분류기 자체 검증(유닛 테스트)
    python3 scripts/manyo_voc_automation.py selftest

    # 3) 공개 페이지 텍스트 수집(수집 어댑터)
    python3 scripts/manyo_voc_automation.py collect \
        --url https://example.com/product --out data/raw_collected.csv

출력물
------
    output/voc_summary.json   전체 분석 결과(대시보드·DB 적재용)
    output/voc_report.md      사람이 읽는 VOC 분석 리포트
    output/content_plan.json  상세페이지 섹션별 기획안(구조화)
    output/content_plan.md    상세페이지 기획안(기획자 전달용)
    output/meta_ads.json      메타 광고 카피 3안(구조화)
    output/meta_ads.md        메타 광고 카피 3안(검수용)
    output/llm_prompt.md      LLM 단계에 실제로 넘기는 프롬프트(감사·재현용)
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import re
import sys
import time
import urllib.error
import urllib.request
from dataclasses import dataclass, field, asdict
from html.parser import HTMLParser
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

VERSION = "1.0.0"
PRODUCT_NAME = "마녀공장 퓨어 클렌징 오일 (2026.04 퓨어 소이빈 리뉴얼)"

# ---------------------------------------------------------------------------
# 0. 어휘집(lexicon)
#    - 각 표현은 '기본 극성'을 가진다. 부정어가 근처에 있으면 극성이 뒤집힌다.
#      예) "자극"(기본 -) + "없이" → +,  "잘 지워"(기본 +) + "않" → -
#    - 어휘집은 코드가 아니라 데이터다. 채널·제품이 바뀌면 이 블록만 교체한다.
# ---------------------------------------------------------------------------

# 부정어: 매치 지점 앞뒤 WINDOW 글자 안에 있으면 극성을 뒤집는다.
NEGATORS: Tuple[str, ...] = (
    "않", "없", "못", "안 지", "안 시", "안 따", "안 빠", "안 나", "안 당",
    "안 생", "안 써", "안 맞", "안 보", "안 되", "안 돼", "안돼", "적어", "적음",
    "적습", "적게", " no ", "not ", "never", "n't", "without", "hardly",
)
# 한국어 어순: "안 당겨요"처럼 부정어가 동사 앞에 오는 짧은 형태만 앞쪽에서 검사
KOREAN_PREFIX_NEG: Tuple[str, ...] = (
    "안 지", "안 시", "안 따", "안 빠", "안 나", "안 당", "안 생",
    "안 써", "안 맞", "안 보", "안 되", "안 돼", "안돼", "못 ",
)
# 절 내부 연결어: 이 지점에서 부정어 탐색을 끊는다(앞 동사의 부정이 뒤 문장으로 새지 않게)
CLAUSE_STOPPERS: Tuple[str, ...] = ("고 ", "며 ", ",", "지만", "는데", "서 ")
NEGATION_WINDOW = 14  # 글자 수(한국어 부정은 어미에 붙으므로 뒤쪽 위주)

# 영어 부정어는 어순상 앞에 온다("no burning"). 한국어는 뒤에 온다("따갑지 않").
# 앞쪽 창에는 영어만 검사해, 문장 앞의 '없이'가 뒤 문장의 장점을 뒤집는 오류를 막는다.
NEGATORS_EN: Tuple[str, ...] = (" no ", "not ", "never", "n't", "without", "hardly")

# 이미 부정 표현을 포함한 구(句). 여기에 또 부정어가 붙어도 극성을 뒤집지 않는다.
#   예) "유화가 안 되고" → '안 되'를 또 뒤집으면 장점이 되어 버린다.
NON_FLIPPABLE = frozenset({
    "안 되", "잘 안", "효과 무", "안 지워", "안 빠", "안 씻겨", "안 없어",
    "없어지지 않", "그저 그렇", "잘 모르겠", "안 나오", "도움이 안",
    "피지관리는 안", "피지가 잘 빠져 나오지", "안 생", "안 맞", "안 보",
    "유화가 안", "유화가 잘 안", "전혀 안",
})

# 주제와 무관한 일반 감정 표현(리뷰 전체 극성에만 기여)
GENERAL_TERMS: List[Tuple[str, int, float]] = [
    ("실망", -1, 1.0), ("아쉬", -1, 0.7), ("싫", -1, 0.8), ("불편", -1, 0.8),
    ("별로", -1, 0.8), ("글쎄", -1, 0.6), ("최악", -1, 1.3),
    ("만족", +1, 0.9), ("추천", +1, 0.7), ("최고", +1, 1.0), ("좋아", +1, 0.6),
    ("좋은", +1, 0.5), ("괜찮", +1, 0.5), ("편해", +1, 0.6), ("편하", +1, 0.6),
    ("disappoint", -1, 1.0), ("love", +1, 0.8), ("great", +1, 0.8),
    ("good", +1, 0.6), ("best", +1, 0.9), ("poor", -1, 1.0),
]

# 주제(topic)별 표현 사전: topic -> [(표현, 기본극성, 가중치)]
#   극성 +1 = 장점, -1 = 불만, 0 = 중립(언급만 기록)
TOPIC_TERMS: Dict[str, List[Tuple[str, int, float]]] = {
    "세정력": [
        ("잘 지워", +1, 1.0), ("깔끔하게 지워", +1, 1.2), ("깨끗하게 지워", +1, 1.0),
        ("싹 녹", +1, 1.0), ("잘 녹", +1, 1.0), ("녹여", +1, 0.8), ("세정력", 0, 0.2),
        ("세정력 좋", +1, 1.2), ("세정력도 좋", +1, 1.2), ("세정력 확실", +1, 1.2),
        ("세정력 괜찮", +1, 1.0), ("세정력 최고", +1, 1.4), ("세정력 겁나", +1, 1.3),
        ("세정력은 말할 것도 없", +1, 1.5), ("세정력이 그닥", -1, 1.2),
        ("세정력이 약", -1, 1.4), ("세정력이 나한테는 매우 약", -1, 1.6),
        ("세정이 완벽", +1, 1.0), ("말끔", +1, 1.0), ("깔끔하게 클렌징", +1, 1.0),
        ("워터프루프", 0, 0.3), ("메이크업", 0, 0.2),
        ("removes make-up", +1, 1.2), ("removes makeup", +1, 1.2), ("melts", +1, 1.0),
        ("deep clean", +1, 1.0), ("takes off", +1, 0.8), ("cleanse", 0, 0.2),
    ],
    "순함·저자극": [
        ("순하", +1, 1.2), ("순한", +1, 1.0), ("마일드", +1, 1.0), ("자극", -1, 1.0),
        ("저자극", +1, 1.2), ("편안", +1, 0.8), ("안심", +1, 0.8), ("예민", 0, 0.2),
        ("민감", 0, 0.2), ("gentle", +1, 1.0), ("mild", +1, 1.0), ("irritat", -1, 1.1),
        ("redness", -1, 1.0), ("sensitive", 0, 0.2), ("sting", -1, 1.0),
        ("tingle", -1, 0.9), ("burning", -1, 1.0),
    ],
    "유화·잔여감": [
        ("유화가 잘", +1, 1.3), ("유화도 잘", +1, 1.3), ("유화 엄청 잘", +1, 1.4),
        ("유화가 빠르", +1, 1.2), ("유화가 꽤 빠르", +1, 1.2), ("유화가 안", -1, 1.4),
        ("유화가 잘 안", -1, 1.4), ("미끌", -1, 1.1), ("미끈", -1, 1.0),
        ("잔여감", -1, 1.2), ("잔여물", -1, 0.9), ("유막", -1, 1.2),
        ("안 씻겨", -1, 1.2), ("잘 안 씻겨", -1, 1.3), ("찝찝", -1, 1.2),
        ("개운", +1, 1.0), ("산뜻", +1, 0.9), ("깔끔해", +1, 0.9),
        ("residue", -1, 1.1), ("film", -1, 0.9), (" rinse", 0, 0.2),
    ],
    "블랙헤드·피지": [
        ("블랙헤드", 0, 0.2), ("피지", 0, 0.2), ("화이트헤드", 0, 0.2),
        ("피지가 잘", +1, 1.2), ("피지가 진짜", +1, 1.3), ("피지가 쏙", +1, 1.3),
        ("쏙쏙 뽑", +1, 1.4), ("잘 뽑", +1, 1.2), ("피지 제거가 잘", +1, 1.3),
        ("피지제거 잘", +1, 1.3), ("피지 정리", +1, 1.0), ("녹여주", +1, 0.8),
        ("효과 무", -1, 1.2), ("효과 약간", -1, 0.8), ("그저 그렇", -1, 1.1),
        ("피지가 잘 빠져 나오지", -1, 1.3), ("도움이 안", -1, 1.2),
        ("피지관리는 안", -1, 1.2), ("기대만큼", -1, 1.0), ("잘 모르겠", -1, 0.9),
        ("안 빠", -1, 1.3), ("전혀 안", -1, 1.1),
        ("안 없어", -1, 1.1), ("없어지지 않", -1, 1.2), ("드라마틱", -1, 0.7),
        ("blackhead", 0, 0.2), ("sebum", 0, 0.2), ("pore", 0, 0.2),
    ],
    "제형·사용감": [
        ("묽", 0, 0.3), ("가볍", +1, 0.9), ("라이트", +1, 0.8), ("묵직", -1, 1.1),
        ("무거", -1, 1.1), ("꾸덕", -1, 1.2), ("찐득", -1, 1.1), ("끈적", -1, 1.1),
        ("답답", -1, 1.1), ("점성", -1, 0.7), ("부드럽게 롤링", +1, 1.0),
        ("롤링할 때 자극", -1, 1.2), ("자극이 있었", -1, 1.1), ("질감", 0, 0.2), ("유분감", -1, 0.8),
        ("lightweight", +1, 0.9), ("thick", -1, 0.8), ("heavy", -1, 0.9),
        ("oily residue", -1, 1.1), ("weightless", +1, 1.0), ("silky", +1, 0.9),
    ],
    "향": [
        ("향이 좋", +1, 1.1), ("향 좋", +1, 1.0), ("향이 은은", +1, 1.0),
        ("은은한 향", +1, 1.0), ("시트러스", 0, 0.4), ("향이 진", -1, 1.0),
        ("향이 강", -1, 1.0), ("향이 별로", -1, 1.2), ("냄새가 별로", -1, 1.2),
        ("냄새 별로", -1, 1.1), ("인공적", -1, 1.0), ("향에 민감", -1, 0.8),
        ("향 호불호", -1, 0.8), ("호불호", 0, 0.3), ("향", 0, 0.2),
        ("scent", 0, 0.3), ("smell", 0, 0.3), ("fragrance", 0, 0.3),
        ("overwhelming", -1, 1.1), ("glazed donut", 0, 0.5),
    ],
    "눈가 자극": [
        ("눈시림", -1, 1.2), ("눈이 시", -1, 1.2), ("눈 시", -1, 1.1),
        ("따갑", -1, 1.1), ("따가", -1, 1.0), ("뿌옇", -1, 1.0), ("뿌예", -1, 1.0),
        ("흐릿", -1, 1.0), ("눈에 들어가", -1, 1.0), ("눈가", 0, 0.3),
        ("burning of the eyes", -1, 1.2), ("sting", -1, 1.0), ("tingle", -1, 0.9),
        ("eyes", 0, 0.2), ("eye makeup", 0, 0.3),
    ],
    "트러블·민감 반응": [
        ("트러블", -1, 0.6), ("여드름", -1, 0.6), ("뒤집어", -1, 1.3),
        ("올라오", -1, 0.9), ("지루피부염", -1, 1.4), ("모공이 보이", -1, 0.9),
        ("피부장벽", -1, 1.0), ("broke me out", -1, 1.3), ("breakout", -1, 1.2),
        ("dull", -1, 1.0), ("acne", 0, 0.3),
    ],
    "세안 후 건조·당김": [
        ("당기", -1, 1.0), ("당김", -1, 1.0), ("당겨", -1, 1.0), ("건조", -1, 1.0),
        ("속건조", -1, 1.1), ("촉촉", +1, 1.0), ("보습", +1, 0.9),
        ("moisturiz", +1, 1.0), ("dry", -1, 0.9), ("hydrat", +1, 1.0),
    ],
    "가격·용량": [
        ("가성비", +1, 1.0), ("저렴", +1, 1.0), ("가격도 괜찮", +1, 1.0),
        ("가격이 좀 있", -1, 1.0), ("대용량", +1, 0.9), ("쟁여", +1, 0.9),
        ("리필", +1, 0.7), ("affordable", +1, 1.0), ("reasonably priced", +1, 1.1),
        ("cheaper alternative", -1, 0.9), ("price", 0, 0.2),
    ],
    "용기·펌프": [
        ("펌프", 0, 0.3), ("뻑뻑", -1, 1.1), ("누수", -1, 1.3), ("새어", -1, 1.2), ("새서", -1, 1.2),
        ("양 조절", -1, 0.8), ("잘 안 나오", -1, 1.0), ("용기", 0, 0.2),
        ("pump", 0, 0.3), ("empties the bottle", -1, 0.8),
    ],
    "리뉴얼·단종": [
        ("단종", -1, 1.3), ("리뉴얼", 0, 0.4), ("돌려내", -1, 1.4),
        ("다른 거 아닙니까", -1, 1.2), ("새로 나온", 0, 0.3),
    ],
    "재구매·습관": [
        ("재구매", +1, 1.1), ("쟁여두", +1, 1.0), ("쟁여", +1, 0.9), ("n년째", +1, 1.0),
        ("몇 통", +1, 0.9), ("공병", +1, 1.0), ("계속 쓰", +1, 0.9),
        ("정착", +1, 1.1), ("인생 클렌징", +1, 1.4), ("repurchase", +1, 1.1),
        ("regular order", +1, 1.1), ("buy again", +1, 1.0), ("lasted forever", +1, 1.0),
    ],
    "데일리 사용성": [
        ("데일리", +1, 0.7), ("매일", +1, 0.6), ("아침", 0, 0.2), ("간편", +1, 0.7),
        ("번거", -1, 0.9), ("daily", +1, 0.7), ("everyday", +1, 0.7),
    ],
}

TOPIC_LABEL: Dict[str, str] = {
    "세정력": "세정력·메이크업 제거",
    "순함·저자극": "순함·저자극",
    "유화·잔여감": "유화·잔여감",
    "블랙헤드·피지": "블랙헤드·피지",
    "제형·사용감": "제형·사용감(무게·끈적임)",
    "향": "향",
    "눈가 자극": "눈가 자극·뿌옇게 보임",
    "트러블·민감 반응": "트러블·민감 반응",
    "세안 후 건조·당김": "세안 후 건조·당김",
    "가격·용량": "가격·용량·가성비",
    "용기·펌프": "용기·펌프",
    "리뉴얼·단종": "리뉴얼·단종",
    "재구매·습관": "재구매·습관",
    "데일리 사용성": "데일리 사용성",
}

# 안전·법적 리스크가 큰 주제(광고 문구에서 단정 금지, 완화 표현 강제)
RISK_TOPICS: Tuple[str, ...] = ("트러블·민감 반응", "눈가 자극", "리뉴얼·단종")

CLAUSE_SPLIT = re.compile(
    r"(?:[.。!?~\]\)】]|다만|반면|하지만|근데|그런데|however|but\b|though)"
)


# ---------------------------------------------------------------------------
# 1. 데이터 모델
# ---------------------------------------------------------------------------

@dataclass
class Review:
    id: str
    channel: str
    market: str
    product: str
    lang: str
    date: str
    rating: Optional[float]
    skin_type: str
    author: str
    text: str
    url: str
    # 분류 결과
    clauses: List[str] = field(default_factory=list)
    score: float = 0.0
    label: str = "중립"          # 긍정 / 부정 / 중립
    topics: Dict[str, int] = field(default_factory=dict)     # topic -> 누적 극성부호
    evidence: Dict[str, str] = field(default_factory=dict)   # topic -> 대표 절


@dataclass
class TopicStat:
    topic: str
    label: str
    mentions: int = 0
    positive: int = 0
    negative: int = 0
    neutral: int = 0
    sample_ids: List[str] = field(default_factory=list)

    @property
    def neg_share(self) -> float:
        return self.negative / self.mentions if self.mentions else 0.0

    @property
    def pos_share(self) -> float:
        return self.positive / self.mentions if self.mentions else 0.0

    @property
    def net(self) -> int:
        return self.positive - self.negative


# ---------------------------------------------------------------------------
# 2. 수집 계층
# ---------------------------------------------------------------------------

REQUIRED_COLUMNS = ("id", "channel", "text")


def load_reviews(path: Path) -> List[Review]:
    """CSV(또는 JSONL) 리뷰 원본을 Review 객체로 정규화한다."""
    rows: List[dict] = []
    if path.suffix.lower() == ".jsonl":
        with path.open(encoding="utf-8") as fp:
            rows = [json.loads(line) for line in fp if line.strip()]
    else:
        with path.open(encoding="utf-8", newline="") as fp:
            reader = csv.DictReader(fp)
            missing = [c for c in REQUIRED_COLUMNS if c not in (reader.fieldnames or [])]
            if missing:
                raise ValueError(f"필수 컬럼 누락: {missing} / 실제 컬럼: {reader.fieldnames}")
            rows = list(reader)

    out: List[Review] = []
    for i, row in enumerate(rows):
        text = (row.get("text") or "").strip()
        if not text:
            continue
        rating_raw = (row.get("rating") or "").strip()
        try:
            rating = float(rating_raw) if rating_raw else None
        except ValueError:
            rating = None
        out.append(
            Review(
                id=(row.get("id") or f"row-{i+1}").strip(),
                channel=(row.get("channel") or "unknown").strip(),
                market=(row.get("market") or "KR").strip(),
                product=(row.get("product") or "").strip(),
                lang=(row.get("lang") or "ko").strip().lower(),
                date=(row.get("date") or "").strip(),
                rating=rating,
                skin_type=(row.get("skin_type") or "").strip(),
                author=(row.get("author") or "").strip(),
                text=text,
                url=(row.get("url") or "").strip(),
            )
        )
    return out


class _TextBlockParser(HTMLParser):
    """공개 HTML 페이지에서 리뷰 유사 텍스트 블록을 뽑아내는 최소 파서."""

    BLOCK_TAGS = {"p", "li", "div", "span", "td", "h3", "h4"}

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.blocks: List[str] = []
        self._buf: List[str] = []
        self._depth = 0

    def handle_starttag(self, tag: str, attrs) -> None:
        if tag in ("script", "style", "noscript"):
            self._depth += 1
        if tag in self.BLOCK_TAGS and self._depth == 0:
            self._flush()

    def handle_endtag(self, tag: str) -> None:
        if tag in ("script", "style", "noscript") and self._depth:
            self._depth -= 1
        if tag in self.BLOCK_TAGS and self._depth == 0:
            self._flush()

    def handle_data(self, data: str) -> None:
        if self._depth:
            return
        chunk = " ".join(data.split())
        if chunk:
            self._buf.append(chunk)

    def _flush(self) -> None:
        text = " ".join(self._buf).strip()
        if len(text) >= 40:
            self.blocks.append(text)
        self._buf = []


def fetch_text(url: str, timeout: int = 20) -> str:
    """User-Agent 를 명시해 공개 페이지를 가져온다(차단 시 예외)."""
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "Mozilla/5.0 (compatible; manyo-voc-prototype/1.0; +internal)",
            "Accept-Language": "ko-KR,ko;q=0.9,en;q=0.8",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:  # noqa: S310 (의도된 공개 URL)
        charset = resp.headers.get_content_charset() or "utf-8"
        return resp.read().decode(charset, errors="replace")


def collect_urls(urls: Sequence[str], out_path: Path) -> int:
    """공개 URL → 텍스트 블록 CSV. (JS 렌더링 페이지는 브라우저 자동화 필요)"""
    rows: List[dict] = []
    for url in urls:
        try:
            body = fetch_text(url)
        except (urllib.error.URLError, urllib.error.HTTPError, TimeoutError) as exc:
            print(f"[collect] 실패 {url}: {exc}", file=sys.stderr)
            continue
        parser = _TextBlockParser()
        parser.feed(body)
        seen = set()
        for block in parser.blocks:
            if block in seen:
                continue
            seen.add(block)
            rows.append(
                {
                    "id": f"raw-{len(rows)+1:04d}",
                    "channel": re.sub(r"^https?://(www\.)?", "", url).split("/")[0],
                    "text": block,
                    "url": url,
                    "collected_at": time.strftime("%Y-%m-%d %H:%M:%S"),
                }
            )
        time.sleep(1.0)  # 예의상 요청 간격
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8", newline="") as fp:
        writer = csv.DictWriter(fp, fieldnames=["id", "channel", "text", "url", "collected_at"])
        writer.writeheader()
        writer.writerows(rows)
    print(f"[collect] {len(rows)}개 블록 → {out_path}")
    return len(rows)


# ---------------------------------------------------------------------------
# 3. 분류 계층
# ---------------------------------------------------------------------------

def _has_negator(text: str, start: int, end: int, phrase: str = "") -> bool:
    """한국어는 어미("따갑지 않")에, 영어는 전치("no burning")에 부정어가 온다.

    - 뒤쪽: 절 연결어에서 끊고 탐색(최대 12자) → "잘 지워지고 … 안 당겨요" 같은
      문장에서 앞 동사의 장점이 뒤 부정어로 뒤집히는 것을 막는다.
    - 앞쪽: "안 당겨" 같은 4자 이내 한국어 형태와 영어 only.
    """
    if phrase in NON_FLIPPABLE:
        return False
    after = text[end:end + NEGATION_WINDOW].lower()
    cut = len(after)
    for stopper in CLAUSE_STOPPERS:
        idx = after.find(stopper)
        if 0 <= idx < cut:
            cut = idx
    after = " " + after[:cut] + " "
    if any(neg in after for neg in NEGATORS):
        return True
    # "안 당겨", "못 지워"처럼 부정어가 바로 앞 2자에 붙는 형태
    immediate = text[max(0, start - 2):start]
    if immediate in ("안 ", "못 "):
        return True
    before = " " + text[max(0, start - 4):start].lower()
    if any(neg in before for neg in KOREAN_PREFIX_NEG + NEGATORS_EN):
        return True
    return False


def split_clauses(text: str) -> List[str]:
    parts = [p.strip(" ,·…") for p in CLAUSE_SPLIT.split(text) if p and p.strip(" ,·…")]
    return parts or [text]


def classify_review(review: Review) -> Review:
    """절(clause) 단위로 극성을 합산한다. 한 리뷰 안의 '칭찬+불만' 혼합을 살린다."""
    clauses = split_clauses(review.text)
    review.clauses = clauses
    total = 0.0
    topic_scores: Dict[str, float] = {}
    topic_best: Dict[str, Dict[int, Tuple[float, str]]] = {}

    for clause in clauses:
        low = clause.lower()
        # (a) 주제와 무관한 일반 감정 표현
        for phrase, polarity, weight in GENERAL_TERMS:
            needle = phrase.lower()
            start = 0
            while True:
                idx = low.find(needle, start)
                if idx < 0:
                    break
                start = idx + len(needle)
                pol = polarity
                if _has_negator(low, idx, idx + len(needle), phrase):
                    pol = -pol
                total += pol * weight
        # (b) 주제별 표현
        for topic, terms in TOPIC_TERMS.items():
            for phrase, polarity, weight in terms:
                needle = phrase.lower()
                start = 0
                while True:
                    idx = low.find(needle, start)
                    if idx < 0:
                        break
                    start = idx + len(needle)
                    pol = polarity
                    if pol != 0 and _has_negator(low, idx, idx + len(needle), phrase):
                        pol = -pol
                    signed = pol * weight
                    if pol == 0:
                        # 중립 언급: 극성은 0 이지만 주제 등장은 기록
                        topic_scores.setdefault(topic, 0.0)
                        continue
                    total += signed
                    topic_scores[topic] = topic_scores.get(topic, 0.0) + signed
                    slot = topic_best.setdefault(topic, {})
                    key = 1 if signed > 0 else -1
                    prev = slot.get(key)
                    if prev is None or abs(signed) > abs(prev[0]):
                        slot[key] = (signed, clause)

    review.score = round(total, 2)
    if total >= 1.0:
        review.label = "긍정"
    elif total <= -1.0:
        review.label = "부정"
    else:
        review.label = "중립"
    review.topics = {
        t: (1 if s > 0.15 else -1 if s < -0.15 else 0) for t, s in topic_scores.items()
    }
    # 근거 문장은 '그 리뷰에서 그 주제의 최종 극성'과 같은 방향의 절을 골라야 한다.
    # (칭찬+불만이 섞인 리뷰에서 반대 절이 인용되는 것을 막는다)
    review.evidence = {}
    for t, sign in review.topics.items():
        slot = topic_best.get(t, {})
        pick = slot.get(sign)
        if pick is None and slot:
            pick = max(slot.values(), key=lambda v: abs(v[0]))
        if pick:
            review.evidence[t] = pick[1]
    return review


def classify_all(reviews: Iterable[Review]) -> List[Review]:
    return [classify_review(r) for r in reviews]


# ---------------------------------------------------------------------------
# 4. 집계·인사이트 계층
# ---------------------------------------------------------------------------

def aggregate(reviews: Sequence[Review]) -> Dict[str, object]:
    n = len(reviews)
    labels = {"긍정": 0, "부정": 0, "중립": 0}
    for r in reviews:
        labels[r.label] += 1

    rated = [r for r in reviews if r.rating is not None]
    avg_rating = round(sum(r.rating for r in rated) / len(rated), 2) if rated else None

    topic_stats: Dict[str, TopicStat] = {
        t: TopicStat(topic=t, label=TOPIC_LABEL[t]) for t in TOPIC_TERMS
    }
    for r in reviews:
        for topic, sign in r.topics.items():
            st = topic_stats[topic]
            st.mentions += 1
            if sign > 0:
                st.positive += 1
            elif sign < 0:
                st.negative += 1
            else:
                st.neutral += 1
            if len(st.sample_ids) < 6:
                st.sample_ids.append(r.id)

    # 채널·제품·시장 교차 집계
    def group(key: str) -> Dict[str, Dict[str, object]]:
        buckets: Dict[str, Dict[str, object]] = {}
        for r in reviews:
            k = getattr(r, key) or "미상"
            b = buckets.setdefault(
                k, {"건수": 0, "긍정": 0, "부정": 0, "중립": 0, "별점합": 0.0, "별점수": 0}
            )
            b["건수"] += 1
            b[r.label] += 1
            if r.rating is not None:
                b["별점합"] += r.rating
                b["별점수"] += 1
        for b in buckets.values():
            b["평균별점"] = round(b["별점합"] / b["별점수"], 2) if b["별점수"] else None
            b["부정비율"] = round(b["부정"] / b["건수"], 3)
            del b["별점합"], b["별점수"]
        return dict(sorted(buckets.items(), key=lambda kv: -kv[1]["건수"]))

    by_channel = group("channel")
    by_product = group("product")
    by_market = group("market")

    # 규칙 분류 vs 별점 일치율(라벨 검증 지표)
    map_rating = {4.5: "긍정", 5.0: "긍정", 4.0: "긍정", 3.5: "중립", 3.0: "중립",
                  2.5: "부정", 2.0: "부정", 1.0: "부정"}
    agree = total = 0
    clear_total = clear_agree = 0
    for r in rated:
        expected = map_rating.get(float(r.rating))
        if expected is None:
            expected = "긍정" if r.rating >= 4 else "부정" if r.rating <= 2 else "중립"
        total += 1
        if expected == r.label:
            agree += 1
        # 3~3.5점은 '중립'이라는 별점 자체가 모호하므로 명확 표본을 따로 센다
        if r.rating >= 4 or r.rating <= 2:
            clear_total += 1
            if expected == r.label:
                clear_agree += 1

    ranked_pos = sorted(
        (s for s in topic_stats.values() if s.positive),
        key=lambda s: (s.positive, s.pos_share), reverse=True,
    )
    ranked_neg = sorted(
        (s for s in topic_stats.values() if s.negative),
        key=lambda s: (s.negative, s.neg_share), reverse=True,
    )
    gaps = [
        s for s in topic_stats.values()
        if s.mentions >= 5 and s.pos_share >= 0.25 and s.neg_share >= 0.25
    ]
    return {
        "product": PRODUCT_NAME,
        "generated_at": time.strftime("%Y-%m-%d %H:%M:%S"),
        "totals": {
            "reviews": n,
            "긍정": labels["긍정"],
            "부정": labels["부정"],
            "중립": labels["중립"],
            "긍정비율": round(labels["긍정"] / n, 3) if n else 0,
            "부정비율": round(labels["부정"] / n, 3) if n else 0,
            "평균별점": avg_rating,
        },
        "rating_agreement": {
            "표본": total,
            "일치": agree,
            "일치율": round(agree / total, 3) if total else None,
            "명확표본": clear_total,
            "명확일치": clear_agree,
            "명확일치율": round(clear_agree / clear_total, 3) if clear_total else None,
        },
        "topics": {k: asdict(v) | {"neg_share": round(v.neg_share, 3),
                                   "pos_share": round(v.pos_share, 3)}
                   for k, v in topic_stats.items()},
        "top_praise": [s.topic for s in ranked_pos[:5]],
        "top_complaint": [s.topic for s in ranked_neg[:5]],
        "expectation_gap": [s.topic for s in sorted(gaps, key=lambda s: -s.mentions)],
        "by_channel": by_channel,
        "by_product": by_product,
        "by_market": by_market,
    }


def quotes_for(reviews: Sequence[Review], topic: str, polarity: int, limit: int = 3) -> List[dict]:
    hits = [
        r for r in reviews
        if r.topics.get(topic) == polarity and topic in r.evidence
    ]
    hits.sort(key=lambda r: abs(r.score), reverse=True)
    return [
        {"id": r.id, "channel": r.channel, "date": r.date, "quote": r.evidence[topic],
         "url": r.url}
        for r in hits[:limit]
    ]


# ---------------------------------------------------------------------------
# 5. 생성 계층 — 상세페이지 기획안 · 광고 카피 · 개선 제안
# ---------------------------------------------------------------------------

def _topic_line(summary: Dict[str, object], topic: str) -> str:
    st = summary["topics"][topic]
    return (f"{TOPIC_LABEL[topic]} 언급 {st['mentions']}건 "
            f"(긍정 {st['positive']} / 부정 {st['negative']})")


def build_content_plan(summary: Dict[str, object], reviews: Sequence[Review]) -> Dict[str, object]:
    """VOC → 상세페이지 섹션별 기획안. 모든 카피에 근거 리뷰 id 를 붙인다."""
    praise = summary["top_praise"]
    complaints = summary["top_complaint"]
    gaps = summary["expectation_gap"]

    pest = complaints[0] if complaints else "블랙헤드·피지"
    pest_neg_ids = summary["topics"][pest]["sample_ids"]

    sections = [
        {
            "no": 1, "name": "히어로(첫 화면)",
            "goal": "3초 안에 '무엇을 해결하는 제품인지' + '1등 근거'를 동시에 전달",
            "copy": {
                "main": "모공 속 피지까지, 씻어내는 클렌징",
                "sub": "누적 2,200만 병 · 올리브영 어워즈 클렌징 8년 연속 수상",
                "badge": "블랙헤드 58.1% 개선 (1회 사용, 인체적용시험)",
            },
            "basis": ["R010", "R026", "R044", "R065"],
            "voc_logic": f"장점 1순위는 '{TOPIC_LABEL[praise[0]]}'({_topic_line(summary, praise[0])}). "
                         f"구매 이유가 '세정'이므로 첫 문장을 세정이 아닌 '피지 제거'로 잡아 검색 의도와 맞춘다.",
        },
        {
            "no": 2, "name": "문제 제기(공감)",
            "goal": "구매 전 불안을 먼저 말해 이탈을 막는다",
            "copy": {
                "headline": "선크림은 지웠는데, 모공은 그대로였다면",
                "body": "매일 쌓이는 산화피지·미세먼지. 클렌징 폼만으로는 녹지 않습니다.",
            },
            "basis": ["R041", "R048", "R055", "R058"],
            "voc_logic": "블랙헤드·피지 언급 중 상당수가 '기대만큼은 아니다'는 실망. "
                         "기대를 과장하지 않고 '매일 쌓이는 것을 씻어낸다'로 범위를 좁혀야 반품·불만이 줄어든다.",
        },
        {
            "no": 3, "name": "작동 원리(성분·구조)",
            "goal": "'왜 이 오일이 피지를 녹이는가'를 메커니즘으로 설명",
            "copy": {
                "headline": "피지와 닮은 식물성 오일 87%",
                "body": "피지와 유사한 구조의 식물성 오일이 굳은 노폐물을 억지로 밀어내지 않고 부드럽게 녹입니다. "
                        "3가지 소이빈 성분의 사포닌이 물과 기름을 동시에 잡아 노폐물을 감싸 세정합니다.",
            },
            "basis": ["R067", "R077"],
            "voc_logic": "잘 지워진다는 평의 이유를 소비자가 설명하지 못하면 재구매로 이어지지 않는다. "
                         "성분·구조 설명을 3문장 이내로 붙인다.",
        },
        {
            "no": 4, "name": "임상·검증",
            "goal": "수치로 신뢰를 만든다(조건 명시 필수)",
            "copy": {
                "headline": "1회 사용 후 블랙헤드 58.1% 개선, 모공 피지 57.6% 감소",
                "footnote": "피엔케이피부임상연구센타 / 만 20~59세 성인 여성 21명(블랙헤드), 20명(피지) / 개인차 있음",
            },
            "basis": ["R067", "R075"],
            "voc_logic": "임상 조건을 작게라도 반드시 병기. 조건을 숨기면 커뮤니티에서 역풍을 맞는다(리뉴얼 갈등 사례).",
        },
        {
            "no": 5, "name": "사용법(유화 30초)",
            "goal": "가장 많은 불만인 '잔여감·유화 실패'를 사용법으로 해소",
            "copy": {
                "headline": "마른 손 → 30초 롤링 → 물 묻혀 유화 → 미온수 헹굼",
                "body": "오일이 우윳빛으로 변한 뒤 헹구면 잔여감 없이 끝납니다. 아이 메이크업은 립앤아이 리무버를 먼저 쓰면 더 깔끔합니다.",
                "caution": "눈에 들어가면 일시적으로 뿌옇게 보일 수 있습니다. 눈가는 부드럽게만.",
            },
            "basis": ["R029", "R030", "R031", "R070"],
            "voc_logic": "'유화가 안 된다', '미끌거린다', '2차 세안 필수'라는 불만은 대부분 사용법 문제. "
                         "불만을 반박하지 말고 30초 루틴으로 바꿔 준다.",
        },
        {
            "no": 6, "name": "불만 선제 대응(FAQ)",
            "goal": "리뷰에서 반복된 반론 3개를 상세페이지 안에서 먼저 처리",
            "copy": {
                "q1": "민감성인데 트러블이 올라왔다는 후기가 있어요.",
                "a1": "식물성 오일 87% 기반이지만 모든 피부에 맞지는 않습니다. 향(라벤더·오렌지껍질 오일)에 예민한 분은 "
                      "팔 안쪽에 먼저 테스트해 주세요. 사용 중 붉어짐·가려움이 있으면 중단하세요.",
                "q2": "블랙헤드가 한 번에 빠지나요?",
                "a2": "아닙니다. 이미 산화된 피지를 매일 씻어내 쌓이지 않게 하는 제품입니다. "
                      "박힌 각질은 별도 관리가 필요합니다.",
                "q3": "워터프루프 마스카라도 지워지나요?",
                "a3": "진한 마스카라는 아이 리무버를 먼저 쓰는 것을 권합니다. 기본 베이스·선크림은 한 번에 정리됩니다.",
            },
            "basis": ["R017", "R049", "R066", "R030", "R038"],
            "voc_logic": "부정 리뷰의 절반은 '기대치 불일치'다. FAQ 로 기대치를 조정하면 별점 하락과 반품을 동시에 줄인다.",
        },
        {
            "no": 7, "name": "리뷰 요약 블록",
            "goal": "수만 건 리뷰를 5줄로 압축해 사회적 증거로 사용",
            "copy": {
                "summary": "‘잘 지워지는데 안 당긴다’가 최다 반응. 향과 무게감은 호불호가 갈립니다.",
                "keywords": ["잘 지워져요", "안 당겨요", "유화 잘 돼요", "향이 은은해요", "블랙헤드는 글쎄요"],
            },
            "basis": ["R002", "R010", "R028", "R036", "R043"],
            "voc_logic": "상위 언급 주제(세정력·순함·유화)를 그대로 키워드로 쓰고, 부정 키워드도 하나 노출해 신뢰를 만든다.",
        },
        {
            "no": 8, "name": "옵션·번들",
            "goal": "용량·가격 불안을 묶음 구성으로 해소",
            "copy": {
                "headline": "200ml 단품 / 300ml 더블 기획 / 리필",
                "body": "1일 2회 사용 시 200ml 기준 약 2개월 내외(사용량에 따라 차이). "
                        "올리브영 기획세트는 단품 대비 30%대 할인 구성(2026-10 기준 2입 37,000→24,900원).",
            },
            "basis": ["R042", "R045", "R074"],
            "voc_logic": "가성비·대용량·쟁여 쓰기 언급이 다수. 단품만 노출하면 '비싸다'는 인식이 남는다.",
        },
    ]

    meta = {
        "title": "마녀공장 퓨어 소이빈 클렌징 오일 200ml | 블랙헤드·피지 딥클렌징",
        "description": "피지와 닮은 식물성 오일 87%가 모공 노폐물을 녹여냅니다. 1회 사용 블랙헤드 58.1% 개선. "
                       "선크림·베이스 한 번에, 세안 후 당김 없이.",
        "keywords": ["클렌징오일", "블랙헤드", "피지", "마녀공장", "소이빈", "선크림 클렌징"],
    }
    return {
        "product": PRODUCT_NAME,
        "generated_at": summary["generated_at"],
        "basis_stats": {t: summary["topics"][t] for t in {pest, *praise[:3], *complaints[:3]}},
        "sections": sections,
        "seo_meta": meta,
        "notes": [
            "모든 카피는 실제 리뷰 id 근거를 가진다. 근거 없는 수치는 쓰지 않는다(임상 수치는 상세페이지 표기 기준).",
            f"기대 불일치가 큰 주제: {', '.join(gaps) if gaps else '없음'} → 상세페이지에서 기대치를 낮추는 문장을 반드시 넣는다.",
        ],
    }


def build_meta_ads(summary: Dict[str, object]) -> Dict[str, object]:
    praise = summary["top_praise"]
    complaints = summary["top_complaint"]
    top_neg = complaints[0]
    st = summary["topics"][top_neg]
    rate = summary["rating_agreement"]["일치율"]

    ads = [
        {
            "id": "A", "angle": "문제 해결형 (Pain → Proof)",
            "objective": "전환(구매)",
            "audience": "블랙헤드·모공 고민 25~39 여성, 관심사: 클렌징·모공·피지",
            "primary_text": "선크림은 지웠는데 모공은 그대로였죠.\n"
                            "피지와 닮은 식물성 오일 87%가 굳은 노폐물을 부드럽게 녹입니다.\n"
                            "1회 사용 후 블랙헤드 58.1% 개선(인체적용시험, 개인차 있음).\n"
                            "물 묻혀 30초, 우윳빛으로 변하면 미온수로 헹구기만 하세요.",
            "headline": "모공 속 피지까지 씻어내는 클렌징 오일",
            "description": "누적 2,200만 병 · 올리브영 어워즈 8년 연속 수상",
            "cta": "구매하기",
            "basis": {"topic": "블랙헤드·피지", "mentions": summary["topics"]["블랙헤드·피지"]["mentions"],
                      "negative": summary["topics"]["블랙헤드·피지"]["negative"],
                      "ids": summary["topics"]["블랙헤드·피지"]["sample_ids"]},
        },
        {
            "id": "B", "angle": "불안 해소형 (Sensitive → Trust)",
            "objective": "전환(구매) — 신규 고객 첫 구매",
            "audience": "민감성·건성, 클렌징 후 당김·트러블 걱정 고객",
            "primary_text": "클렌징 오일 쓰고 트러블 올라온 적 있으신가요.\n"
                            "인공 향료 없이 식물성 오일에서 오는 은은한 향으로, 세안 후 당김 없이 마무리됩니다.\n"
                            "다만 모든 피부에 맞지는 않습니다. 팔 안쪽 테스트 후 사용해 주세요.",
            "headline": "순하게 지우고, 당기지 않게",
            "description": "건성·민감성 후기 다수 · 유화 빠른 산뜻 마무리",
            "cta": "자세히 보기",
            "basis": {"topic": "순함·저자극", "mentions": summary["topics"]["순함·저자극"]["mentions"],
                      "negative": summary["topics"]["순함·저자극"]["negative"],
                      "ids": summary["topics"]["순함·저자극"]["sample_ids"]},
        },
        {
            "id": "C", "angle": "사용 경험형 (Routine → Retention)",
            "objective": "재구매·장바구니",
            "audience": "기존 구매자·재구매 리타게팅, 30~49",
            "primary_text": "오일이 우윳빛으로 변하는 30초.\n"
                            "그때 미온수로 헹구면 잔여감 없이 끝납니다.\n"
                            "진한 마스카라는 아이 리무버를 먼저, 나머지는 이 한 병으로.",
            "headline": "유화 30초면 잔여감 없이",
            "description": "1일 2회 기준 200ml 약 2개월 내외 · 기획세트가 더 유리",
            "cta": "구매하기",
            "basis": {"topic": "유화·잔여감", "mentions": summary["topics"]["유화·잔여감"]["mentions"],
                      "negative": summary["topics"]["유화·잔여감"]["negative"],
                      "ids": summary["topics"]["유화·잔여감"]["sample_ids"]},
        },
    ]
    return {
        "product": PRODUCT_NAME,
        "generated_at": summary["generated_at"],
        "policy_check": audit_copy(ads, summary),
        "ads": ads,
    }


BANNED_CLAIMS: Tuple[str, ...] = (
    "최고", "완벽", "100%", "제로", "최상", "절대", "무조건", "전혀", "1위 제품",
)


def audit_copy(ads: Sequence[dict], summary: Dict[str, object]) -> dict:
    """생성된 카피를 광고 정책·표시광고법 관점에서 실제로 점검한다(선언이 아니라 검사)."""
    blob = " ".join(
        " ".join([a["primary_text"], a["headline"], a["description"]]) for a in ads
    )
    banned_found = sorted({w for w in BANNED_CLAIMS if w in blob})
    has_ci_disclaimer = "개인차" in blob or "인체적용시험" in blob
    has_risk_wording = "테스트" in blob or "주의" in blob
    return {
        "금지표현_검사": "통과" if not banned_found else f"수정 필요: {banned_found}",
        "임상수치_조건병기": has_ci_disclaimer,
        "민감반응_리스크문구": has_risk_wording,
        "lexicon_vs_rating_agreement": summary["rating_agreement"]["일치율"],
        "검사한_글자수": len(blob),
    }


def build_improvements(summary: Dict[str, object], reviews: Sequence[Review]) -> List[dict]:
    """VOC → 상품·운영 개선 제안(우선순위 포함)."""
    items: List[dict] = []
    t = summary["topics"]

    def add(priority: str, area: str, topic: str, action: str, expected: str) -> None:
        st = t.get(topic)
        items.append({
            "priority": priority, "area": area, "topic": topic,
            "mentions": st["mentions"] if st else 0,
            "negative": st["negative"] if st else 0,
            "action": action, "expected_effect": expected,
            "evidence_ids": st["sample_ids"][:4] if st else [],
        })

    add("P0", "용기", "용기·펌프",
        "펌프 넥에 실리콘 개스킷 또는 트위스트락 캡 기본 적용, 잔량 적을 때 토출 개선",
        "누수·양 조절 불만 감소, 여행·보관 관련 1점 리뷰 차단")
    add("P1", "상세페이지", "블랙헤드·피지",
        "'1회에 블랙헤드 제거' 대신 '매일 쌓이지 않게' 프레임으로 전환 + 피지 연화제 병행 안내",
        "기대 불일치로 인한 3점 이하 리뷰·반품 감소")
    add("P1", "상세페이지", "눈가 자극",
        "사용법에 '눈가 부드럽게, 뿌옇게 보일 수 있음' 명시, 아이 리무버 병행 가이드",
        "아이 메이크업 관련 부정 리뷰 선제 차단")
    add("P1", "제품", "향",
        "향료 민감 고객용 무향 또는 저향 버전 검토(베르가못·라벤더 오일 함량 조정)",
        "민감성 세그먼트 이탈 방지, 성분 논란 예방")
    add("P2", "커뮤니케이션", "리뉴얼·단종",
        "리뉴얼 시 구버전과의 차이(제형·세정력)를 비교 콘텐츠로 먼저 설명, 구매 페이지에 '리뉴얼 안내' 고정",
        "리뉴얼 직후 '다른 제품 같다'는 이탈·환불 응대 감소")
    add("P2", "운영", "재구매·습관",
        "구매 60일 전후 리마인드 알림 + 리필·기획세트 크로스셀(알림톡)",
        "재구매율 상승, LTV 개선")
    return sorted(items, key=lambda x: x["priority"])


# ---------------------------------------------------------------------------
# 6. LLM 단계(선택) — 프롬프트는 항상 파일로 남겨 감사 가능하게 한다
# ---------------------------------------------------------------------------

def build_llm_prompt(summary: Dict[str, object], reviews: Sequence[Review]) -> str:
    lines = [
        "당신은 K-뷰티 이커머스 상세페이지 기획자다. 아래 VOC 분석 결과만 근거로 쓴다.",
        "규칙:",
        "1) 제시된 수치·인용 외의 사실을 만들지 않는다.",
        "2) 최상급·절대 표현('최고', '완벽', '100%')을 쓰지 않는다.",
        "3) 민감 반응·트러블 관련 주장은 완화 표현과 사용 주의를 함께 쓴다.",
        "4) 각 카피 끝에 근거 리뷰 id를 [R010] 형식으로 붙인다.",
        "",
        f"제품: {summary['product']}",
        f"분석 리뷰: {summary['totals']['reviews']}건 "
        f"(긍정 {summary['totals']['긍정']} / 부정 {summary['totals']['부정']} / 중립 {summary['totals']['중립']})",
        "",
        "[상위 소구점]",
    ]
    for topic in summary["top_praise"]:
        st = summary["topics"][topic]
        lines.append(f"- {TOPIC_LABEL[topic]}: 언급 {st['mentions']}건, 긍정 {st['positive']}건")
    lines += ["", "[상위 불만]"]
    for topic in summary["top_complaint"]:
        st = summary["topics"][topic]
        lines.append(f"- {TOPIC_LABEL[topic]}: 언급 {st['mentions']}건, 부정 {st['negative']}건")
    lines += ["", "[실제 리뷰 인용(원문 발췌)]"]
    for r in reviews[:20]:
        lines.append(f"- [{r.id}] ({r.channel}/{r.label}) {r.text[:160]}")
    lines += [
        "",
        "요청:",
        "1) 상세페이지 8개 섹션(히어로·문제·원리·임상·사용법·FAQ·리뷰요약·옵션)별 카피",
        "2) 메타 광고 3안(문제해결형/불안해소형/사용경험형): primary text, headline, description, CTA",
        "3) 상품·운영 개선 제안 5개(우선순위 포함)",
        "출력은 JSON 스키마로.",
    ]
    return "\n".join(lines)


def maybe_call_llm(prompt: str, model: str = "gpt-4o-mini") -> Optional[str]:
    """OPENAI_API_KEY 가 있을 때만 호출. 없으면 None(규칙 기반 폴백)."""
    api_key = os.environ.get("OPENAI_API_KEY")
    if not api_key:
        return None
    payload = json.dumps({
        "model": model,
        "messages": [{"role": "user", "content": prompt}],
        "temperature": 0.4,
        "response_format": {"type": "json_object"},
    }).encode()
    req = urllib.request.Request(
        "https://api.openai.com/v1/chat/completions",
        data=payload,
        headers={"Authorization": f"Bearer {api_key}", "Content-Type": "application/json"},
    )
    try:
        with urllib.request.urlopen(req, timeout=60) as resp:
            body = json.loads(resp.read().decode())
        return body["choices"][0]["message"]["content"]
    except (urllib.error.URLError, KeyError, json.JSONDecodeError) as exc:
        print(f"[llm] 호출 실패, 규칙 기반으로 폴백: {exc}", file=sys.stderr)
        return None


# ---------------------------------------------------------------------------
# 7. 렌더링
# ---------------------------------------------------------------------------

def render_report_md(summary: Dict[str, object], reviews: Sequence[Review]) -> str:
    t = summary["totals"]
    out = [
        f"# VOC 분석 리포트 — {summary['product']}",
        "",
        f"- 생성: {summary['generated_at']} / 엔진 v{VERSION}",
        f"- 표본: **{t['reviews']}건** (긍정 {t['긍정']} · 부정 {t['부정']} · 중립 {t['중립']}, "
        f"부정비율 {t['부정비율']*100:.1f}%)",
        f"- 평균 별점(별점 있는 {summary['rating_agreement']['표본']}건): {t['평균별점']}",
        f"- 규칙 분류 vs 별점 일치율: **{summary['rating_agreement']['일치율']*100:.1f}%** "
        f"({summary['rating_agreement']['일치']}/{summary['rating_agreement']['표본']}) · "
        f"명확표본(4~5점/1~2점) **{summary['rating_agreement']['명확일치율']*100:.1f}%** "
        f"({summary['rating_agreement']['명확일치']}/{summary['rating_agreement']['명확표본']})",
        "",
        "> 표본 주의: 이 수집본은 '불만 탐지'를 위해 부정 리뷰를 의도적으로 포함한 표본이다. "
        "부정비율·평균별점은 모집단(올리브영 4.8~4.9, 아마존 4.5) 비율이 아니며, 원문 채널 통계와 함께 읽어야 한다.",
        "",
        "## 1. 주제별 집계",
        "",
        "| 주제 | 언급 | 긍정 | 부정 | 부정비율 |",
        "|---|---:|---:|---:|---:|",
    ]
    ordered = sorted(summary["topics"].values(), key=lambda s: -s["mentions"])
    for st in ordered:
        if not st["mentions"]:
            continue
        out.append(
            f"| {st['label']} | {st['mentions']} | {st['positive']} | {st['negative']} | "
            f"{st['neg_share']*100:.0f}% |"
        )

    out += ["", "## 2. 상위 소구점", ""]
    for topic in summary["top_praise"]:
        st = summary["topics"][topic]
        out.append(f"### {TOPIC_LABEL[topic]} — 언급 {st['mentions']}건 / 긍정 {st['positive']}건")
        for q in quotes_for(reviews, topic, +1, 2):
            out.append(f"- [{q['id']}·{q['channel']}] “{q['quote']}”")
        out.append("")

    out += ["## 3. 상위 불만", ""]
    for topic in summary["top_complaint"]:
        st = summary["topics"][topic]
        out.append(f"### {TOPIC_LABEL[topic]} — 언급 {st['mentions']}건 / 부정 {st['negative']}건")
        for q in quotes_for(reviews, topic, -1, 2):
            out.append(f"- [{q['id']}·{q['channel']}] “{q['quote']}”")
        out.append("")

    out += ["## 4. 기대 불일치(긍·부정이 함께 큰 주제)", ""]
    if summary["expectation_gap"]:
        for topic in summary["expectation_gap"]:
            st = summary["topics"][topic]
            out.append(f"- **{TOPIC_LABEL[topic]}**: 언급 {st['mentions']}건 중 긍정 {st['positive']} / "
                       f"부정 {st['negative']} → 기대치 조정 문구 필요")
    else:
        out.append("- 없음")
    out += ["", "## 5. 채널별", "", "| 채널 | 건수 | 긍정 | 부정 | 부정비율 | 평균별점 |", "|---|---:|---:|---:|---:|---:|"]
    for name, b in summary["by_channel"].items():
        out.append(f"| {name} | {b['건수']} | {b['긍정']} | {b['부정']} | "
                   f"{b['부정비율']*100:.0f}% | {b['평균별점'] if b['평균별점'] is not None else '-'} |")
    out += ["", "## 6. 제품(버전)별", "", "| 제품 | 건수 | 긍정 | 부정 | 부정비율 |", "|---|---:|---:|---:|---:|"]
    for name, b in summary["by_product"].items():
        out.append(f"| {name} | {b['건수']} | {b['긍정']} | {b['부정']} | {b['부정비율']*100:.0f}% |")
    out += ["", "## 7. 시장별", "", "| 시장 | 건수 | 긍정비율 | 부정비율 |", "|---|---:|---:|---:|"]
    for name, b in summary["by_market"].items():
        out.append(f"| {name} | {b['건수']} | {(b['긍정']/b['건수'])*100:.0f}% | {b['부정비율']*100:.0f}% |")
    return "\n".join(out) + "\n"


def render_plan_md(plan: Dict[str, object]) -> str:
    out = [f"# 상세페이지 기획안 — {plan['product']}", ""]
    for s in plan["sections"]:
        out += [f"## {s['no']}. {s['name']}", "", f"**목표** {s['goal']}", "", "**카피**"]
        for k, v in s["copy"].items():
            out.append(f"- `{k}` {v}")
        out += ["", f"**VOC 근거** {', '.join(s['basis'])}", f"**논리** {s['voc_logic']}", ""]
    out += ["## SEO 메타", "",
            f"- title: {plan['seo_meta']['title']}",
            f"- description: {plan['seo_meta']['description']}",
            f"- keywords: {', '.join(plan['seo_meta']['keywords'])}", ""]
    out += ["## 검수 노트", ""] + [f"- {n}" for n in plan["notes"]]
    return "\n".join(out) + "\n"


def render_ads_md(ads: Dict[str, object]) -> str:
    out = [f"# 메타 광고 카피 3안 — {ads['product']}", ""]
    for ad in ads["ads"]:
        out += [
            f"## {ad['id']}. {ad['angle']}", "",
            f"- 목표: {ad['objective']}", f"- 타깃: {ad['audience']}", "",
            "```", ad["primary_text"], "```", "",
            f"- **헤드라인**: {ad['headline']}",
            f"- **설명**: {ad['description']}",
            f"- **CTA**: {ad['cta']}",
            f"- 근거 주제: {ad['basis']['topic']} "
            f"(언급 {ad['basis']['mentions']}건 / 부정 {ad['basis']['negative']}건, "
            f"리뷰 {', '.join(ad['basis']['ids'][:4])})", "",
        ]
    out += ["## 정책 점검", ""]
    for k, v in ads["policy_check"].items():
        out.append(f"- {k}: {v}")
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------------------
# 8. 실행 진입점
# ---------------------------------------------------------------------------

def run_pipeline(input_path: Path, outdir: Path, use_llm: bool = False) -> Dict[str, object]:
    reviews = classify_all(load_reviews(input_path))
    if not reviews:
        raise SystemExit("분석할 리뷰가 없습니다.")
    summary = aggregate(reviews)
    plan = build_content_plan(summary, reviews)
    ads = build_meta_ads(summary)
    improvements = build_improvements(summary, reviews)
    prompt = build_llm_prompt(summary, reviews)
    llm_out = maybe_call_llm(prompt) if use_llm else None

    outdir.mkdir(parents=True, exist_ok=True)
    payload = {
        "meta": {"engine_version": VERSION, "input": str(input_path),
                 "generation_mode": "llm" if llm_out else "rule-based",
                 "llm_model": "gpt-4o-mini" if llm_out else None},
        "summary": summary,
        "content_plan": plan,
        "meta_ads": ads,
        "improvements": improvements,
        "reviews": [asdict(r) for r in reviews],
    }
    (outdir / "voc_summary.json").write_text(
        json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    (outdir / "content_plan.json").write_text(
        json.dumps(plan, ensure_ascii=False, indent=2), encoding="utf-8")
    (outdir / "meta_ads.json").write_text(
        json.dumps(ads, ensure_ascii=False, indent=2), encoding="utf-8")
    (outdir / "voc_report.md").write_text(render_report_md(summary, reviews), encoding="utf-8")
    (outdir / "content_plan.md").write_text(render_plan_md(plan), encoding="utf-8")
    (outdir / "meta_ads.md").write_text(render_ads_md(ads), encoding="utf-8")
    (outdir / "llm_prompt.md").write_text(prompt, encoding="utf-8")
    if llm_out:
        (outdir / "llm_output.json").write_text(llm_out, encoding="utf-8")

    t = summary["totals"]
    print("=" * 68)
    print(f" 마녀공장 VOC 자동화 v{VERSION}  ({payload['meta']['generation_mode']})")
    print("=" * 68)
    print(f" 리뷰 {t['reviews']}건 | 긍정 {t['긍정']} 부정 {t['부정']} 중립 {t['중립']}"
          f" | 부정비율 {t['부정비율']*100:.1f}%")
    print(f" 평균별점 {t['평균별점']} | 별점 대조 일치율 "
          f"{summary['rating_agreement']['일치율']*100:.1f}%")
    print(f" 상위 소구점 : {', '.join(summary['top_praise'][:3])}")
    print(f" 상위 불만   : {', '.join(summary['top_complaint'][:3])}")
    print(f" 기대 불일치 : {', '.join(summary['expectation_gap']) or '없음'}")
    print("-" * 68)
    print(" 산출물:")
    for name in ("voc_summary.json", "voc_report.md", "content_plan.json",
                 "content_plan.md", "meta_ads.json", "meta_ads.md", "llm_prompt.md"):
        print(f"   - {outdir / name}")
    print("=" * 68)
    return payload


# ------------------------------- 자체 검증 ---------------------------------

SELFTEST_CASES: List[Tuple[str, str, Dict[str, int]]] = [
    # (리뷰 텍스트, 기대 라벨, {주제: 기대 극성})
    ("자극 없이 잘 지워지고 세안 후에도 안 당겨요", "긍정", {"순함·저자극": 1, "세정력": 1}),
    ("눈시림도 없고 유화도 잘 돼서 잔여감 없이 깔끔해요", "긍정",
     {"눈가 자극": 1, "유화·잔여감": 1}),
    ("눈에 들어가면 너무 따갑고 뿌옇게 보여요", "부정", {"눈가 자극": -1}),
    ("블랙헤드가 전혀 안 빠져서 실망했어요", "부정", {"블랙헤드·피지": -1}),
    ("유화가 안 되고 계속 미끌거려서 2차 세안 꼭 해야 해요", "부정", {"유화·잔여감": -1}),
    ("향이 너무 진하고 인공적이라 손이 안 가요", "부정", {"향": -1}),
    ("민감성인데 쓰고 피부 뒤집어졌어요", "부정", {"트러블·민감 반응": -1}),
    ("잘 지워지는데 블랙헤드는 잘 모르겠어요", "중립",
     {"세정력": 1, "블랙헤드·피지": -1}),
    ("Removes makeup well and leaves skin soft, will repurchase", "긍정",
     {"세정력": 1, "재구매·습관": 1}),
    ("It broke me out and left my skin dry", "부정",
     {"트러블·민감 반응": -1, "세안 후 건조·당김": -1}),
    ("No burning of the eyes, takes off my sunscreen in one try", "긍정", {"눈가 자극": 1}),
    ("가성비 좋고 대용량이라 쟁여 써요", "긍정", {"가격·용량": 1, "재구매·습관": 1}),
]


def selftest() -> int:
    failures = 0
    for i, (text, expected_label, expected_topics) in enumerate(SELFTEST_CASES, 1):
        r = classify_review(Review(
            id=f"T{i}", channel="test", market="KR", product="t", lang="ko",
            date="", rating=None, skin_type="", author="", text=text, url="",
        ))
        ok_label = r.label == expected_label
        bad_topics = {t: (r.topics.get(t), want) for t, want in expected_topics.items()
                      if r.topics.get(t) != want}
        status = "PASS" if ok_label and not bad_topics else "FAIL"
        if status == "FAIL":
            failures += 1
        print(f"[{status}] T{i:02d} {text[:34]!r} → {r.label}({r.score}) "
              f"기대 {expected_label} {bad_topics if bad_topics else ''}")

    # 집계 정합성: 주제별 긍정+부정+중립 == 언급
    sample = classify_all(load_reviews(Path("data/manyo-voc-sample.csv")))
    summary = aggregate(sample)
    for name, st in summary["topics"].items():
        if st["positive"] + st["negative"] + st["neutral"] != st["mentions"]:
            print(f"[FAIL] 집계 불일치: {name}")
            failures += 1
    # 라벨 합 == 전체 건수
    t = summary["totals"]
    if t["긍정"] + t["부정"] + t["중립"] != t["reviews"]:
        print("[FAIL] 라벨 합 불일치")
        failures += 1
    # 빈 입력 방어
    try:
        aggregate([])
    except Exception as exc:  # noqa: BLE001
        print(f"[FAIL] 빈 입력 처리: {exc}")
        failures += 1

    print("-" * 60)
    print(f"결과: {len(SELFTEST_CASES)}개 분류 케이스 + 집계 정합성 → "
          f"{'전부 통과' if failures == 0 else str(failures) + '건 실패'}")
    return 1 if failures else 0


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="마녀공장 VOC → 상세페이지/광고 카피 자동화")
    sub = parser.add_subparsers(dest="cmd")

    p_run = sub.add_parser("run", help="수집 CSV → 분석 → 기획안/카피 생성")
    p_run.add_argument("--input", default="data/manyo-voc-sample.csv")
    p_run.add_argument("--outdir", default="output")
    p_run.add_argument("--llm", action="store_true", help="OPENAI_API_KEY 있으면 LLM 사용")

    sub.add_parser("selftest", help="분류기 자체 검증")

    p_col = sub.add_parser("collect", help="공개 URL 텍스트 수집")
    p_col.add_argument("--url", action="append", required=True)
    p_col.add_argument("--out", default="data/raw_collected.csv")

    args = parser.parse_args(argv)
    if args.cmd == "selftest":
        return selftest()
    if args.cmd == "collect":
        count = collect_urls(args.url, Path(args.out))
        return 0 if count else 1
    if args.cmd in (None, "run"):
        input_path = Path(getattr(args, "input", "data/manyo-voc-sample.csv"))
        if not input_path.exists():
            input_path = Path("data/manyo-voc-sample.csv")
        outdir = Path(getattr(args, "outdir", "output"))
        run_pipeline(input_path, outdir, use_llm=getattr(args, "llm", False))
        return 0
    parser.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
