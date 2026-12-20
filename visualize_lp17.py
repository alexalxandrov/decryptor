#!/usr/bin/env python3
"""Create a self-contained visual diagnostic page for the current LP17 candidates."""
from __future__ import annotations

import argparse
import html
import json
import statistics
from pathlib import Path
from typing import Any

COMMON_BIGRAMS = set(
    "TH HE IN ER AN RE ON AT EN ND TI ES OR TE OF ED IS IT AL AR ST TO NT NG "
    "SE HA AS OU IO LE VE CO ME DE HI RI RO IC NE EA RA CE LI CH LL BE MA SI "
    "OM UR CA EL TA NS DI FO HO PE EC PR NO CT US AC OT IL TR LY NC ET UT SS "
    "SO RS UN LO WA GE IE WH EE WI EM AD OL RT PO WE NA UL NI TS MO OW".split()
)
COMMON_TRIGRAMS = set(
    "THE AND ING HER ERE ENT THA NTH WAS ETH FOR DTH HES VER HIS OFT EST ION "
    "TIO ATI ALL EAS HAT NCE MEN ONS TIS ATE RES ERS TER CON ARE TED COM OVE "
    "NOT YOU BUT HIS OUR OUT ONE WHO OUR INT EVE WIT THI HIC WHI CTH ERE ITH "
    "NTO FTH STH NDE".split()
)
ENGLISH_FREQ = {
    "A": .08167, "B": .01492, "C": .02782, "D": .04253, "E": .12702,
    "F": .02228, "G": .02015, "H": .06094, "I": .06966, "J": .00153,
    "K": .00772, "L": .04025, "M": .02406, "N": .06749, "O": .07507,
    "P": .01929, "Q": .00095, "R": .05987, "S": .06327, "T": .09056,
    "U": .02758, "V": .00978, "W": .02360, "X": .00150, "Y": .01974,
    "Z": .00074,
}


def letters_only(text: str) -> str:
    return "".join(ch for ch in text.upper() if "A" <= ch <= "Z")


def levenshtein_similarity(left: str, right: str) -> float:
    """Normalized edit similarity in [0, 1]."""
    if left == right:
        return 1.0
    if not left or not right:
        return 0.0
    if len(left) < len(right):
        left, right = right, left
    previous = list(range(len(right) + 1))
    for i, a in enumerate(left, 1):
        current = [i]
        for j, b in enumerate(right, 1):
            current.append(min(current[-1] + 1, previous[j] + 1,
                               previous[j - 1] + (a != b)))
        previous = current
    return 1.0 - previous[-1] / max(len(left), len(right))


def window_ngram_profile(text: str, window: int = 48, step: int = 12) -> list[dict[str, float]]:
    """Local common-bigram/trigram rates; descriptive, not language probabilities."""
    clean = letters_only(text)
    if not clean:
        return []
    starts = list(range(0, max(1, len(clean) - window + 1), step))
    final_start = max(0, len(clean) - window)
    if not starts or starts[-1] != final_start:
        starts.append(final_start)
    output = []
    for start in starts:
        chunk = clean[start:start + window]
        bg = sum(chunk[i:i+2] in COMMON_BIGRAMS for i in range(len(chunk)-1)) / max(1, len(chunk)-1)
        tg = sum(chunk[i:i+3] in COMMON_TRIGRAMS for i in range(len(chunk)-2)) / max(1, len(chunk)-2)
        output.append({"start": start, "end": start + len(chunk),
                       "bigram": 100*bg, "trigram": 100*tg})
    return output


def build_payload(report: dict[str, Any], threshold: float = 0.90) -> dict[str, Any]:
    source = report.get("candidates")
    if not isinstance(source, list) or not source:
        raise ValueError("В JSON-отчёте отсутствует непустой список candidates.")
    candidates = []
    for index, row in enumerate(source, 1):
        text = letters_only(str(row.get("plaintext", "")))
        if not text:
            continue
        candidates.append({
            "id": "C%02d" % index,
            "file": str(row.get("file", "")),
            "period": row.get("period"),
            "method": row.get("method", "UNKNOWN"),
            "length": len(text),
            "saved_score": row.get("saved_score"),
            "external_score": row.get("quadgram_score"),
            "rebuilt_score": row.get("recomputed_score_external_quadgram"),
            "saved_coverage": row.get("saved_coverage_pct"),
            "coverage": row.get("recomputed_dictionary_coverage_pct"),
            "key_reuse": row.get("key_reuse_ratio"),
            "plaintext": text,
            "segmentation": str(row.get("segmentation", "")),
            "windows": window_ngram_profile(text),
            "frequencies": {ch: 100*text.count(ch)/len(text) for ch in "ABCDEFGHIJKLMNOPQRSTUVWXYZ"},
        })
    n = len(candidates)
    if not n:
        raise ValueError("После очистки не осталось непустых текстов.")
    matrix = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    parent = list(range(n))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for i in range(n):
        for j in range(i+1, n):
            sim = levenshtein_similarity(candidates[i]["plaintext"], candidates[j]["plaintext"])
            matrix[i][j] = matrix[j][i] = round(sim, 4)
            if sim >= threshold:
                a, b = find(i), find(j)
                if a != b:
                    parent[b] = a
    groups: dict[int, list[str]] = {}
    for i, c in enumerate(candidates):
        groups.setdefault(find(i), []).append(c["id"])
    groups = [g for g in groups.values() if len(g) > 1]
    sims = sorted(matrix[i][j] for i in range(n) for j in range(i+1, n))
    cov = sorted(c["coverage"] for c in candidates)
    return {
        "source_commit": report.get("source_commit"),
        "count": n,
        "similarity": matrix,
        "similarity_median": statistics.median(sims) if sims else 1.0,
        "similarity_threshold": threshold,
        "near_duplicate_groups": groups,
        "coverage_median": statistics.median(cov),
        "english_frequency": {k: v*100 for k, v in ENGLISH_FREQ.items()},
        "candidates": candidates,
        "limitations": [
            "Сходство строк рассчитано по нормализованному расстоянию Левенштейна. Оно не доказывает общий ключ или открытый текст.",
            "Частоты букв и окна биграмм/триграмм — описательные признаки, а не вероятность английского языка.",
            "Внешняя quadgram-оценка и словарное покрытие — ранжирующие метрики. Ни одна сама по себе не доказывает расшифровку.",
            "Кандидаты отобраны адаптивным поиском. Отчёт не заменяет полный null-model эксперимент с одинаковым поиском на исходной и случайных транскрипциях."
        ]
    }


HTML = r'''<!doctype html>
<html lang="ru"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>LP17 — визуальная диагностика</title>
<style>
:root{color-scheme:dark;--bg:#090d12;--panel:#111923;--line:#273443;--text:#e4edf5;--muted:#91a1b2;--cyan:#77c4d6;--amber:#e8b66a}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--text);font:14px/1.5 system-ui,sans-serif}
main{max-width:1440px;margin:auto;padding:26px 20px 56px}h1{font-size:25px;margin:0 0 4px}h2{font-size:17px;margin:0 0 12px}
p,.muted{color:var(--muted)}.mono{font:12px ui-monospace,monospace;color:var(--muted)}
.grid{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:12px;margin:18px 0}
.panels{display:grid;grid-template-columns:1fr 1fr;gap:14px}
.card,.panel{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:15px;min-width:0}
.metric{font-size:27px;font-weight:700;font-variant-numeric:tabular-nums}.label{font-size:12px;color:var(--muted)}
.wide{grid-column:1/-1}svg{width:100%;height:auto;display:block;overflow:visible}
select{background:#0b121a;border:1px solid #405163;border-radius:6px;color:var(--text);padding:8px}
.row{display:flex;justify-content:space-between;align-items:center;gap:10px;flex-wrap:wrap}
.legend{display:flex;gap:15px;flex-wrap:wrap;color:var(--muted);font-size:12px;margin:6px 0 10px}
.dot{display:inline-block;width:9px;height:9px;border-radius:50%;margin-right:5px}
pre{white-space:pre-wrap;overflow-wrap:anywhere;background:#080d12;border:1px solid var(--line);padding:13px;border-radius:7px;color:#d9e7ef;font:12px/1.8 ui-monospace,monospace}
.matrix{overflow:auto}.matrix svg{min-width:650px}button{background:#172432;color:var(--text);border:1px solid #405163;border-radius:5px;padding:5px 8px;cursor:pointer}
.note{border-left:3px solid var(--amber);padding:10px 13px;background:#171a1d;color:#d9c8aa}
ul{padding-left:18px;color:var(--muted)}li{margin:6px 0}
@media(max-width:900px){.grid{grid-template-columns:repeat(2,minmax(0,1fr))}.panels{grid-template-columns:1fr}.wide{grid-column:auto}}
@media(max-width:480px){main{padding:18px 11px}.grid{gap:7px}.metric{font-size:22px}.card,.panel{padding:11px}}
</style></head><body><main>
<header><h1>LP17 — визуальная диагностика</h1><div class="mono">Снимок кандидатов · commit <span id="commit"></span></div>
<p>Графическая проверка структуры уже найденных текстов. Не является доказательством дешифровки.</p></header>
<section class="grid">
<div class="card"><div class="metric" id="count">—</div><div class="label">Кандидатов</div></div>
<div class="card"><div class="metric" id="sim">—</div><div class="label">Медианное сходство пар</div></div>
<div class="card"><div class="metric" id="dups">—</div><div class="label">Групп почти одинаковых текстов</div></div>
<div class="card"><div class="metric" id="cov">—</div><div class="label">Медиана пересчитанного покрытия</div></div>
</section>
<section class="panels">
<div class="panel"><h2>Оценка кандидатов</h2><div class="legend"><span><i class="dot" style="background:var(--cyan)"></i>Quadgram</span><span><i class="dot" style="background:var(--amber)"></i>Пересчитанный итог</span></div><svg id="scores" viewBox="0 0 700 260"></svg></div>
<div class="panel"><h2>Сохранённое и пересчитанное покрытие</h2><div class="legend"><span><i class="dot" style="background:var(--amber)"></i>Сохранено</span><span><i class="dot" style="background:var(--cyan)"></i>Пересчитано</span></div><svg id="coverage" viewBox="0 0 700 260"></svg></div>
<div class="panel wide"><h2>Матрица сходства текстов</h2><p>Нормализованное сходство по расстоянию Левенштейна. Нажми на ячейку для выбора кандидата.</p><div class="matrix"><svg id="matrix" viewBox="0 0 760 570"></svg></div><div id="groups" class="mono"></div></div>
<div class="panel"><div class="row"><h2>Частоты букв</h2><select id="picker" aria-label="Выбрать кандидата"></select></div><div class="legend"><span><i class="dot" style="background:var(--cyan)"></i>Кандидат</span><span><i class="dot" style="background:var(--amber)"></i>Английский эталон</span></div><svg id="letters" viewBox="0 0 700 300"></svg></div>
<div class="panel"><h2>Локальная плотность n-грамм</h2><p>Окно 48 букв, шаг 12. Это индикатор повторяющихся шаблонов.</p><div class="legend"><span><i class="dot" style="background:var(--cyan)"></i>Биграммы</span><span><i class="dot" style="background:var(--amber)"></i>Триграммы</span></div><svg id="windows" viewBox="0 0 700 300"></svg></div>
<div class="panel wide"><div class="row"><h2 id="ctitle">Текст кандидата</h2><span id="meta" class="mono"></span></div><div class="mono">Непрерывный текст</div><pre id="plain"></pre><div class="mono">Сегментация валидатора</div><pre id="seg"></pre></div>
<div class="panel wide"><h2>Ограничения интерпретации</h2><div class="note">Высокая языковая оценка, английские фрагменты или сходство кандидатов не доказывают, что найден открытый текст.</div><ul id="limits"></ul></div>
</section></main>
<script id="payload" type="application/json">__DATA__</script>
<script>
const D=JSON.parse(document.getElementById('payload').textContent),$=id=>document.getElementById(id);
const fmt=(x,n=2)=>Number(x||0).toFixed(n),txt=(s)=>String(s??'').replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
function st(x,y,t,size=10,anchor='middle'){return '<text x="'+x+'" y="'+y+'" font-size="'+size+'" text-anchor="'+anchor+'" fill="#91a1b2">'+txt(t)+'</text>'}
function ln(x1,y1,x2,y2){return '<line x1="'+x1+'" y1="'+y1+'" x2="'+x2+'" y2="'+y2+'" stroke="#334454"/>'}
function drawScores(){
 const a=D.candidates,p={l:45,r:12,t:15,b:35},w=643,h=210,y=v=>p.t+h-(Number(v||0)/100)*h;let s='';
 [0,20,40,60,80,100].forEach(v=>{s+=ln(p.l,y(v),688,y(v))+st(p.l-8,y(v)+4,v,10,'end')});
 a.forEach((c,i)=>{const x=p.l+(i+.5)*w/a.length;s+='<circle cx="'+x+'" cy="'+y(c.external_score)+'" r="5" fill="#77c4d6"><title>'+c.id+' quadgram '+fmt(c.external_score,3)+'</title></circle><circle cx="'+x+'" cy="'+y(c.rebuilt_score)+'" r="3" fill="#e8b66a"><title>'+c.id+' итог '+fmt(c.rebuilt_score,3)+'</title></circle>';if(i%2===0)s+=st(x,247,c.id,8)});
 $('scores').innerHTML=s;
}
function drawCoverage(){
 const a=D.candidates,p={l:45,r:12,t:15,b:35},w=643,h=210,y=v=>p.t+h-(Number(v||0)/100)*h;let s='';
 [0,25,50,75,100].forEach(v=>{s+=ln(p.l,y(v),688,y(v))+st(p.l-8,y(v)+4,v,10,'end')});
 a.forEach((c,i)=>{const x=p.l+(i+.5)*w/a.length,bw=Math.max(2,w/a.length*.28);s+='<rect x="'+(x-bw-1)+'" y="'+y(c.saved_coverage)+'" width="'+bw+'" height="'+(p.t+h-y(c.saved_coverage))+'" fill="#e8b66a"><title>'+c.id+' сохранено '+fmt(c.saved_coverage)+'%</title></rect><rect x="'+(x+1)+'" y="'+y(c.coverage)+'" width="'+bw+'" height="'+(p.t+h-y(c.coverage))+'" fill="#77c4d6"><title>'+c.id+' пересчитано '+fmt(c.coverage)+'%</title></rect>';if(i%2===0)s+=st(x,247,c.id,8)});
 $('coverage').innerHTML=s;
}
function heat(v){const t=Math.max(0,Math.min(1,(v-.2)/.8)),a=[24,35,47],b=[235,165,83];return 'rgb('+a.map((x,i)=>Math.round(x+(b[i]-x)*t)).join(',')+')'}
function drawMatrix(){
 const n=D.count,cell=17,left=42,top=12;let s='';
 for(let i=0;i<n;i++){s+=st(left+i*cell+cell/2,9,D.candidates[i].id,7)+st(left-6,top+i*cell+12,D.candidates[i].id,7,'end');
  for(let j=0;j<n;j++){const v=D.similarity[i][j];s+='<rect x="'+(left+j*cell)+'" y="'+(top+i*cell)+'" width="16" height="16" rx="2" fill="'+heat(v)+'" onclick="choose('+i+')"><title>'+D.candidates[i].id+' × '+D.candidates[j].id+': '+fmt(v*100,1)+'%</title></rect>'}}
 }
 $('matrix').innerHTML=s;
 $('groups').textContent=D.near_duplicate_groups.length?'Почти одинаковые группы (≥ '+fmt(D.similarity_threshold*100,0)+'%): '+D.near_duplicate_groups.map(g=>g.join(', ')).join(' · '):'Пар с пороговым сходством не найдено.';
}
function current(){return D.candidates[Number($('picker').value)||0]}
function drawLetters(c){
 const abc='ABCDEFGHIJKLMNOPQRSTUVWXYZ',p={l:40,r:10,t:12,b:35},w=650,h=245,y=v=>p.t+h-v/20*h;let s='';
 [0,5,10,15,20].forEach(v=>s+=ln(p.l,y(v),690,y(v))+st(p.l-8,y(v)+4,v,10,'end'));
 abc.split('').forEach((ch,i)=>{const x=p.l+(i+.5)*w/26,b=w/26*.29,a=c.frequencies[ch],e=D.english_frequency[ch];s+='<rect x="'+(x-b-1)+'" y="'+y(a)+'" width="'+b+'" height="'+(p.t+h-y(a))+'" fill="#77c4d6"><title>'+ch+' '+fmt(a,2)+'%</title></rect><rect x="'+(x+1)+'" y="'+y(e)+'" width="'+b+'" height="'+(p.t+h-y(e))+'" fill="#e8b66a"><title>'+ch+' английский '+fmt(e,2)+'%</title></rect>'+st(x,290,ch,10)});
 $('letters').innerHTML=s;
}
function drawWindows(c){
 const a=c.windows,p={l:42,r:12,t:12,b:35},w=646,h=245,x=i=>p.l+(a.length<=1?0:i*w/(a.length-1)),y=v=>p.t+h-v/55*h;let s='';
 [0,10,20,30,40,50].forEach(v=>s+=ln(p.l,y(v),688,y(v))+st(p.l-8,y(v)+4,v,10,'end'));
 [['bigram','#77c4d6'],['trigram','#e8b66a']].forEach(pair=>{const pts=a.map((v,i)=>x(i)+','+y(v[pair[0]])).join(' ');s+='<polyline points="'+pts+'" fill="none" stroke="'+pair[1]+'" stroke-width="2"/>';a.forEach((v,i)=>s+='<circle cx="'+x(i)+'" cy="'+y(v[pair[0]])+'" r="2.5" fill="'+pair[1]+'"><title>'+v.start+' '+fmt(v[pair[0]],1)+'%</title></circle>')});
 if(a.length)s+=st(p.l,294,'позиция 0',9,'start')+st(688,294,'позиция '+a[a.length-1].start,9,'end');
 $('windows').innerHTML=s;
}
function drawSelected(){
 const c=current();$('ctitle').textContent='Текст '+c.id;
 $('meta').textContent=c.file+' · период '+c.period+' · '+c.method+' · '+c.length+' букв';
 $('plain').textContent=c.plaintext;$('seg').textContent=c.segmentation;
 drawLetters(c);drawWindows(c);
}
window.choose=i=>{$('picker').value=String(i);drawSelected()};
function init(){
 $('commit').textContent=(D.source_commit||'').slice(0,12);
 $('count').textContent=D.count;$('sim').textContent=fmt(D.similarity_median*100,1)+'%';
 $('dups').textContent=D.near_duplicate_groups.length;$('cov').textContent=fmt(D.coverage_median,1)+'%';
 $('picker').innerHTML=D.candidates.map((c,i)=>'<option value="'+i+'">'+c.id+' · p'+c.period+' · Q '+fmt(c.external_score,1)+'</option>').join('');
 $('picker').addEventListener('change',drawSelected);
 $('limits').innerHTML=D.limitations.map(x=>'<li>'+txt(x)+'</li>').join('');
 drawScores();drawCoverage();drawMatrix();drawSelected();
}
init();
</script></body></html>'''


def render(payload: dict[str, Any]) -> str:
    data = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    return HTML.replace("__DATA__", data)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path("lp17_validation_current_2026-12-20.json"))
    parser.add_argument("--output", type=Path, default=Path("lp17_visual_report.html"))
    parser.add_argument("--near-duplicate-threshold", type=float, default=0.90)
    args = parser.parse_args()
    if not 0.5 <= args.near_duplicate_threshold <= 1:
        parser.error("--near-duplicate-threshold должен быть в диапазоне 0.5..1")
    try:
        report = json.loads(args.input.read_text(encoding="utf-8"))
        payload = build_payload(report, args.near_duplicate_threshold)
        args.output.write_text(render(payload), encoding="utf-8")
    except (OSError, json.JSONDecodeError, ValueError, TypeError) as exc:
        parser.error(str(exc))
    print(f"HTML: {args.output}")
    print(f"Кандидатов: {payload['count']}; пар сравнено: {payload['count']*(payload['count']-1)//2}")
    print(f"Групп почти одинаковых текстов: {len(payload['near_duplicate_groups'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
