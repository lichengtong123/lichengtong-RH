#!/usr/bin/env python3
"""生成"形式化状态谱系图"：在知识谱系图底图的 34 个公式标注上标出 Lean 4 形式化状态。

输入（均为相对路径，须保持主仓库目录结构）：
  ../知识谱系图/谱系图.svg          底图（与交互推导版相同）
  ../知识谱系图/index.html          取各标注框坐标与标题（由 知识谱系图/生成网页.py 生成）
  BookTheorems/Genealogy/Status.md  形式化状态（唯一来源）
输出（本目录的上一级，即 命题的形式化验证-Lean4/）：
  谱系图-形式化状态.html   交互版（单文件，离线可读）
  谱系图-形式化状态.svg    静态版（底图 + 状态色块 + 图例，可嵌入 README）

用法：python3 工具/生成形式化谱系图.py
本脚本只读取知识谱系图目录中的文件，不修改它们。
"""
import html, json, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent                                   # 命题的形式化验证-Lean4
GEN = ROOT.parent / '知识谱系图'
BASE_SVG = GEN / '谱系图.svg'
GEN_HTML = GEN / 'index.html'
STATUS = ROOT / 'BookTheorems' / 'Genealogy' / 'Status.md'
LABELS_LEAN = 'BookTheorems/Genealogy/Labels.lean'     # 相对于输出文件
OUT_HTML = ROOT / '谱系图-形式化状态.html'
OUT_SVG = ROOT / '谱系图-形式化状态.svg'

COLORS = {'已验证': '#2e9d5b', '部分': '#e0a100', '未验证': '#98a2a8'}
LEGEND_H = 44                                        # 图例放在底图下方，不覆盖底图内容

TEX = [(r'\operatorname{Li}', 'Li'), (r'\operatorname{li}', 'li'), (r'\operatorname{Ei}', 'Ei'),
       (r'\vartheta', 'ϑ'), (r'\Gamma', 'Γ'), (r'\Lambda', 'Λ'), (r'\theta', 'θ'), (r'\zeta', 'ζ'),
       (r'\psi', 'ψ'), (r'\mu', 'μ'), (r'\pi', 'π'), (r'\xi', 'ξ'), ('_0', '₀')]


def plain(s):
    """把标题中的简单 LaTeX 换成 Unicode（本页不加载公式库）。"""
    for a, b in TEX:
        s = s.replace(a, b)
    return s.replace('$', '')


def read_generated():
    text = GEN_HTML.read_text(encoding='utf-8')
    i = text.index('const DATA = ') + len('const DATA = ')
    data, _ = json.JSONDecoder().raw_decode(text[i:])
    return data


def read_status():
    rows = {}
    for line in STATUS.read_text(encoding='utf-8').splitlines():
        if not re.match(r'\| L\d+ \|', line):
            continue
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if len(cells) != 5:
            sys.exit(f'Status.md 中这一行的列数不对：{line[:60]}')
        lid, rel, st, lean, note = cells
        if st not in COLORS:
            sys.exit(f'{lid} 的状态"{st}"不在 {list(COLORS)} 中')
        names = re.findall(r'`([^`]+)`', lean)
        rows[lid] = {'rel': rel, 'st': st, 'lean': names, 'note': note}
    return rows


def md_inline(s):
    """Status.md 说明栏中只用到行内代码。"""
    return re.sub(r'`([^`]+)`', r'<code>\1</code>', html.escape(s, quote=False))


def main():
    data = read_generated()
    status = read_status()
    labels = data['labels']
    ids = [l['id'] for l in labels]
    if len(labels) != 34 or sorted(ids) != sorted(status):
        sys.exit(f'标注不一一对应：图中 {len(labels)} 个，Status.md 中 {len(status)} 个')

    svg = BASE_SVG.read_text(encoding='utf-8')
    m = re.search(r'<svg[^>]*viewBox="0 0 ([\d.]+) ([\d.]+)"[^>]*>', svg)
    W, H = float(m.group(1)), float(m.group(2))
    head = m.group(0)
    new_head = (head.replace(f'viewBox="0 0 {m.group(1)} {m.group(2)}"', f'viewBox="0 0 {W} {H + LEGEND_H}"')
                    .replace(f'height="{m.group(2)}pt"', f'height="{H + LEGEND_H:.2f}pt"'))
    body = svg[m.end():svg.rindex('</svg>')]

    counts = {k: sum(1 for r in status.values() if r['st'] == k) for k in COLORS}

    # 状态色块：半透明填充 + 同色边框，只覆盖标注框本身
    marks = []
    for l in labels:
        x, y, w, h = l['box']
        st = status[l['id']]['st']
        c = COLORS[st]
        title = f"{l['id']}　{plain(l['title'])}：{st}"
        marks.append(f'<rect class="mark" data-id="{l["id"]}" x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" '
                     f'height="{h:.2f}" rx="3" fill="{c}" fill-opacity="0.18" stroke="{c}" '
                     f'stroke-width="1.8"><title>{html.escape(title)}</title></rect>')
    # 图例：在底图下方新增的一条区域
    ly = H + 14
    legend = [f'<rect x="0" y="{H}" width="{W}" height="{LEGEND_H}" fill="#ffffff"/>',
              f'<text x="16" y="{ly + 12}" font-size="11" font-family="Songti SC, serif" fill="#152f42">'
              f'Lean 4 形式化状态（34 个公式标注）</text>']
    x0 = 230
    for k, c in COLORS.items():
        legend.append(f'<rect x="{x0}" y="{ly + 2}" width="16" height="12" rx="2" fill="{c}" '
                      f'fill-opacity="0.18" stroke="{c}" stroke-width="1.8"/>')
        legend.append(f'<text x="{x0 + 22}" y="{ly + 12}" font-size="11" font-family="Songti SC, serif" '
                      f'fill="#152f42">{k} {counts[k]}</text>')
        x0 += 120
    overlay = '<g id="lean-status">' + ''.join(marks) + ''.join(legend) + '</g>'

    bg = f'<rect width="{W}" height="{H + LEGEND_H}" fill="#ffffff"/>'   # 底图本身无背景
    full_svg = svg[:m.start()] + new_head + bg + body + overlay + '</svg>\n'
    OUT_SVG.write_text(full_svg, encoding='utf-8')

    info = {}
    for l in labels:
        r = status[l['id']]
        e = data['edges'][l['e']]
        info[l['id']] = {
            'title': plain(l['title']), 'rel': plain(r['rel']), 'st': r['st'], 'lean': r['lean'],
            'note': md_inline(r['note']),
            'tag': (re.search(r'【(.+?)】', r['note']) or [None, ''])[1],
            'ends': [plain(data['nodes'][e['a']]['title']), plain(data['nodes'][e['b']]['title'])],
        }
    order = sorted(ids, key=lambda s: int(s[1:]))

    page = TEMPLATE.replace('%%SVG%%', new_head + body + overlay + '</svg>') \
                   .replace('%%INFO%%', json.dumps(info, ensure_ascii=False)) \
                   .replace('%%ORDER%%', json.dumps(order)) \
                   .replace('%%COLORS%%', json.dumps(COLORS, ensure_ascii=False)) \
                   .replace('%%COUNTS%%', json.dumps(counts, ensure_ascii=False)) \
                   .replace('%%LEAN%%', LABELS_LEAN)
    OUT_HTML.write_text(page, encoding='utf-8')
    print(f'已生成 {OUT_HTML.name} 与 {OUT_SVG.name}：'
          + '，'.join(f'{k} {v}' for k, v in counts.items()))


TEMPLATE = r'''<!doctype html>
<html lang="zh-CN">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>黎曼猜想知识谱系图 · Lean 4 形式化状态</title>
<style>
*{box-sizing:border-box}
:root{--ink:#152f42;--sea:#006f69;--line:#d7e1de;--pale:#eef6f3}
body{margin:0;color:var(--ink);font:16px/1.75 system-ui,sans-serif;height:100vh;height:100dvh;display:flex;flex-direction:column}
header{background:var(--ink);color:white;padding:12px 22px;display:flex;align-items:center;gap:16px}
header strong{font-family:"Songti SC",serif;font-size:21px;letter-spacing:.04em}
header span{font-size:13px;color:#9de6d9}
header a{margin-left:auto;color:white;font-size:14px}
main{flex:1;display:grid;grid-template-columns:1fr clamp(380px,34vw,560px);min-height:0}
#wrap{overflow:auto;background:#f5f7f6;min-height:0}
#wrap svg{display:block;width:100%;height:auto;max-width:1100px;margin:auto;background:white}
.mark{cursor:pointer}
.mark:hover,.mark.sel{stroke-width:3;fill-opacity:.4}
aside{overflow:auto;border-left:1px solid var(--line);padding:18px clamp(16px,2vw,32px) 48px}
h2{font-family:"Songti SC",serif;font-size:21px;line-height:1.5;margin:4px 0 8px}
h3{color:var(--sea);font-size:15px;margin:18px 0 6px}
small,.meta{font-size:13px;color:#536a76}
.badge{display:inline-block;border-radius:5px;padding:1px 8px;color:white;font-size:13px}
code{font:13px ui-monospace,monospace;background:var(--pale);padding:1px 4px;border-radius:4px;overflow-wrap:anywhere}
a{color:var(--sea)}
.row{display:flex;gap:10px;align-items:baseline;padding:6px 2px;border-bottom:1px solid var(--line);cursor:pointer;text-decoration:none;color:var(--ink)}
.row:hover{background:var(--pale)}
.row i{font:13px ui-monospace,monospace;color:var(--sea);min-width:2.6em}
.dot{width:10px;height:10px;border-radius:2px;flex:none;align-self:center}
.note{background:var(--pale);border-radius:8px;padding:10px 14px}
button{font:inherit;font-size:14px;background:white;color:var(--sea);border:1px solid var(--line);border-radius:6px;padding:4px 10px;cursor:pointer}
@media(max-width:850px){main{grid-template-columns:100%;grid-template-rows:45% 55%}aside{border-left:0;border-top:1px solid var(--line)}}
</style>
<header><strong>黎曼猜想知识谱系图</strong><span>Lean 4 形式化状态</span><a href="../知识谱系图/index.html">交互推导版 ↗</a></header>
<main>
<div id="wrap">%%SVG%%</div>
<aside id="panel"></aside>
</main>
<script>
const INFO=%%INFO%%, ORDER=%%ORDER%%, COLORS=%%COLORS%%, COUNTS=%%COUNTS%%, LEAN='%%LEAN%%';
const panel=document.getElementById('panel');
const esc=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
const badge=st=>`<span class="badge" style="background:${COLORS[st]}">${st}</span>`;
function home(){
  const groups=Object.keys(COLORS).map(st=>{
    const ids=ORDER.filter(id=>INFO[id].st===st);
    return `<h3>${st} · ${ids.length}</h3>`+ids.map(id=>`<a class="row" href="#${id}"><span class="dot" style="background:${COLORS[st]}"></span><i>${id}</i>${esc(INFO[id].title)}${INFO[id].tag&&st==='未验证'?' <small>'+esc(INFO[id].tag)+'</small>':''}</a>`).join('');
  }).join('');
  return `<h2>34 个公式标注的形式化状态</h2>
  <p class="meta">${Object.keys(COLORS).map(st=>badge(st)+' '+COUNTS[st]).join('　')}</p>
  <p>图上每个公式标注按 Lean 4 形式化状态着色。<b>已验证</b>：标注的公式已写成 Lean 定理并证明，无 <code>sorry</code>、仅依赖标准公理；<b>部分</b>：只证明了其中一部分；<b>未验证</b>：尚未形式化。未验证的标注按外部形式化库 Tau Ceti 的现状注明三类：Tau Ceti 已有、有部件需补证、无现成形式化。这些命题在数学上都已证明，状态只说明 Lean 核验的进度。</p>
  <p class="note"><small>这里的状态只说明 Lean 核验进度。书中各关系的证明状态（书内证明、引用文献等）与数学内容见<a href="../知识谱系图/index.html">交互推导版</a>。</small></p>
  ${groups}
  <p><small>数据来源：<code>BookTheorems/Genealogy/Status.md</code>；Lean 定理见 <a href="${LEAN}">${LEAN}</a>。</small></p>`;
}
function label(id){
  const d=INFO[id];
  const lean=d.lean.length?'<h3>Lean 定理</h3>'+d.lean.map(n=>`<div><a href="${LEAN}"><code>${esc(n)}</code></a></div>`).join(''):'';
  return `<p class="meta"><button onclick="location.hash=''">← 全部标注</button></p>
  <p class="meta">${id}　${badge(d.st)}</p>
  <h2>${esc(d.title)}</h2>
  <p class="meta">关系：${esc(d.rel)}　·　两端：${esc(d.ends[0])} — ${esc(d.ends[1])}</p>
  ${lean}
  <h3>${d.st==='已验证'?'依赖与说明':d.st==='部分'?'已证部分与未证部分':'未验证的原因'}</h3>
  <p class="note">${d.note}</p>
  <p><a href="../知识谱系图/index.html#${id}">这一标注的数学内容（交互推导版）↗</a></p>`;
}
function render(){
  const id=location.hash.slice(1);
  document.querySelectorAll('.mark').forEach(r=>r.classList.toggle('sel',r.dataset.id===id));
  panel.innerHTML=INFO[id]?label(id):home();
  panel.scrollTop=0;
}
document.querySelectorAll('.mark').forEach(r=>r.addEventListener('click',()=>location.hash=r.dataset.id));
window.addEventListener('hashchange',render);
render();
</script>
'''

if __name__ == '__main__':
    main()
