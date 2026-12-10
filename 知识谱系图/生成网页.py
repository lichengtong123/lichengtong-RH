#!/usr/bin/env python3
"""由 谱系图-网页版.pdf / .coords、正文 .aux 与 内容-简略版.json 生成交互网页 index.html。

用法：python3 生成网页.py
依赖：pdftoppm（poppler，用于实测坐标）；pdftocairo（poppler）或 dvisvgm（TeX 发行版自带），二者有一即可。
"""
import json, re, subprocess, shutil, html, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PDF = HERE / '谱系图-网页版.pdf'
COORDS = HERE / '谱系图-网页版.coords'
BOOK = HERE.parent / '哈尔滨工业大学出版社' / '素数计数与黎曼猜想-LaTeX源码包' / '书稿'   # 取节号用的正文目录
AUX = BOOK / '素数计数与黎曼猜想-预印本.aux'
DATA = HERE / '内容-简略版.json'
SVG = HERE / '谱系图.svg'
A3_SRC = BOOK / '谱系关系全图-A3-C.pdf'                 # A3 单页放大版（随书附图）
CORE = BOOK / '图谱' / '谱系关系图-core-B.tex'
A3_PDF = HERE / '黎曼猜想知识谱系图-A3.pdf'          # 供下载
A3_SVG = HERE / '黎曼猜想知识谱系图-A3.svg'
OUT = HERE / 'index.html'
PROOF_SRC = HERE / '证明要点.json'        # 各条关系的证明要点（按 内容-简略版.json 中 edges 的次序）
PROOF_ITER = 310000                     # PBKDF2-SHA256 迭代次数


def proofs_data(n_edges):
    """读取证明要点。默认原样嵌入网页，公开阅读；若设置环境变量 LCT_PROOF_PASSWORD，则改为加密嵌入、凭该密码阅读
    （PBKDF2-SHA256 派生密钥，AES-256-GCM，需要 Python 的 cryptography 包）。无证明要点文件时返回 None。"""
    if not PROOF_SRC.exists():
        return None
    import os
    pf = json.loads(PROOF_SRC.read_text(encoding='utf-8'))
    if len(pf['edges']) != n_edges:
        sys.exit(f'证明要点有 {len(pf["edges"])} 条，内容数据有 {n_edges} 条关系，数目不符')
    pw = os.environ.get('LCT_PROOF_PASSWORD')
    if not pw:
        return {'plain': pf['edges']}
    try:
        from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    except ImportError:
        sys.exit('加密需要 Python 的 cryptography 包：pip install cryptography')
    import hashlib, base64
    salt, iv = os.urandom(16), os.urandom(12)
    key = hashlib.pbkdf2_hmac('sha256', pw.encode('utf-8'), salt, PROOF_ITER, dklen=32)
    ct = AESGCM(key).encrypt(iv, json.dumps(pf['edges'], ensure_ascii=False).encode('utf-8'), None)  # 末尾附 16 字节认证标签
    b64 = lambda b: base64.b64encode(b).decode('ascii')
    return {'salt': b64(salt), 'iv': b64(iv), 'iter': PROOF_ITER, 'ct': b64(ct)}


def pdf_to_svg():
    if shutil.which('pdftocairo'):
        subprocess.run(['pdftocairo', '-svg', str(PDF), str(SVG)], check=True)
    elif shutil.which('dvisvgm'):
        subprocess.run(['dvisvgm', '--pdf', '--no-fonts', '-o', str(SVG), str(PDF)], check=True)
    else:
        sys.exit('需要 pdftocairo 或 dvisvgm')
    s = SVG.read_text(encoding='utf-8')
    s = re.sub(r'<\?xml[^>]*\?>', '', s)
    m = re.search(r'viewBox="([\d.\s-]+)"', s)
    vb = [float(v) for v in m.group(1).split()]
    # 去掉固定宽高，由网页控制尺寸
    s = re.sub(r'(<svg\b[^>]*?)\s(width|height)="[^"]*"', r'\1', s, count=1)
    s = re.sub(r'(<svg\b[^>]*?)\s(width|height)="[^"]*"', r'\1', s, count=1)
    s = s.replace('<svg ', '<svg id="map" ', 1)
    return s, vb


def a3_downloads():
    if not A3_SRC.exists():
        sys.exit(f'找不到 {A3_SRC}，请先在源码包中编译 A3 图')
    if A3_SRC.stat().st_mtime < CORE.stat().st_mtime:
        print('注意：A3 图早于谱系图源文件，下载文件可能不是最新版，请先重新编译 A3 图')
    shutil.copy2(A3_SRC, A3_PDF)
    if shutil.which('pdftocairo'):
        subprocess.run(['pdftocairo', '-svg', str(A3_PDF), str(A3_SVG)], check=True)
    else:
        subprocess.run(['dvisvgm', '--pdf', '--no-fonts', '-o', str(A3_SVG), str(A3_PDF)], check=True)


def labels():
    aux = AUX.read_text(encoding='utf-8')
    return dict(re.findall(r'\\newlabel\{([^}]*)\}\{\{([^}]*)\}', aux))


def coords(vb):
    d = {}
    for line in COORDS.read_text(encoding='utf-8').split('\n'):
        p = line.split()
        if len(p) == 5:
            d[p[0]] = [float(v) for v in p[1:]]
    bx0, by0, bx1, by1 = d.pop('BBOX')
    f = 72 / 72.27          # TeX 的 pt 换算为 PDF/SVG 的 bp
    # 先按边界框粗定位（页面左右两侧都有超出边界框的内容，粗定位会有几个 bp 的偏差），
    # 再从 PDF 位图中实测 ζ 框的边框位置，求出偏移量统一校正
    top = by1
    left = bx1 - vb[2] / f
    raw = {k: [(x0 - left) * f, (top - y1) * f, (x1 - x0) * f, (y1 - y0) * f]  # SVG 坐标：x, y, w, h
           for k, (x0, y0, x1, y1) in d.items()}
    img = Raster(PDF)
    dx, dy = img.offset(raw['zeta'])
    print(f'坐标校正：dx = {dx:+.2f} bp，dy = {dy:+.2f} bp（由 ζ 框实测）')
    boxes, labs = {}, []
    for k, (x, y, w, h) in raw.items():
        b = [x + dx, y + dy, w, h]
        if re.fullmatch(r'L\d+', k):
            labs.append(b)
        else:
            boxes[k] = b
    worst = max((img.residual(b), k) for k, b in boxes.items() if k != 'eq')
    print(f'校正后各函数框与边框的最大偏差 {worst[0]:.2f} bp（{worst[1]}）')
    if worst[0] > 1.0:
        print('注意：热区与图中边框未完全对齐，请检查')
    return boxes, labs


class Raster:
    """把网页版 PDF 渲染为灰度位图（pdftoppm 输出 PGM，不需要额外的 Python 库），用于实测边框位置。"""
    S = 4                   # 每 bp 的像素数（288 dpi）

    def __init__(self, pdf):
        out = subprocess.run(['pdftoppm', '-gray', '-r', str(72 * self.S), '-singlefile', str(pdf)],
                             check=True, capture_output=True).stdout
        m = re.match(rb'P5\s+(\d+)\s+(\d+)\s+(\d+)\s', out)
        self.w, self.h = int(m.group(1)), int(m.group(2))
        self.px = out[m.end():]

    def dark(self, x, y):
        return 0 <= x < self.w and 0 <= y < self.h and self.px[y * self.w + x] < 160

    def _edge(self, pos, lo, hi, vertical, near):
        """在 near 附近 ±8 bp 内找边框线：沿 lo..hi 大部分为深色的那一列（或行），返回其外侧位置（bp）。"""
        S = self.S
        cand = []
        for c in range(int((near - 8) * S), int((near + 8) * S)):
            n = sum(self.dark(c, r) if vertical else self.dark(r, c) for r in range(int(lo * S), int(hi * S)))
            if n >= 0.8 * (hi - lo) * S:
                cand.append(c)
        if not cand:
            return None
        runs, cur = [], [cand[0]]
        for c in cand[1:]:
            if c == cur[-1] + 1:
                cur.append(c)
            else:
                runs.append(cur); cur = [c]
        runs.append(cur)
        run = min(runs, key=lambda r: abs((r[0] + r[-1]) / 2 / S - near))
        return (run[0], run[-1] + 1)

    def frame(self, b):
        x, y, w, h = b
        S = self.S
        L = self._edge(None, y + h * 0.3, y + h * 0.7, True, x)
        R = self._edge(None, y + h * 0.3, y + h * 0.7, True, x + w)
        T = self._edge(None, x + w * 0.3, x + w * 0.7, False, y)
        B = self._edge(None, x + w * 0.3, x + w * 0.7, False, y + h)
        if None in (L, R, T, B):
            return None
        return L[0] / S, R[1] / S, T[0] / S, B[1] / S    # 边框线外缘

    def offset(self, b):
        fr = self.frame(b)
        if fr is None:
            sys.exit('无法在 PDF 中找到 ζ 框的边框')
        l, r, t, bt = fr
        x, y, w, h = b
        return ((l - x) + (r - x - w)) / 2, ((t - y) + (bt - y - h)) / 2

    def residual(self, b):
        fr = self.frame(b)
        if fr is None:
            return 0.0
        l, r, t, bt = fr
        x, y, w, h = b
        return max(abs(l - x), abs(r - x - w), abs(t - y), abs(bt - y - h))


def main():
    svg, vb = pdf_to_svg()
    a3_downloads()
    lab = labels()
    data = json.loads(DATA.read_text(encoding='utf-8'))

    def secs(lst):
        out = []
        for l in lst:
            if l not in lab:
                sys.exit(f'正文 .aux 中没有标签 {l}')
            if '§' + lab[l] not in out:
                out.append('§' + lab[l])
        return out

    for n in data['nodes'].values():
        n['secs'] = secs(n.pop('sec'))
    for e in data['edges']:
        e['secs'] = secs(e.pop('sec'))
    boxes, labs = coords(vb)
    # 公式标注：按次序对应——内容数据中的 L1, L2, … 即源文件中 lab 节点出现的次序
    if len(data['labels']) != len(labs):
        sys.exit(f'内容数据有 {len(data["labels"])} 个公式标注说明，图中有 {len(labs)} 个标注框，数目不符')
    for n, L in enumerate(data['labels']):
        if L['id'] != f'L{n + 1}':
            sys.exit(f'内容数据中第 {n + 1} 个公式标注的编号是 {L["id"]}，应为 L{n + 1}')
        L['secs'] = secs(L.pop('sec'))
        L['box'] = labs[n]
        # at 为大致位置，仅用于发现次序错位：相差过远时提示，不中断
        ax, ay = L['at']
        bx, by = labs[n][0] + labs[n][2] / 2, labs[n][1] + labs[n][3] / 2
        if (bx - ax) ** 2 + (by - ay) ** 2 > 60 ** 2:
            print(f'提示：标注 {L["id"]}（{L["title"]}）离 at 坐标约 {((bx - ax) ** 2 + (by - ay) ** 2) ** 0.5:.0f} bp，请确认次序未错位')
    missing = set(data['nodes']) - set(boxes)
    if missing:
        sys.exit(f'坐标文件缺少节点 {missing}')
    proof = proofs_data(len(data['edges']))
    page = TEMPLATE.replace('%%SVG%%', svg) \
        .replace('%%PROOF%%', json.dumps(proof)) \
        .replace('%%DATA%%', json.dumps(data, ensure_ascii=False)) \
        .replace('%%BOXES%%', json.dumps(boxes)) \
        .replace('%%VB%%', json.dumps(vb))
    OUT.write_text(page, encoding='utf-8')
    print(f'已生成 {OUT.name}：{len(data["nodes"])} 个节点，{len(data["edges"])} 条关系，{len(data["labels"])} 个公式标注'
          + ('' if proof else '；不含证明要点') + ('；证明要点已加密，凭密码阅读' if proof and 'ct' in proof else ''))


TEMPLATE = r'''<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>黎曼猜想知识谱系图（交互版）</title>
<link rel="stylesheet" href="katex/katex.min.css">
<script defer src="katex/katex.min.js"></script>
<script defer src="katex/contrib/auto-render.min.js"></script>
<style>
  :root { --ink:#1d2330; --muted:#5f6470; --line:#d9dde4; --accent:#194178; --bg:#fbfbfa; }
  * { box-sizing: border-box; }
  body { margin:0; font-family: "Songti SC","STSong","Noto Serif SC",serif; color:var(--ink); background:var(--bg); }
  header { padding:10px 16px; border-bottom:1px solid var(--line); display:flex; gap:16px; align-items:baseline; flex-wrap:wrap; }
  header h1 { font-size:18px; margin:0; color:var(--accent); }
  header .note { font-size:13px; color:var(--muted); }
  header .dl { font-size:13px; margin-left:auto; }
  header .dl a { color:var(--accent); font-weight:bold; text-decoration:none; border:1px solid var(--line); border-radius:6px; padding:1px 7px; background:#fff; }
  header .dl a:hover { border-color:var(--accent); }
  main { display:flex; height:calc(100vh - 52px); }
  #wrap { flex:1 1 auto; position:relative; overflow:hidden; background:#fff; cursor:grab; touch-action:none; }
  #wrap.drag { cursor:grabbing; }
  #map { width:100%; height:100%; display:block; }
  .hot { fill:transparent; stroke:transparent; stroke-width:2.2; cursor:pointer; }
  .hot:hover { fill:rgba(25,65,120,.08); stroke:rgba(25,65,120,.55); }
  .hot.sel { fill:rgba(255,170,0,.10); stroke:#e08a00; }
  .hot.nb { stroke:#2f8f4a; stroke-dasharray:4 3; }
  .hotl { fill:transparent; stroke:transparent; stroke-width:1.6; cursor:pointer; }
  .hotl:hover { fill:rgba(47,143,74,.08); stroke:rgba(47,143,74,.6); }
  .hotl.sel { fill:rgba(255,170,0,.10); stroke:#e08a00; }
  #tools { position:absolute; left:10px; top:10px; display:flex; gap:6px; }
  #tools button { font:inherit; font-size:13px; padding:3px 9px; border:1px solid var(--line); background:#fff; border-radius:6px; cursor:pointer; }
  aside { width:420px; flex:0 0 420px; border-left:1px solid var(--line); overflow:auto; padding:14px 16px 40px; font-size:14.5px; line-height:1.65; }
  aside h2 { font-size:17px; margin:0 0 6px; color:var(--accent); }
  aside h3 { font-size:14px; margin:16px 0 6px; color:var(--muted); font-weight:normal; border-bottom:1px solid var(--line); padding-bottom:3px; }
  .secs { color:var(--muted); font-size:13px; }
  .rel { border:1px solid var(--line); border-radius:8px; padding:7px 9px; margin:7px 0; background:#fff; cursor:pointer; }
  .rel:hover { border-color:#9fb3cf; }
  .rel .to { font-size:13px; color:var(--muted); }
  .badge { display:inline-block; font-size:12px; padding:0 6px; border-radius:4px; margin-left:4px; }
  .b-inbook { background:#e6f2e8; color:#245c32; } .b-cited { background:#eef0f7; color:#2d3f73; }
  .b-def { background:#f2f2f2; color:#444; } .b-rh { background:#fdeedd; color:#8a4b00; } .b-equiv { background:#fbf3d9; color:#6e5300; }
  .hint { color:var(--muted); }
  footer { font-size:12px; color:var(--muted); margin-top:24px; }
  details.pf { margin-top:6px; border-top:1px dashed var(--line); padding-top:4px; }
  details.pf summary { cursor:pointer; color:var(--accent); font-size:13px; }
  .pf ol { margin:4px 0 2px; padding-left:20px; } .pf li { margin:3px 0; }
  .pfst { font-size:12px; color:#8a4b00; }
  #lock { margin-top:18px; padding:9px 10px; border:1px solid var(--line); border-radius:8px; background:#f6f7f9; font-size:13.5px; }
  #lock input { font:inherit; width:150px; padding:2px 6px; margin:0 4px; border:1px solid var(--line); border-radius:5px; }
  #lock button { font:inherit; padding:2px 10px; border:1px solid var(--line); border-radius:5px; background:#fff; cursor:pointer; }
  #lock .err { color:#b00020; }
  @media (max-width: 900px) { main { flex-direction:column; height:auto; } #wrap { height:70vh; } aside { width:auto; flex:none; border-left:none; border-top:1px solid var(--line); } }
</style>
</head>
<body>
<header>
  <h1>黎曼猜想知识谱系图</h1>
  <span class="note">点击函数框或公式标注查看说明；滚轮缩放，拖动平移。§ 为《素数计数与黎曼猜想》节号。</span>
  <span class="dl">下载 A3 全图：<a href="黎曼猜想知识谱系图-A3.pdf" download>PDF</a>（打印用 A3 纸、不缩放）｜<a href="黎曼猜想知识谱系图-A3.svg" download>SVG</a>（矢量图，可插入文档或幻灯片）</span>
</header>
<main>
  <div id="wrap">
    %%SVG%%
    <div id="tools"><button id="zin">放大</button><button id="zout">缩小</button><button id="zreset">全图</button></div>
  </div>
  <aside id="panel">
    <h2>使用说明</h2>
    <p>本页与书中第 16 章的谱系全图为同一底图。点击任一函数框，右侧显示该对象的定义、在全书中的作用，以及与它相连的全部关系（公式、成立条件、证明状态与出处节号）；点击一条关系，图中会标出它连接的另一个对象。点击图中的公式标注，右侧显示这条公式的简单说明。</p>
    <p class="hint">本页为简略版：列出定义、陈述与出处，每条关系附证明要点（点开关系卡片下方的“证明要点”）；完整证明见书中相应章节。</p>
    <h3>证明状态的含义</h3>
    <div id="legend"></div>
    <footer>文字与图形采用 CC BY-NC-SA 4.0 许可。</footer>
  </aside>
</main>
<script>
const DATA = %%DATA%%;
const PROOF = %%PROOF%%;   // 证明要点：{plain: [...]} 为公开，{salt, iv, iter, ct} 为加密；无则为 null
let PROOFS = PROOF && PROOF.plain ? PROOF.plain : null, CUR = null;
try { const c = sessionStorage.getItem('lctProofs'); if (c && PROOF && !PROOFS) PROOFS = JSON.parse(c); } catch (e) {}
const b64d = s => Uint8Array.from(atob(s), c => c.charCodeAt(0));
async function unlock(pw) {
  const base = await crypto.subtle.importKey('raw', new TextEncoder().encode(pw), 'PBKDF2', false, ['deriveKey']);
  const key = await crypto.subtle.deriveKey({name:'PBKDF2', salt:b64d(PROOF.salt), iterations:PROOF.iter, hash:'SHA-256'},
    base, {name:'AES-GCM', length:256}, false, ['decrypt']);
  const pt = await crypto.subtle.decrypt({name:'AES-GCM', iv:b64d(PROOF.iv)}, key, b64d(PROOF.ct));
  return JSON.parse(new TextDecoder().decode(pt));
}
function lockBox() {
  if (!PROOF || PROOFS) return '';
  return `<div id="lock">证明要点需密码阅读：<input id="pw" type="password" autocomplete="off"><button id="pwgo">解锁</button> <span class="err" id="pwerr"></span></div>`;
}
function bindLock() {
  const b = document.getElementById('pwgo'); if (!b) return;
  const go = async () => {
    const pw = document.getElementById('pw').value; if (!pw) return;
    try { PROOFS = await unlock(pw); try { sessionStorage.setItem('lctProofs', JSON.stringify(PROOFS)); } catch (e) {}
          if (CUR) show(CUR); }
    catch (e) { document.getElementById('pwerr').textContent = '密码不对'; }
  };
  b.addEventListener('click', go);
  document.getElementById('pw').addEventListener('keydown', ev => { if (ev.key === 'Enter') go(); });
}
function proofHTML(e, open, bare) {
  if (!PROOFS || !e) return '';
  const p = PROOFS[DATA.edges.indexOf(e)]; if (!p) return '';
  const esc = t => t.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');   // 公式中的 < > 不可当作 HTML
  const body = `${p.status ? `<div class="pfst">${esc(p.status)}</div>` : ''}<ol>${p.steps.map(x => `<li>${esc(x)}</li>`).join('')}</ol>`;
  if (bare) return `<div class="pf">${body}</div>`;   // 公式标注页：直接列出，不折叠
  return `<details class="pf"${open ? ' open' : ''}><summary>证明要点</summary>${body}</details>`;
}
const BOXES = %%BOXES%%;
const VB0 = %%VB%%;
const svg = document.getElementById('map');
const NS = 'http://www.w3.org/2000/svg';
const hot = document.createElementNS(NS, 'g');
svg.appendChild(hot);
const rects = {};
for (const [k, b] of Object.entries(BOXES)) {
  if (!DATA.nodes[k]) continue;
  const r = document.createElementNS(NS, 'rect');
  r.setAttribute('x', b[0]); r.setAttribute('y', b[1]);
  r.setAttribute('width', b[2]); r.setAttribute('height', b[3]);
  r.setAttribute('rx', 5); r.setAttribute('class', 'hot');
  const t = document.createElementNS(NS, 'title'); t.textContent = DATA.nodes[k].title.replace(/\$/g, '');
  r.appendChild(t);
  r.addEventListener('click', ev => { ev.stopPropagation(); show(k); });
  hot.appendChild(r); rects[k] = r;
}
for (const L of DATA.labels) {
  const b = L.box, r = document.createElementNS(NS, 'rect');
  r.setAttribute('x', b[0]); r.setAttribute('y', b[1]);
  r.setAttribute('width', b[2]); r.setAttribute('height', b[3]);
  r.setAttribute('rx', 3); r.setAttribute('class', 'hotl');
  const t = document.createElementNS(NS, 'title'); t.textContent = L.title.replace(/\$/g, '');
  r.appendChild(t);
  r.addEventListener('click', ev => { ev.stopPropagation(); showLabel(L, r); });
  hot.appendChild(r);
}
const panel = document.getElementById('panel');
const legendHTML = Object.entries(DATA['状态']).map(([k, v]) => `<div><span class="badge b-${k}">${v.split('（')[0]}</span> ${v}</div>`).join('');
document.getElementById('legend').innerHTML = legendHTML;
function tex(el) { if (window.renderMathInElement) renderMathInElement(el, {delimiters:[{left:'$', right:'$', display:false}], throwOnError:false}); }
function clearMarks() { document.querySelectorAll('.hot, .hotl').forEach(r => r.classList.remove('sel', 'nb')); }
function showLabel(L, r) {
  clearMarks(); r.classList.add('sel'); CUR = null;
  let h = `<h2>${L.title}</h2><div class="secs">${L.secs.join('，')}<span class="badge b-${L.st}">${DATA['状态'][L.st].split('（')[0]}</span></div>`;
  h += `<h3>说明</h3><div>${L.expl}</div>`;
  if (L.e !== undefined && PROOFS) {
    const e = DATA.edges[L.e];
    h += `<h3>证明要点（所属关系：${DATA.nodes[e.a].title} — ${DATA.nodes[e.b].title}）</h3>` + proofHTML(e, true, true);
  }
  h += `<footer>公式见图中标注。本页为简略版，完整证明见书中相应章节。文字与图形采用 CC BY-NC-SA 4.0 许可。</footer>`;
  panel.innerHTML = h; tex(panel); panel.scrollTop = 0;
}
function show(k) {
  const n = DATA.nodes[k];
  clearMarks(); rects[k].classList.add('sel');
  const rels = DATA.edges.filter(e => e.a === k || e.b === k);
  CUR = k;
  let h = `<h2>${n.title}</h2><div class="secs">${n.secs.join('，')}</div>`;
  h += `<h3>定义</h3><div>${n.def}</div><h3>在全书中的作用</h3><div>${n.role}</div>`;
  h += `<h3>相关关系（${rels.length}）</h3>`;
  rels.forEach((e, i) => {
    const o = e.a === k ? e.b : e.a;
    const to = o === k ? '自身（延拓或改写）' : DATA.nodes[o].title;
    h += `<div class="rel" data-o="${o}"><div class="to">${e.a === k ? '→' : '←'} ${to}<span class="badge b-${e.st}">${DATA['状态'][e.st].split('（')[0]}</span></div><div>${e.f}</div><div class="secs">${e.secs.join('，')}</div>${proofHTML(e)}</div>`;
  });
  h += lockBox();
  h += `<footer>本页为简略版，完整证明见书中相应章节。文字与图形采用 CC BY-NC-SA 4.0 许可。</footer>`;
  panel.innerHTML = h; tex(panel); panel.scrollTop = 0;
  bindLock();
  panel.querySelectorAll('details.pf').forEach(d => d.addEventListener('click', ev => ev.stopPropagation()));
  panel.querySelectorAll('.rel').forEach(d => d.addEventListener('click', () => {
    Object.values(rects).forEach(r => r.classList.remove('nb'));
    const o = d.dataset.o; if (o !== k) rects[o].classList.add('nb');
  }));
}
// 缩放与平移
let vb = VB0.slice();
function setVB() { svg.setAttribute('viewBox', vb.join(' ')); }
function zoom(f, cx, cy) {
  const nw = Math.min(Math.max(vb[2] * f, VB0[2] / 12), VB0[2] * 1.2), nh = nw * VB0[3] / VB0[2];
  if (cx === undefined) { cx = vb[0] + vb[2] / 2; cy = vb[1] + vb[3] / 2; }
  vb = [cx - (cx - vb[0]) * nw / vb[2], cy - (cy - vb[1]) * nh / vb[3], nw, nh]; setVB();
}
function toSVG(ev) { const p = svg.createSVGPoint(); p.x = ev.clientX; p.y = ev.clientY; return p.matrixTransform(svg.getScreenCTM().inverse()); }
const wrap = document.getElementById('wrap');
wrap.addEventListener('wheel', ev => { ev.preventDefault(); const p = toSVG(ev); zoom(ev.deltaY > 0 ? 1.15 : 1 / 1.15, p.x, p.y); }, {passive:false});
let drag = null;
wrap.addEventListener('pointerdown', ev => { if (ev.target.closest('#tools')) return; drag = {x:ev.clientX, y:ev.clientY, vb:vb.slice()}; wrap.classList.add('drag'); });
window.addEventListener('pointermove', ev => {
  if (!drag) return;
  const s = vb[2] / svg.getBoundingClientRect().width;
  vb[0] = drag.vb[0] - (ev.clientX - drag.x) * s; vb[1] = drag.vb[1] - (ev.clientY - drag.y) * s; setVB();
});
window.addEventListener('pointerup', () => { drag = null; wrap.classList.remove('drag'); });
document.getElementById('zin').onclick = () => zoom(1 / 1.4);
document.getElementById('zout').onclick = () => zoom(1.4);
document.getElementById('zreset').onclick = () => { vb = VB0.slice(); setVB(); };
window.addEventListener('load', () => tex(panel));
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
