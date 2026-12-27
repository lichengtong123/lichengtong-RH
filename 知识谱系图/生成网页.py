#!/usr/bin/env python3
"""由 谱系图-网页版.pdf / .coords、正文 .aux 与 内容-简略版.json 生成交互网页 index.html。

用法：python3 生成网页.py
依赖：pdftotext（定位习题）、pdftoppm（poppler，用于实测坐标）；pdftocairo（poppler）或 dvisvgm（TeX 发行版自带），二者有一即可。
"""
import json, re, subprocess, shutil, html, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PDF = HERE / '谱系图-网页版.pdf'
COORDS = HERE / '谱系图-网页版.coords'
BOOK = HERE.parent / '书稿'   # 取节号用的正文目录
AUX = BOOK / '素数计数与黎曼猜想-预印本.aux'
DATA = HERE / '内容-简略版.json'
SVG = HERE / '谱系图.svg'
A3_SRC = BOOK / '谱系关系全图-A3-C.pdf'                 # A3 单页放大版（随书附图）
CORE = BOOK / '图谱' / '谱系关系图-core-B.tex'
A3_PDF = HERE / '黎曼猜想知识谱系图-A3.pdf'          # 供下载
A3_SVG = HERE / '黎曼猜想知识谱系图-A3.svg'
OUT = HERE / 'index.html'
LEAN_STATUS = HERE.parent / '命题的形式化验证-Lean4' / 'BookTheorems' / 'Genealogy' / 'Status.md'
LEAN_PAGE = '../命题的形式化验证-Lean4/谱系图-形式化状态.html'   # 形式化状态图（相对于 index.html）
PROOF_SRC = HERE / '证明要点.json'        # 各条关系的证明要点（按 内容-简略版.json 中 edges 的次序）
PROOF_ITER = 310000                     # PBKDF2-SHA256 迭代次数


def prepare(data):
    lessons = json.loads((HERE / '详细推导.json').read_text(encoding='utf-8'))
    if len(lessons) != len(data['edges']) or len(lessons) != 28:
        sys.exit('推导与关系数量不符')
    exercises, solutions = {}, {}
    for pdf in sorted((HERE.parent / '习题与解答').glob('第*/*.pdf')):
        pages = subprocess.check_output(['pdftotext', '-layout', str(pdf), '-']).decode().split('\f')
        for page, body in enumerate(pages, 1):
            for num, desc in re.findall(r'(?m)^[ \t]*习题[ \t]*(\d+\.\d+)[ \t]+(.+)$', body):
                url = f'../{pdf.relative_to(HERE.parent)}#page={page}'
                if '（题目）' in desc:
                    solutions[num] = url
                elif '⋆' in desc or '★' in desc:
                    exercises[num] = url
    apps = dict(zip('ABCDEFGHI', ['Möbius 反演','Abel 求和与 Stieltjes 积分','Hankel 围道','Weierstrass 乘积','Jensen 公式','素数定理的误差估计','Hardy 定理','重数方法与近期证明的数学背景','显式公式中常数项的确定']))
    for i, (d, edge) in enumerate(zip(lessons, data['edges'])):
        if (d['id'] != i or d['ends'] != [edge['a'], edge['b']] or
                len(d['steps']) < 3 or not d['formula'] or
                any(j == i or not 0 <= j < len(lessons) for j in d['before'] + d['after'])):
            sys.exit(f'请检查第 {i+1} 条推导')
        edge['name'] = d['title']
        edge['formula'] = d['formula']
        refs = edge['sources'] = []
        for key in d['read']:
            if key in apps:
                refs.append(['附录 ' + key + '　' + apps[key], ''])
            elif '.' in key:
                if key not in exercises or key not in solutions:
                    sys.exit('未找到习题 ' + key)
                refs.extend([['习题 ' + key, exercises[key]], ['解答 ' + key, solutions[key]]])
            else:
                note, = (HERE.parent / '学习笔记').glob(key + '-*.pdf')
                refs.append(['笔记 ' + key + '　' + note.stem[3:], '../学习笔记/' + note.name])
                folder = '数值计算/numerical/note' + key
                if (HERE.parent / folder / 'README.md').is_file():
                    refs.append(['复算 ' + key, '../' + folder + '/README.md'])
    return lessons


def proofs_data(lessons):
    """读取证明要点。默认原样嵌入网页，公开阅读；若设置环境变量 LCT_PROOF_PASSWORD，则改为加密嵌入、凭该密码阅读
    （PBKDF2-SHA256 派生密钥，AES-256-GCM，需要 Python 的 cryptography 包）。"""
    n_edges = len(lessons)
    import os
    pf = json.loads(PROOF_SRC.read_text(encoding='utf-8'))
    if len(pf['edges']) != n_edges:
        sys.exit(f'证明要点有 {len(pf["edges"])} 条，内容数据有 {n_edges} 条关系，数目不符')
    for summary, detail in zip(pf['edges'], lessons):
        summary['detail'] = detail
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


def lean_status():
    """读取形式化状态（Status.md 为唯一来源）：各标注与各节点框内条目的程序号和状态。找不到时返回 None，网页不显示这一行。"""
    if not LEAN_STATUS.exists():
        print(f'提示：找不到 {LEAN_STATUS}，网页不显示 Lean 形式化状态')
        return None
    labels, nodes = {}, {}
    for line in LEAN_STATUS.read_text(encoding='utf-8').splitlines():
        c = [x.strip() for x in line.strip().strip('|').split('|')]
        if re.match(r'L\d+$', c[0]) and len(c) == 5:
            labels[c[0]] = {'pid': 'L%02d' % int(c[0][1:]), 'st': c[2]}
        elif re.match(r'N\d\d$', c[0]) and len(c) == 6:
            nodes.setdefault(c[1].strip('`'), []).append({'pid': c[0], 'item': c[2], 'st': c[3]})
    return {'page': LEAN_PAGE, 'labels': labels, 'nodes': nodes}


def main():
    svg, vb = pdf_to_svg()
    if '--web-only' not in sys.argv:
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
    data['jTheorems'] = [lab['thm:ef-explicit-J'], lab['thm:J-constant']]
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
    data['lean'] = lean_status()
    proof = proofs_data(prepare(data))
    page = TEMPLATE.replace('%%SVG%%', svg) \
        .replace('%%PROOF%%', json.dumps(proof)) \
        .replace('%%DATA%%', json.dumps(data, ensure_ascii=False)) \
        .replace('%%BOXES%%', json.dumps(boxes)) \
        .replace('%%VB%%', json.dumps(vb))
    OUT.write_text(page, encoding='utf-8')
    print(f'已生成 {OUT.name}：{len(data["nodes"])} 个节点，{len(data["edges"])} 条关系，{len(data["labels"])} 个公式标注'
          + ('' if proof else '；不含证明要点') + ('；证明要点已加密，凭密码阅读' if proof and 'ct' in proof else ''))


TEMPLATE = (HERE / '网页模板.html').read_text(encoding='utf-8')

if __name__ == '__main__':
    main()
