#!/usr/bin/env python3
"""生成"形式化状态谱系图"：在谱系图上为每条公式或命题加彩色线框（颜色表示 Lean 4 形式化状态），
并在线框左上角标出程序号（L01–L34、N01–N28）。

输入（均为相对路径，须保持主仓库目录结构）：
  工具/谱系图-形式化版.pdf、.coords   底图与坐标：由 工具/谱系图-形式化版.tex 用 XeLaTeX 编译得到
                                      （与书稿同一源文件，去掉了出处节号）
  ../知识谱系图/index.html            取各标注与节点的标题（由 知识谱系图/生成网页.py 生成）
  ../知识谱系图/生成网页.py           借用其中按位图实测边框的坐标校正
  BookTheorems/Genealogy/Status.md    形式化状态与程序号（唯一来源）
输出（本目录的上一级，即 命题的形式化验证-Lean4/）：
  谱系图-形式化状态.html   交互版（单文件，离线可读）
  谱系图-形式化状态.svg    静态版（底图 + 线框 + 程序号 + 图例，可嵌入 README）

依赖：poppler 的 pdftotext、pdftoppm、pdftocairo。
用法：先在 工具/ 下 xelatex 谱系图-形式化版.tex 两遍，再运行 python3 工具/生成形式化谱系图.py
本脚本只读取书稿与知识谱系图目录中的文件，不修改它们。
"""
import html, importlib.util, json, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent                                   # 命题的形式化验证-Lean4
GEN = ROOT.parent / '知识谱系图'
BASE_PDF = HERE / '谱系图-形式化版.pdf'
BASE_TEX = HERE / '谱系图-形式化版.tex'
COORDS = HERE / '谱系图-形式化版.coords'
TABLE = HERE / '程序号表.tex'                          # 第几处 \secp → 程序号与状态色，由本脚本写出
TEX_COLOR = {'已验证': 'secp-ok', '已定义': 'secp-def', '部分': 'secp-part', '未验证': 'secp-no', '未定义': 'secp-undef'}
CORE = ROOT.parent / '书稿' / '图谱' / '谱系关系图-core-B.tex'
GEN_HTML = GEN / 'index.html'
STATUS = ROOT / 'BookTheorems' / 'Genealogy' / 'Status.md'
LABELS_LEAN = 'BookTheorems/Genealogy/Labels.lean'     # 相对于输出文件
OUT_HTML = ROOT / '谱系图-形式化状态.html'
OUT_SVG = ROOT / '谱系图-形式化状态.svg'

COLORS = {'已验证': '#2e9d5b', '部分': '#e0a100', '未验证': '#98a2a8'}
ITEM_COLORS = {'已验证': '#2e9d5b', '已定义': '#2a8fb0', '部分': '#e0a100',   # 定义与定理分色：定义只需写出，没有可证的内容
               '未验证': '#98a2a8', '未定义': '#b9c0c4'}
LEGEND_H = 86                                        # 图例放在底图下方，不覆盖底图内容

TEX = [(r'\operatorname{Li}', 'Li'), (r'\operatorname{li}', 'li'), (r'\operatorname{Ei}', 'Ei'),
       (r'\vartheta', 'ϑ'), (r'\Gamma', 'Γ'), (r'\Lambda', 'Λ'), (r'\theta', 'θ'), (r'\zeta', 'ζ'),
       (r'\psi', 'ψ'), (r'\mu', 'μ'), (r'\pi', 'π'), (r'\xi', 'ξ'), ('_0', '₀')]


def plain(s):
    """把标题中的简单 LaTeX 换成 Unicode（本页不加载公式库）。"""
    for a, b in TEX:
        s = s.replace(a, b)
    return s.replace('$', '')


GITHUB = 'https://github.com/lichengtong123/lichengtong-RH/blob/main/命题的形式化验证-Lean4/'
MATHLIB_DOC = 'https://leanprover-community.github.io/mathlib4_docs/find/?pattern='
SNIP_DIR = HERE / '在线片段'                            # 可在线运行的自足片段（只 import Mathlib）
SNIP_PASS = SNIP_DIR / '通过.txt'                      # 本机用固定版本检查通过的片段：名称与内容摘要
SNIP_MAX = 1000                                        # 片段超过这么多行就不提供运行按钮
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?'
                  r'(?:theorem|lemma|def|abbrev|structure|instance)\s+([^\s:({\[]+)')
STOP = re.compile(r'^(?:@\[|/--|/-!|--|theorem |lemma |def |abbrev |noncomputable |private |protected |structure |instance '
                  r'|end\b|section\b|namespace\b|open\b|variable\b|#|example\b|set_option\b|attribute\b)')
IDENT = re.compile(r"(?<![\w.'])((?:[^\W\d][\w'₀-₉]*\.)*[^\W\d][\w'₀-₉]*)")


def lean_index():
    """BookTheorems、BookExamples 下全部 .lean 文件中的定义与定理。
    返回 (full, short)：full 为全名 → 条目；short 为短名 → 条目列表（谱系图目录在前）。
    条目含所在文件、起止行、原文，以及声明处的命名空间、生效的 open 与 variable。"""
    full, short = {}, {}
    files = sorted(list(ROOT.glob('BookTheorems/**/*.lean')) + list(ROOT.glob('BookExamples/**/*.lean')),
                   key=lambda f: ('Genealogy' not in str(f), str(f)))
    for f in files:
        lines = f.read_text(encoding='utf-8').split('\n')
        rel = str(f.relative_to(ROOT))
        ns, scopes = [], [{'open': [], 'var': []}]           # 命名空间与 section 嵌套
        for i, line in enumerate(lines):
            s = line.rstrip()
            if m := re.match(r'^namespace\s+(\S+)', s):
                ns.append(m.group(1)); scopes.append({'open': [], 'var': []}); continue
            if re.match(r'^(?:noncomputable\s+)?section\b', s):
                scopes.append({'open': [], 'var': []}); continue
            if re.match(r'^end\b', s):
                name = s[3:].strip()
                if ns and name == ns[-1]:
                    ns.pop()
                if len(scopes) > 1:
                    scopes.pop()
                continue
            if re.match(r'^open\b', s) and not s.endswith(' in'):
                scopes[-1]['open'].append(s); continue
            if re.match(r'^variable\b', s):
                scopes[-1]['var'].append(s); continue
            m = DECL.match(line)
            if not m:
                continue
            a = i
            if i > 0 and lines[i - 1].rstrip().endswith('-/'):   # 连同上方的文档注释
                k = i - 1
                while k >= 0 and not lines[k].lstrip().startswith('/--'):
                    k -= 1
                if k >= 0:
                    a = k
            while a > 0 and re.match(r'^open\b.*\bin\s*$', lines[a - 1]):   # 只作用于这一声明的 open … in
                a -= 1
            b = i + 1
            while b < len(lines) and not (lines[b] and not lines[b][0].isspace() and STOP.match(lines[b])):
                b += 1
            while b > i + 1 and not lines[b - 1].strip():
                b -= 1
            nsname = '.'.join(ns)
            fn = (nsname + '.' if nsname else '') + m.group(1)
            e = {'full': fn, 'ns': nsname, 'file': rel, 'a': a + 1, 'b': b, 'text': '\n'.join(lines[a:b]),
                 'open': [o for sc in scopes for o in sc['open']], 'var': [v for sc in scopes for v in sc['var']]}
            full.setdefault(fn, e)
            short.setdefault(fn.split('.')[-1], []).append(e)
    return full, short


def resolve(tok, ctx, full, short):
    """在声明 ctx 的上下文中解析标识符 tok：全名、本命名空间、open 的命名空间，最后按唯一短名。"""
    if tok in full:
        return full[tok]
    parts = ctx['ns'].split('.') if ctx['ns'] else []
    for k in range(len(parts), 0, -1):
        c = '.'.join(parts[:k]) + '.' + tok
        if c in full:
            return full[c]
    for o in ctx['open']:
        for n in o.split()[1:]:
            if n in ('scoped',) or n.startswith('('):
                continue
            if (c := n + '.' + tok) in full:
                return full[c]
    cand = short.get(tok, [])
    if len(cand) == 1 and '.' not in tok:
        return cand[0]
    if '.' in tok:                                     # h.foo、lemma.aestronglyMeasurable 之类：取前缀
        return resolve(tok.rsplit('.', 1)[0], ctx, full, short)
    return None


def closure(e, full, short):
    """声明 e 依赖的本仓库声明（含自身），按依赖先后排列。"""
    order, seen = [], set()

    def visit(x, depth=0):
        if x['full'] in seen or depth > 60:
            return
        seen.add(x['full'])
        body = re.sub(r'/-.*?-/', '', x['text'], flags=re.S)
        body = re.sub(r'--[^\n]*', '', body)
        for tok in dict.fromkeys(IDENT.findall(body)):
            y = resolve(tok, x, full, short)
            if y and y['full'] != x['full']:
                visit(y, depth + 1)
        order.append(x)
    visit(e)
    return order


def snippet(e, full, short):
    """自足片段：import Mathlib，依次写出所依赖的本仓库声明（各在原命名空间内，带原有的 open 与 variable）。"""
    decls = closure(e, full, short)
    out = ['import Mathlib', '', f'-- 程序号对应的 Lean 声明 {e["full"]} 及其依赖，取自 lichengtong-RH 仓库', '',
           'noncomputable section', '']
    made = set()
    for d in decls:
        opens = []
        for o in d['open']:
            names = [n for n in o.split()[1:] if not n.startswith('(') and n != 'scoped']
            own = [n for n in names if n.startswith(('BookTheorems', 'BookExamples'))]
            if all(any(m == n or m.startswith(n + '.') for m in made) for n in own):
                opens.append(o)
        if d['ns']:
            out.append(f'namespace {d["ns"]}')
        out += opens + d['var'] + [d['text']]
        if d['ns']:
            out.append(f'end {d["ns"]}')
            made.add(d['ns'])
        out.append('')
    out.append('end')
    out += ['', '-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；',
            '-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。',
            'open Lean Elab Command in',
            'run_cmd do',
            f'  let n := `{e["full"]}',
            '  let axs ← Lean.collectAxioms n',
            '  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then',
            '    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"',
            '  else',
            '    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"',
            '',
            '-- 依赖的公理列表',
            f'#print axioms {e["full"]}']
    return '\n'.join(out) + '\n', len(decls)


def passed():
    """本机检查通过的片段：名称 → 内容摘要。"""
    if not SNIP_PASS.exists():
        return {}
    return dict(l.split()[:2] for l in SNIP_PASS.read_text(encoding='utf-8').splitlines() if len(l.split()) >= 2)


def code_of(names, full, short, ok):
    """Status.md 中列出的 Lean 名称 → 页面上显示的代码块；本仓库没有的（Mathlib 的定义等）给出文档链接。
    片段通过本机检查的，附在线运行所需的代码。"""
    import hashlib
    out = []
    for n in names:
        if n.endswith('.lean'):
            continue
        e = full.get(n) or resolve(n, {'ns': 'BookTheorems.Genealogy', 'open': []}, full, short)
        if not e:
            out.append({'name': n, 'url': MATHLIB_DOC + n})
            continue
        c = {'name': n, 'file': e['file'], 'a': e['a'], 'b': e['b'], 'text': e['text'],
             'url': f'{GITHUB}{e["file"]}#L{e["a"]}-L{e["b"]}'}
        refs = []
        for rn in dict.fromkeys(re.findall(r'BookTheorems\.(?:Ch|App)\w+\.\w+', e['text'])):
            h = full.get(rn)
            if h and h['full'] != e['full']:
                refs.append({'name': rn.split('.')[-1], 'file': h['file'], 'a': h['a'], 'b': h['b'], 'text': h['text'],
                             'url': f'{GITHUB}{h["file"]}#L{h["a"]}-L{h["b"]}'})
        c['refs'] = refs
        snip, nd = snippet(e, full, short)
        key = e['full'].split('.')[-1]
        if snip.count('\n') <= SNIP_MAX:
            SNIP_DIR.mkdir(exist_ok=True)
            p = SNIP_DIR / f'{key}.lean'
            if not p.exists() or p.read_text(encoding='utf-8') != snip:
                p.write_text(snip, encoding='utf-8')
            if ok.get(key) == hashlib.sha1(snip.encode()).hexdigest()[:12]:
                c['run'] = snip
                c['runLines'] = snip.count('\n')
        out.append(c)
    return out


TC_REF = HERE / 'TauCeti引用.json'                     # Tau Ceti 中对应定理的源码摘录（固定在某一提交）


def tauceti_refs():
    """Tau Ceti 中已有的定理：全名 → 文件、行号、原文。由 Tau Ceti 仓库摘录，见 TauCeti引用.json。"""
    if not TC_REF.exists():
        return None
    return json.loads(TC_REF.read_text(encoding='utf-8'))


def ext_of(note, tc):
    """说明栏中点名的 Tau Ceti 定理 → 页面上显示的外部代码块（不能在线运行）。"""
    if not tc:
        return []
    out = []
    for n in dict.fromkeys(re.findall(r'`([^`]+)`', note)):
        d = tc['decls'].get(n)
        if d:
            out.append({'name': n, 'file': d['file'], 'a': d['a'], 'b': d['b'], 'text': d['text'],
                        'commit': tc['commit'][:7],
                        'url': f"https://github.com/TauCetiProject/TauCeti/blob/{tc['commit']}/{d['file']}#L{d['a']}-L{d['b']}"})
    return out


def read_generated():
    """标注与节点的标题、所在连线（交互推导版的数据）。"""
    text = GEN_HTML.read_text(encoding='utf-8')
    i = text.index('const DATA = ') + len('const DATA = ')
    data, _ = json.JSONDecoder().raw_decode(text[i:])
    return data


def read_layout():
    """底图 SVG 与各节点框、标注框的坐标（SVG 坐标 x, y, w, h），坐标校正借用 知识谱系图/生成网页.py。"""
    if not BASE_PDF.exists() or not COORDS.exists():
        sys.exit(f'找不到 {BASE_PDF.name} 或 {COORDS.name}：请先在 工具/ 下用 XeLaTeX 编译 {BASE_TEX.name} 两遍')
    if CORE.exists() and BASE_PDF.stat().st_mtime < max(CORE.stat().st_mtime, BASE_TEX.stat().st_mtime):
        print(f'注意：{BASE_PDF.name} 早于谱系图源文件，请重新编译 {BASE_TEX.name}')
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / 'base.svg'
        try:
            subprocess.run(['pdftocairo', '-svg', str(BASE_PDF), str(out)], check=True)
        except (OSError, subprocess.CalledProcessError) as err:
            sys.exit(f'需要 poppler 的 pdftocairo：{err}')
        svg = out.read_text(encoding='utf-8')
    vb = [float(v) for v in re.search(r'viewBox="([\d.\s-]+)"', svg).group(1).split()]
    d = {}
    for line in COORDS.read_text(encoding='utf-8').split('\n'):
        p = line.split()
        if len(p) == 5:
            d[p[0]] = [float(v) for v in p[1:]]
    bx0, by0, bx1, by1 = d.pop('BBOX')
    f = 72 / 72.27                                     # TeX 的 pt 换算为 PDF/SVG 的 bp
    top, left = by1, bx1 - vb[2] / f
    raw = {k: [(x0 - left) * f, (top - y1) * f, (x1 - x0) * f, (y1 - y0) * f]
           for k, (x0, y0, x1, y1) in d.items()}
    spec = importlib.util.spec_from_file_location('gen_web', GEN / '生成网页.py')
    gen = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gen)
    dx, dy = gen.Raster(BASE_PDF).offset(raw['zeta'])
    boxes = {k: [x + dx, y + dy, w, h] for k, (x, y, w, h) in raw.items()}
    return svg, ({k: v for k, v in boxes.items() if not re.fullmatch(r'L\d+', k)},
                 {k: v for k, v in boxes.items() if re.fullmatch(r'L\d+', k)})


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


def read_nodes():
    """Status.md"节点框内容"一节：首列为反引号中的节点 id。"""
    text = STATUS.read_text(encoding='utf-8')
    if '## 节点框内容' not in text:
        return {}
    part = text.split('## 节点框内容', 1)[1].split('\n## ', 1)[0]
    items = {}
    for line in part.splitlines():
        if not re.match(r'\| N\d\d \|', line):
            continue
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if len(cells) != 6:
            sys.exit(f'节点框表中这一行的列数不对：{line[:60]}')
        pid, node, item, st, lean, note = cells
        if st not in ITEM_COLORS:
            sys.exit(f'节点框条目的状态"{st}"不在 {list(ITEM_COLORS)} 中')
        nid = node.strip('`')
        items.setdefault(nid, []).append({'pid': pid, 'item': item, 'st': st,
                                         'lean': re.findall(r'`([^`]+)`', lean), 'note': note})
    return items


def node_state(items):
    good = sum(1 for x in items if x['st'] in ('已验证', '已定义'))
    if good == len(items):
        return '已验证'
    if good == 0 and all(x['st'] in ('未验证', '未定义') for x in items):
        return '未验证'
    return '部分'


def read_recommended():
    """Status.md 末尾"推荐阅读的形式化证明"一节：形如 `- L2：说明` 的行。"""
    text = STATUS.read_text(encoding='utf-8')
    if '## 推荐阅读' not in text:
        return []
    part = text.split('## 推荐阅读', 1)[1]
    return [(m.group(1), m.group(2).strip()) for m in re.finditer(r'(?m)^- (L\d+)：(.+)$', part)]


def md_inline(s):
    """Status.md 说明栏中只用到行内代码。"""
    return re.sub(r'`([^`]+)`', r'<code>\1</code>', html.escape(s, quote=False))


# 节点框内各条公式或命题的开头：按 Status.md 中该节点各行的顺序，给出开头处的词（pdftotext 切分的词）。
# 每项为 (词, 第几个匹配, 词内的子串)：同一框内有多个相同的词时按从上到下、从左到右计数；
# 子串用于开头落在词中间的情形（如"§7.5，Stirling"中的 Stirling）；词末加 * 表示按前缀匹配。
# 谱系底图改版后须核对。
ANCHORS = {
    'J': [('J(x)', 0, None)],
    'pi': [('π(x)', 0, None)],
    'th': [('θ(x)', 0, None)],
    'ps': [('ψ(x)', 0, None)],
    'mu': [('µ(n)', 0, None)],
    'Lam': [('Λ(n)', 0, None)],
    'Li': [('Li(x)', 1, None), ('li(z)', 0, None), ('li(x', 0, None)],
    'gamma': [('Γ(s)', 0, None), ('亚纯延拓；极点为', 0, None), ('余元*', 0, None),
              ('*Stirling', 0, 'Stirling')],
    'zeta': [('ζ(s)', 0, None), ('s', 1, None), ('非对称函数方程', 0, None), ('⇕*', 0, None),
             ('对称函数方程', 0, None)],
    'xi': [('ξ(s)', 1, None)],
    'NT': [('N', 1, None)],
    'zero': [('开临界带', 0, None), ('临界线：其上非平凡零点无穷多', 0, None), ('平凡零点', 0, None),
             ('非平凡零点关于实轴与临界线对称', 0, None)],
    'rh': [('黎曼猜想', 0, None)],
    'eq': [('RH', 0, None)],
    'prod': [('Hadamard', 0, None)],
    'xiRH': [('Ξ(z)', 0, None)],
}


# 这些节点框内各条按"从开头词起、向右、取若干行"定框（零点框内有示意图，不能按纵向分段）。
# 手工微调（单位 pt，向下为正）：glyphs=True 时连同底图上该条的文字一起移动，否则只移动线框
NUDGE = {'N10': (2.0, True), 'N17': (2.0, True), 'N22': (2.0, True), 'L09': (-2.0, False)}
LAST_SECP = {'N17'}                                    # 一条有几处节号时，这些条的程序号写在最后一处（默认第一处）


def shift_glyphs(body, r, dy):
    """把底图 SVG 中基线落在矩形 r 内的字形（<use x= y=>）下移 dy。"""
    def mv(m):
        x, y = float(m.group(2)), float(m.group(3))
        if r[0] - 0.5 <= x <= r[2] + 0.5 and r[1] - 0.5 <= y <= r[3] + 0.5:
            return f'{m.group(1)}x="{m.group(2)}" y="{y + dy:.6f}"'
        return m.group(0)
    return re.sub(r'(<use [^>]*?)x="([\d.]+)" y="([\d.]+)"', mv, body)


LINES = {'zero': [1, 2, 1, 1]}


def read_words():
    """用 pdftotext -bbox 读出网页版底图 PDF 中每个词的位置（与底图 SVG 同一坐标）。"""
    pdf = BASE_PDF
    try:
        out = subprocess.run(['pdftotext', '-bbox', str(pdf), '-'], check=True,
                             capture_output=True).stdout.decode('utf-8')
    except (OSError, subprocess.CalledProcessError) as err:
        sys.exit(f'需要 poppler 的 pdftotext 读取 {pdf.name}：{err}')
    raw = [(float(a), float(b), float(c), float(d), html.unescape(t)) for a, b, c, d, t in re.findall(
        r'<word xMin="([\d.]+)" yMin="([\d.]+)" xMax="([\d.]+)" yMax="([\d.]+)">(.*?)</word>', out)]
    # 定位记号 @n@（未生成程序号表时 \secp 的输出）：记下第 n 处的位置
    wd = lambda u: sum(1.0 if ord(c) < 0x2E80 else 1.9 for c in u)
    for x0, y0, x1, y1, t in raw:
        for m in re.finditer(r'@(\d+)@', t):
            MARKS[int(m.group(1))] = (x0 + (x1 - x0) * wd(t[:m.start()]) / wd(t), (y0 + y1) / 2)
    # 匹配锚点时不看定位记号与程序号（词框不变，线框仍把它们框进去）
    return [(x0, y0, x1, y1, re.sub(r'@\d+@|[LN]\d\d', '', t), t) for x0, y0, x1, y1, t in raw]


MARKS = {}


class Ink:
    """把网页版底图 PDF 渲染成灰度位图，用来按字形的实际墨迹确定线框（pdftotext 给出的词框按字体度量，
    大型运算符、分式等的墨迹会超出它）。"""
    S = 4                                              # 每 pt 的像素数

    def __init__(self, pdf):
        try:
            out = subprocess.run(['pdftoppm', '-gray', '-r', str(72 * self.S), '-singlefile', str(pdf)],
                                 check=True, capture_output=True).stdout
        except (OSError, subprocess.CalledProcessError) as err:
            sys.exit(f'需要 poppler 的 pdftoppm 渲染 {pdf.name}：{err}')
        m = re.match(rb'P5\s+(\d+)\s+(\d+)\s+(\d+)\s', out)
        self.w, self.h = int(m.group(1)), int(m.group(2))
        self.px = out[m.end():]

    exclude = ()                                       # 不计入的区域（像素坐标），用于排除相邻条目的字

    def dark(self, x, y):
        if not (0 <= x < self.w and 0 <= y < self.h and self.px[y * self.w + x] < 170):
            return False
        return not any(a <= x <= c and b <= y <= d for a, b, c, d in self.exclude)

    def row(self, y, x0, x1):
        return sum(self.dark(x, y) for x in range(x0, x1 + 1))

    def col(self, x, y0, y1):
        return sum(self.dark(x, y) for y in range(y0, y1 + 1))

    def fit(self, r, grow_v=3.0, grow_h=1.5, pad=1.0, exclude=()):
        """先把矩形收缩到其中的墨迹，再向外扩展到相连的墨迹（不越过整行或整列的框线），最后四周留 pad。"""
        S = self.S
        self.exclude = [(int(a * S), int(b * S), int(c * S) + 1, int(d * S) + 1) for a, b, c, d in exclude]
        x0, y0, x1, y1 = (int(r[0] * S), int(r[1] * S), int(r[2] * S), int(r[3] * S))
        while y0 < y1 and not self.row(y0, x0, x1):
            y0 += 1
        while y1 > y0 and not self.row(y1, x0, x1):
            y1 -= 1
        while x0 < x1 and not self.col(x0, y0, y1):
            x0 += 1
        while x1 > x0 and not self.col(x1, y0, y1):
            x1 -= 1
        line = lambda n, total: 0 < n < 0.6 * total          # 有墨迹但不是贯穿的框线

        for _ in range(int(grow_v * S)):
            n = self.row(y0 - 1, x0, x1)
            if not line(n, x1 - x0 + 1):
                break
            y0 -= 1
        for _ in range(int(grow_v * S)):
            n = self.row(y1 + 1, x0, x1)
            if not line(n, x1 - x0 + 1):
                break
            y1 += 1
        for _ in range(int(grow_h * S)):
            n = self.col(x0 - 1, y0, y1)
            if not line(n, y1 - y0 + 1):
                break
            x0 -= 1
        for _ in range(int(grow_h * S)):
            n = self.col(x1 + 1, y0, y1)
            if not line(n, y1 - y0 + 1):
                break
            x1 += 1
        self.exclude = ()
        return (x0 / S - pad, y0 / S - pad, (x1 + 1) / S + pad, (y1 + 1) / S + pad)


def label_start(words, box):
    """公式标注的开头：标注框内最左一列（离最左端 24 pt 以内）中最上面的词的左上角。"""
    x, y, w, h = box
    inside = [t for t in words if x - 1 <= t[0] and t[2] <= x + w + 1 and y - 1 <= t[1] and t[3] <= y + h + 1]
    if not inside:
        return x + 2, y + 2
    left = min(t[0] for t in inside)
    col = [t for t in inside if t[0] <= left + 24]
    top = min(t[1] for t in col)
    t = min((t for t in col if t[1] <= top + 2.5), key=lambda t: t[0])   # 最上一行中最左的词
    return t[0], t[1]


def matcher(word):
    """锚点词的匹配：'X*' 以 X 开头，'*X' 含有 X，否则须完全相同。"""
    if word.endswith('*'):
        return lambda t: t.startswith(word[:-1])
    if word.startswith('*'):
        return lambda t: word[1:] in t
    return lambda t: t == word


def locate(words, box, word, nth, sub, node):
    """在节点框 box 内找第 nth 个文字为 word 的词，返回开头处（左上角）的坐标。"""
    x, y, w, h = box
    match = matcher(word)
    hits = sorted((t for t in words if match(t[4]) and x - 1 <= t[0] and t[2] <= x + w + 1
                   and y - 1 <= t[1] and t[3] <= y + h + 1), key=lambda t: (round(t[1]), t[0]))
    if len(hits) <= nth:
        sys.exit(f'节点 {node}：框内找不到第 {nth + 1} 个"{word}"，请核对 ANCHORS')
    x0, y0, x1, _, text = hits[nth][:5]
    raw = hits[nth][5] if len(hits[nth]) > 5 else text  # 词框含定位记号或程序号，按原文计算比例
    if sub:
        wd = lambda u: sum(1.0 if ord(c) < 0x2E80 else 1.9 for c in u)   # 汉字约占两个西文字宽
        x0 += (x1 - x0) * wd(raw[:raw.index(sub)]) / wd(raw)
    return x0, y0


def item_rects(words, box, node, anchors, pad=0.7):
    """节点框内各条所占的矩形（由框内的词的位置算出）。

    一般情形按纵向分段：各条从自己的开头词所在行起，到下一条开头为止（第一条从框顶起）；
    两条开头在同一行时，按开头的横坐标左右分开。LINES 中列出的节点改为"从开头词起、向右、取若干行"。"""
    x, y, w, h = box
    ws = [t for t in words if x - 1 <= t[0] and t[2] <= x + w + 1 and y - 1 <= t[1] and t[3] <= y + h + 1]
    pos = []
    for word, nth, sub in anchors:
        ax, ay = locate(words, box, word, nth, sub, node)
        pos.append((ax, ay))
        if sub:                                       # 把含两条开头的词从中间切开
            for t in list(ws):
                if matcher(word)(t[4]) and t[0] < ax < t[2]:
                    ws.remove(t)
                    ws += [(t[0], t[1], ax - 0.3, t[3], t[4]), (ax, t[1], t[2], t[3], t[4])]
    cy = lambda t: (t[1] + t[3]) / 2
    same = lambda a, b: abs(a[1] - b[1]) < 2
    rects = []
    for i, (ax, ay) in enumerate(pos):
        right = min([bx for bx, by in pos if same((ax, ay), (bx, by)) and bx > ax + 1], default=x + w + 1)
        left = max([bx for bx, by in pos if same((ax, ay), (bx, by)) and bx < ax - 1], default=None)
        if node in LINES:
            n = LINES[node][i]
            mem = [t for t in ws if ax - 1 <= t[0] < right and ay - 1 <= t[1] < ay + 7.5 * n - 0.5]
        else:
            first = min(by for _, by in pos)
            top = y - 1 if same((ax, ay), (ax, first)) else ay - 0.5
            nxt = [by for _, by in pos if by > ay + 2]
            bot = min(nxt) - 0.5 if nxt else y + h + 1
            mem = [t for t in ws if top <= cy(t) < bot and t[0] < right - 0.1
                   and (left is None or t[0] >= ax - 0.1)]
        if not mem:
            sys.exit(f'节点 {node}：第 {i + 1} 条找不到文字，请核对 ANCHORS')
        rects.append(((min(t[0] for t in mem) - pad, min(t[1] for t in mem) - pad,
                       max(t[2] for t in mem) + pad, max(t[3] for t in mem) + pad), mem))
    return rects


def main():
    data = read_generated()
    svg, (boxes, lboxes) = read_layout()
    status = read_status()
    nitems = read_nodes()
    if sorted(nitems) != sorted(data['nodes']):
        sys.exit(f'节点框不一一对应：图中 {sorted(data["nodes"])}，Status.md 中 {sorted(nitems)}')
    labels = data['labels']
    ids = [l['id'] for l in labels]
    if len(labels) != 34 or sorted(ids) != sorted(status):
        sys.exit(f'标注不一一对应：图中 {len(labels)} 个，Status.md 中 {len(status)} 个')

    m = re.search(r'<svg[^>]*viewBox="0 0 ([\d.]+) ([\d.]+)"[^>]*>', svg)
    W, H = float(m.group(1)), float(m.group(2))
    head = m.group(0)
    new_head = (head.replace(f'viewBox="0 0 {m.group(1)} {m.group(2)}"', f'viewBox="0 0 {W} {H + LEGEND_H}"')
                    .replace(f'height="{m.group(2)}pt"', f'height="{H + LEGEND_H:.2f}pt"'))
    body = svg[m.end():svg.rindex('</svg>')]

    counts = {k: sum(1 for r in status.values() if r['st'] == k) for k in COLORS}

    # 统一标记：用彩色细线框标出每条公式或命题，颜色表示状态。
    # 连线上的公式标注：沿标注本身加框；节点框内的各条：在节点框内为每条再加一个小框（框内加框）。
    words = read_words()
    nhot, hot, frames = [], [], []

    PAD = 1.0                                          # 线框与墨迹之间留 1 pt
    ink = Ink(BASE_PDF)

    def tight(box):
        """标注框内文字的外接矩形，四周留 PAD。"""
        x, y, w, h = box
        ins = [t for t in words if x - 1 <= t[0] and t[2] <= x + w + 1 and y - 1 <= t[1] and t[3] <= y + h + 1]
        if not ins:
            return (x, y, x + w, y + h)
        return ink.fit((min(t[0] for t in ins), min(t[1] for t in ins),
                        max(t[2] for t in ins), max(t[3] for t in ins)), pad=PAD)

    def frame(cls, attr, r, col, title, sw=0.75):
        x0, y0, x1, y1 = r
        return (f'<rect class="{cls}" {attr} x="{x0:.2f}" y="{y0:.2f}" width="{x1 - x0:.2f}" '
                f'height="{y1 - y0:.2f}" rx="2" fill="transparent" stroke="{col}" stroke-width="{sw}">'
                f'<title>{title}</title></rect>')

    def tag(attr, r, col, pid, title):
        """程序号：线框左上角、紧贴上边线外侧的小标签（白底、同色字），不压框内文字。"""
        wt, ht = 3.1 * len(pid) + 2.2, 6.2
        tx, ty = r[0] + 1.2, r[1] - ht + 0.3
        hit = lambda a, b: a[0] < b[2] and b[0] < a[2] and a[1] < b[3] and b[1] < a[3]
        if any(hit((tx, ty, tx + wt, ty + ht), t) for t in words) or \
                any(hit((tx, ty, tx + wt, ty + ht), q) for q in placed if q != tuple(r)):
            tx, ty = r[0] - wt - 0.5, r[1]               # 上方有字或别的线框：改放在线框左侧
        return (f'<g class="mark" {attr}><title>{title}</title>'
                f'<rect x="{tx:.2f}" y="{ty:.2f}" width="{wt:.2f}" height="{ht}" rx="1" '
                f'fill="#ffffff" stroke="{col}" stroke-width="0.4"/>'
                f'<text x="{tx + wt / 2:.2f}" y="{ty + 4.75:.2f}" font-size="5.2" text-anchor="middle" '
                f'font-family="Helvetica, Arial, sans-serif" font-weight="600" fill="{col}">{pid}</text></g>')

    pend = []                                          # 程序号：所有线框定下后再放
    fspecs = []                                        # 线框：程序号放好后（线框可能要加宽）再画
    for l in labels:                                   # 34 个公式标注
        x, y, w, h = lboxes[l['id']]
        st = status[l['id']]['st']
        pid = 'L%02d' % int(l['id'][1:])
        title = html.escape(pid + '　' + plain(l['title']) + '：' + st)
        r = tight((x, y, w, h))
        fspecs.append(['mark', f'data-id="{l["id"]}"', list(r), COLORS[st], title, 0.75])
        pend.append((f'data-id="{l["id"]}"', tuple(r), COLORS[st], pid, title))
    nstate = {k: node_state(v) for k, v in nitems.items()}
    for k, (x, y, w, h) in boxes.items():              # 节点框内的各条
        anchors = ANCHORS[k]
        if len(anchors) != len(nitems[k]):
            sys.exit(f'节点 {k}：Status.md 有 {len(nitems[k])} 条，锚点 {len(anchors)} 个，请同步 ANCHORS')
        ntitle = html.escape(plain(data['nodes'][k]['title']) + '：框内 %d 条' % len(nitems[k]))
        nhot.append(f'<rect class="nhot" data-node="{k}" x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" '
                    f'height="{h:.2f}" rx="3" fill="transparent"><title>{ntitle}</title></rect>')
        inset = 0.8                                    # 框内小框不碰节点框的边线
        rs = []
        got = item_rects(words, (x, y, w, h), k, anchors, pad=0)
        for i, (r, _) in enumerate(got):
            others = [t[:4] for j, (_, mem) in enumerate(got) if j != i for t in mem]
            r = ink.fit(r, pad=PAD, exclude=others)
            rs.append([max(r[0], x + inset), max(r[1], y + inset), min(r[2], x + w - inset),
                       min(r[3], y + h - inset)])
        for a_ in rs:                                  # 上下相邻的小框若相交，以中线为界分开
            for b_ in rs:
                if a_ is not b_ and a_[1] < b_[1] and a_[3] > b_[1] and a_[0] < b_[2] and b_[0] < a_[2]:
                    mid = (a_[3] + b_[1]) / 2
                    a_[3], b_[1] = mid - 0.4, mid + 0.4
        for it, r in zip(nitems[k], rs):
            ist = it['st']
            title = html.escape(it['pid'] + '　' + plain(data['nodes'][k]['title']) + '｜' + plain(it['item'])
                                + '：' + ist)
            fspecs.append(['mark', f'data-node="{k}"', list(r), ITEM_COLORS[ist], title, 0.6])
            pend.append((f'data-node="{k}"', tuple(r), ITEM_COLORS[ist], it['pid'], title))
    # 程序号写在原出处节号（\secp）处：按位置把每处 \secp 归到所在的那一条，每条取第一处
    def owner(pt):
        x_, y_ = pt[0] + 1.0, pt[1] - 1.0
        inside = [p for p in pend if p[1][0] - 0.5 <= x_ <= p[1][2] + 0.5 and p[1][1] - 0.5 <= y_ <= p[1][3] + 0.5]
        if not inside:                                 # 节号紧跟在线框外（如行末）：取 6 pt 内最近的一条
            dist = lambda q: max(q[0] - x_, 0, x_ - q[2]) + max(q[1] - y_, 0, y_ - q[3])
            near = min(pend, key=lambda p: dist(p[1]))
            return near if dist(near[1]) <= 6 else None
        return min(inside, key=lambda p: (p[1][2] - p[1][0]) * (p[1][3] - p[1][1]))
    stname = {('L%02d' % int(i[1:])): status[i]['st'] for i in status}
    for v in nitems.values():
        for it in v:
            stname[it['pid']] = it['st']
    first, stray = {}, []
    for n, pt in sorted(MARKS.items()):
        o = owner(pt)
        if o is None:
            stray.append(n)
        elif o[3] not in first or o[3] in LAST_SECP:
            first[o[3]] = n
    table = ''.join(f'\\secpdef{{{n}}}{{{pid}}}{{{TEX_COLOR[stname[pid]]}}}\n'
                    for pid, n in sorted(first.items(), key=lambda t: t[1]))
    table = '% 由 工具/生成形式化谱系图.py 写出，请勿手改：第几处 \\secp → 程序号与状态色\n' + table
    if MARKS:                                          # 底图带定位记号：写出程序号表
        TABLE.write_text(table, encoding='utf-8')
        print(f'已写出 {TABLE.name}：请在 工具/ 下用 XeLaTeX 再编译 {BASE_TEX.name} 两遍，然后重新运行本脚本')
        if stray:
            print(f'有 {len(stray)} 处出处节号不在任何一条的线框内，未写程序号：第 {stray} 处')
    elif TABLE.exists():                               # 底图已带程序号：从程序号表读回哪些条有
        old = TABLE.read_text(encoding='utf-8')
        first = {m.group(2): int(m.group(1)) for m in re.finditer(r'\\secpdef\{(\d+)\}\{(\w+)\}', old)}
        new = re.sub(r'\\secpdef\{(\d+)\}\{(\w+)\}\{[\w-]+\}',               # 状态有变时更新程序号的颜色
                     lambda m: f'\\secpdef{{{m.group(1)}}}{{{m.group(2)}}}{{{TEX_COLOR[stname[m.group(2)]]}}}', old)
        if new != old:
            TABLE.write_text(new, encoding='utf-8')
            print(f'已更新 {TABLE.name} 中程序号的颜色：请在 工具/ 下用 XeLaTeX 再编译 {BASE_TEX.name} 两遍，然后重新运行本脚本')
    else:
        sys.exit(f'找不到 {TABLE.name}，底图中也没有定位记号：请重新编译 {BASE_TEX.name}')
    nosecp = [p[3] for p in pend if p[3] not in first]
    print(f'程序号写在原节号处 {len(first)} 条；无节号、由脚本补写 {len(nosecp)} 条：{" ".join(sorted(nosecp))}')
    # 原图没有节号的几条：程序号由本脚本补写，字号、字体、颜色与 TeX 排出的程序号相同。
    # 连线标注（L01）写在标注上方；节点框内的各条接在文字之后，线框随之加宽。
    INLINE_ABOVE = {'L01'}
    tags = []
    for p, f in zip(pend, fspecs):
        attr, r, col, pid, title = p
        if pid in first:
            continue
        ins = [t for t in words if r[0] - 0.5 <= t[0] and t[2] <= r[2] + 0.5 and r[1] - 0.5 <= t[1] and t[3] <= r[3] + 0.5
               and t[4].strip()]
        if not ins:
            sys.exit(f'{pid}：线框内找不到文字，无法放程序号')
        last = max(t[3] for t in ins)
        line = [t for t in ins if abs(t[3] - last) < 1.5]
        head = min(line, key=lambda t: t[0])             # 取该行第一个词（正文文字，不是公式）
        fs = head[3] - head[1]                           # pdftotext 的词高约等于字号
        wnum = 0.62 * fs * len(pid)                      # 无衬线粗体数字与大写字母的平均宽度
        if pid in INLINE_ABOVE:
            x, y, anchor = (r[0] + r[2]) / 2, r[1] - 0.9, 'middle'
        else:
            x, y, anchor = max(t[2] for t in line) + 0.17 * fs, last - 0.21 * fs, 'start'
            m = re.search(r'data-node="(\w+)"', attr)
            bx = boxes[m.group(1)] if m else None
            if bx and x + wnum + 1.0 > bx[0] + bx[2] - 0.8:  # 行末放不下：写在行末正下方，右端对齐
                x, y, anchor = max(t[2] for t in line), last + 0.95 * fs, 'end'
                f[2][3] = max(f[2][3], y + 0.21 * fs + 1.0)
            else:
                f[2][2] = max(f[2][2], x + wnum + 1.0)
        tags.append(f'<g class="mark" {attr}><title>{title}</title><text x="{x:.2f}" y="{y:.2f}" '
                    f'font-size="{fs:.2f}" text-anchor="{anchor}" font-family="Latin Modern Sans, Helvetica, Arial, sans-serif" '
                    f'font-weight="700" fill="{col}">{pid}</text></g>')
    for p, f in zip(pend, fspecs):                     # 手工微调
        if p[3] in NUDGE:
            dy, glyphs = NUDGE[p[3]]
            if glyphs:
                body = shift_glyphs(body, f[2], dy)
            f[2][1] += dy
            f[2][3] += dy
    frames = [frame(*f) for f in fspecs]
    icounts = {}
    for v in nitems.values():
        for it in v:
            icounts[it['st']] = icounts.get(it['st'], 0) + 1
    # 图例：在底图下方新增的一条区域，两行分别统计标注与节点框内的条目
    ly = H + 14
    T = 'font-size="11" font-family="Songti SC, serif" fill="#152f42"'
    legend = [f'<rect x="0" y="{H}" width="{W}" height="{LEGEND_H}" fill="#ffffff"/>',
              f'<text x="16" y="{ly + 12}" {T}>Lean 4 形式化状态：线框颜色表示状态，定义另记已定义、未定义；程序号与 Lean 定理名的前缀一致</text>']
    row1 = [('已验证', counts['已验证']), ('部分', counts['部分']), ('未验证', counts['未验证'])]
    row1 = [(k, n, COLORS[k]) for k, n in row1]
    row2 = [(k, icounts.get(k, 0), ITEM_COLORS[k]) for k in ('已验证', '已定义', '部分', '未验证', '未定义')]
    for j, (name, row) in enumerate([('34 个公式标注', row1), ('节点框内 %d 条' % sum(icounts.values()), row2)]):
        yy = ly + 22 * (j + 1)
        legend.append(f'<text x="16" y="{yy + 12}" {T}>{name}</text>')
        cols = ('已验证', '已定义', '部分', '未验证', '未定义')   # 两行按状态对齐到同一列
        for kk, n, c in row:
            x0 = 150 + 100 * cols.index(kk)
            legend.append(f'<rect x="{x0}" y="{yy + 2}" width="16" height="12" rx="2" fill="none" '
                          f'stroke="{c}" stroke-width="1.6"/>')
            legend.append(f'<text x="{x0 + 22}" y="{yy + 12}" {T}>{kk} {n}</text>')
    overlay = ('<g id="lean-status">' + ''.join(nhot) + ''.join(frames) + ''.join(tags) + ''.join(legend)
               + '</g>')

    bg = f'<rect width="{W}" height="{H + LEGEND_H}" fill="#ffffff"/>'   # 底图本身无背景
    full_svg = svg[:m.start()] + new_head + bg + body + overlay + '</svg>\n'
    OUT_SVG.write_text(full_svg, encoding='utf-8')

    full, short = lean_index()
    ok = passed()
    tc = tauceti_refs()
    info = {}
    for l in labels:
        r = status[l['id']]
        e = data['edges'][l['e']]
        info[l['id']] = {
            'title': plain(l['title']), 'rel': plain(r['rel']), 'st': r['st'], 'lean': r['lean'],
            'code': code_of(r['lean'], full, short, ok),
            'ext': ext_of(r['note'], tc),
            'note': md_inline(r['note']),
            'tag': (re.search(r'【(.+?)】', r['note']) or [None, ''])[1],
            'ends': [plain(data['nodes'][e['a']]['title']), plain(data['nodes'][e['b']]['title'])],
        }
    order = sorted(ids, key=lambda s: int(s[1:]))
    ninfo = {k: {'title': plain(data['nodes'][k]['title']), 'st': nstate[k],
                 'items': [{'pid': x['pid'], 'item': plain(x['item']), 'st': x['st'], 'lean': x['lean'],
                            'code': code_of(x['lean'], full, short, ok),
                            'ext': ext_of(x['note'], tc),
                            'note': md_inline(x['note'])} for x in v]}
             for k, v in nitems.items()}
    rec = [(k, md_inline(v)) for k, v in read_recommended()]
    if any(k not in info for k, _ in rec):
        sys.exit('推荐阅读中有不存在的标注号')

    page = TEMPLATE.replace('%%SVG%%', new_head + body + overlay + '</svg>') \
                   .replace('%%INFO%%', json.dumps(info, ensure_ascii=False)) \
                   .replace('%%ORDER%%', json.dumps(order)) \
                   .replace('%%REC%%', json.dumps(rec, ensure_ascii=False)) \
                   .replace('%%NINFO%%', json.dumps(ninfo, ensure_ascii=False)) \
                   .replace('%%NCOUNTS%%', json.dumps(icounts, ensure_ascii=False)) \
                   .replace('%%ICOLORS%%', json.dumps(ITEM_COLORS, ensure_ascii=False)) \
                   .replace('%%COLORS%%', json.dumps(COLORS, ensure_ascii=False)) \
                   .replace('%%COUNTS%%', json.dumps(counts, ensure_ascii=False)) \
                   .replace('%%LEAN%%', LABELS_LEAN)
    OUT_HTML.write_text(page, encoding='utf-8')
    print(f'已生成 {OUT_HTML.name} 与 {OUT_SVG.name}：标注 '
          + '，'.join(f'{k} {v}' for k, v in counts.items()) + '；'
          + '，'.join(f'{k} {v}' for k, v in icounts.items()) + '（节点框内条目）')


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
.nhot{cursor:pointer}.nhot:hover,.nhot.sel{fill:#00000008;stroke:#152f42;stroke-dasharray:4 2;stroke-width:1.2}
.mark:hover,.mark.sel{fill:#ffc42833;stroke-width:2.4}
aside{overflow:auto;border-left:1px solid var(--line);padding:18px clamp(16px,2vw,32px) 48px}
h2{font-family:"Songti SC",serif;font-size:21px;line-height:1.5;margin:4px 0 8px}
h3{color:var(--sea);font-size:15px;margin:18px 0 6px}
small,.meta{font-size:13px;color:#536a76}
.badge{display:inline-block;border-radius:5px;padding:1px 8px;color:white;font-size:13px}
pre.lean{font:12px/1.5 ui-monospace,monospace;background:#f6f8f8;border:1px solid var(--line);border-radius:6px;padding:8px 10px;overflow:auto;max-height:60vh;white-space:pre;margin:6px 0}
details.lean{margin:6px 0}.leanact{margin:2px 0 12px}details.lean summary{cursor:pointer}details.lean summary small{color:#6a7a82}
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
const INFO=%%INFO%%, ORDER=%%ORDER%%, REC=%%REC%%, NINFO=%%NINFO%%, NCOUNTS=%%NCOUNTS%%, ICOLORS=%%ICOLORS%%, COLORS=%%COLORS%%, COUNTS=%%COUNTS%%, LEAN='%%LEAN%%';
const panel=document.getElementById('panel');
const pidOf=id=>'L'+id.slice(1).padStart(2,'0');
const esc=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
const badge=st=>`<span class="badge" style="background:${COLORS[st]}">${st}</span>`;
function home(){
  const groups=Object.keys(COLORS).map(st=>{
    const ids=ORDER.filter(id=>INFO[id].st===st);
    return `<h3>${st} · ${ids.length}</h3>`+ids.map(id=>`<a class="row" href="#${id}"><span class="dot" style="background:${COLORS[st]}"></span><i>${pidOf(id)}</i>${esc(INFO[id].title)}${INFO[id].tag&&st==='未验证'?' <small>'+esc(INFO[id].tag)+'</small>':''}</a>`).join('');
  }).join('');
  return `<h2>34 个公式标注的形式化状态</h2>
  <p class="meta">34 个公式标注：${Object.keys(COLORS).map(st=>badge(st)+' '+COUNTS[st]).join('　')}</p>
  <p class="meta">节点框内的公式与命题：${Object.entries(NCOUNTS).map(([st,n])=>`<span class="badge" style="background:${ICOLORS[st]}">${st}</span> ${n}`).join('　')}</p>
  <p>图上每条公式或命题（连线上的公式标注，以及节点框内的各条）外加一个彩色线框，颜色表示 Lean 4 形式化状态。<b>已验证</b>：标注的公式已写成 Lean 定理并证明，无 <code>sorry</code>、仅依赖标准公理；<b>部分</b>：只证明了其中一部分；<b>未验证</b>：尚未形式化；节点框内的定义另记"已定义"或"未定义"。未验证的标注按外部形式化库 Tau Ceti 的现状注明三类：Tau Ceti 已有、有部件需补证、无现成形式化。注明"试验分支"的几条，已在仓库的 <a href="https://github.com/lichengtong123/lichengtong-RH/tree/lean-438-trial" target="_blank" rel="noopener">试验分支</a>上引用 Tau Ceti（或新版 Mathlib）按书中写法证明并编译通过，因不能在线运行而暂不计入已验证。这些命题在数学上都已证明，状态只说明 Lean 核验的进度。</p>
  <p class="note"><small>这里的状态只说明 Lean 核验进度。书中各关系的证明状态（书内证明、引用文献等）与数学内容见<a href="../知识谱系图/index.html">交互推导版</a>。</small></p>
  ${REC.length?'<h3>推荐阅读的形式化证明</h3><p><small>证明较短、步骤与书中推导一一对应，代码中有中文【导读】注释。</small></p>'+REC.map(([id,t])=>`<a class="row" href="#${id}"><i>${pidOf(id)}</i><span>${t}</span></a>`).join(''):''}
  ${groups}
  <h3>节点框内容</h3><p><small>点击节点框或框内的小框，查看框内各条的情况。</small></p>
  ${Object.keys(NINFO).map(k=>`<a class="row" href="#n-${k}"><span class="dot" style="background:${COLORS[NINFO[k].st]};border-radius:50%"></span>${esc(NINFO[k].title)}<small>${NINFO[k].items.length} 条</small></a>`).join('')}
  <p><small>数据来源：<code>BookTheorems/Genealogy/Status.md</code>；Lean 定理见 <a href="${LEAN}">${LEAN}</a>。</small></p>`;
}
function codeBlocks(cs){
  return cs.map(c=>c.text?`<details class="lean"${c.b-c.a<14?' open':''}><summary><code>${esc(c.name)}</code> <small>${esc(c.file.replace('BookTheorems/Genealogy/',''))} 第 ${c.a}–${c.b} 行 · ${c.b-c.a+1} 行</small></summary>
    <pre class="lean">${esc(c.text)}</pre>
    ${(c.refs||[]).length?'<div style="margin-left:1em"><small>所引用的本仓库定理：</small>'+codeBlocks(c.refs.map(r=>({...r,refs:[]})))+'</div>':''}</details>
    <div class="leanact"><small><a href="${c.url}" target="_blank" rel="noopener">在 GitHub 上查看 ↗</a></small>
    ${c.run?`　<button class="run" data-code="${encodeURIComponent(c.run)}">▶ 在线运行</button> <small>在 Lean 官方在线编辑器中打开（连同所依赖的本仓库声明，共 ${c.runLines} 行，只需 Mathlib；在线版的 Mathlib 较新，以本机构建为准）${c.runLines>300?'<b>　代码较长，打开后编译需要几分钟，请耐心等待右侧 Messages 出现结果。</b>':''}</small>`:''}</div>`
   :`<div><a href="${c.url}" target="_blank" rel="noopener"><code>${esc(c.name)}</code></a> <small>Mathlib 中的定义或定理，点击查文档</small></div>`).join('');
}
function extBlocks(es){
  if(!es||!es.length)return '';
  return `<p class="meta" style="margin-top:10px"><b>Tau Ceti 中的对应定理</b>　<small>已在外部形式化库 Tau Ceti 中证明（提交 ${es[0].commit}）。它依赖较新的 Lean 与 Mathlib，且证明连同依赖篇幅很大，不能在本页在线运行；陈述与证明可在下面阅读，或在 GitHub 上查看全文。</small></p>`+
   es.map(c=>`<details class="lean"${c.b-c.a<14?' open':''}><summary><code>${esc(c.name)}</code> <small>${esc(c.file.replace('TauCeti/',''))} 第 ${c.a}–${c.b} 行 · ${c.b-c.a+1} 行</small></summary>
    <pre class="lean">${esc(c.text)}</pre><small><a href="${c.url}" target="_blank" rel="noopener">在 GitHub 上查看（Tau Ceti）↗</a></small></details>`).join('');
}
function label(id){
  const d=INFO[id];
  const lean=d.code.length?'<h3>Lean 定理</h3>'+codeBlocks(d.code):'';
  return `<p class="meta"><button onclick="location.hash=''">← 全部标注</button></p>
  <p class="meta">程序号 ${pidOf(id)}　${badge(d.st)}${REC.some(([k])=>k===id)?'　<span class="badge" style="background:#006f69">推荐阅读 · 代码含导读注释</span>':''}</p>
  <h2>${esc(d.title)}</h2>
  <p class="meta">关系：${esc(d.rel)}　·　两端：${esc(d.ends[0])} — ${esc(d.ends[1])}</p>
  ${lean}${extBlocks(d.ext)}
  <h3>${d.st==='已验证'?'依赖与说明':d.st==='部分'?'已证部分与未证部分':'未验证的原因'}</h3>
  <p class="note">${d.note}</p>
  <p><a href="../知识谱系图/index.html#${id}">这一标注的数学内容（交互推导版）↗</a></p>`;
}
function node(k){
  const d=NINFO[k];
  const rows=d.items.map(x=>`<div class="note" style="margin:10px 0"><p class="meta"><span class="badge" style="background:${ICOLORS[x.st]}">${x.st}</span></p>
    <b>${x.pid}　${esc(x.item)}</b>
    ${codeBlocks(x.code)}${extBlocks(x.ext)}
    <p><small>${x.note}</small></p></div>`).join('');
  return `<p class="meta"><button onclick="location.hash=''">← 全部</button></p>
  <p class="meta">节点框　<span class="badge" style="background:${COLORS[d.st]}">${d.st==='已验证'?'全部已证':d.st}</span></p>
  <h2>${esc(d.title)}</h2>
  <p class="meta">框内 ${d.items.length} 条公式或命题（定义列在 Objects.lean 或 Labels.lean，定理列在 Nodes.lean）</p>
  ${rows}
  <p><a href="../知识谱系图/index.html#n-${k}">这一对象的数学内容（交互推导版）↗</a></p>`;
}
document.addEventListener('click',ev=>{const b=ev.target.closest('button.run');if(b)window.open('https://live.lean-lang.org/#code='+b.dataset.code,'_blank','noopener')});
function render(){
  const id=location.hash.slice(1);
  document.querySelectorAll('.mark').forEach(r=>r.classList.toggle('sel',r.dataset.id===id||'n-'+r.dataset.node===id));
  document.querySelectorAll('.nhot').forEach(r=>r.classList.toggle('sel','n-'+r.dataset.node===id));
  const nk=id.startsWith('n-')?id.slice(2):'';
  panel.innerHTML=INFO[id]?label(id):NINFO[nk]?node(nk):home();
  panel.scrollTop=0;
}
document.querySelectorAll('.mark').forEach(r=>r.addEventListener('click',()=>location.hash=r.dataset.id||'n-'+r.dataset.node));
document.querySelectorAll('.nhot').forEach(r=>r.addEventListener('click',()=>location.hash='n-'+r.dataset.node));
window.addEventListener('hashchange',render);
render();
</script>
'''

if __name__ == '__main__':
    main()
