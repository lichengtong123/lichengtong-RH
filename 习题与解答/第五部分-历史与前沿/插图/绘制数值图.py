"""用 Python 3、mpmath、NumPy 和 Matplotlib 生成第五部分的习题图（矢量 PDF）。

运行：python3 绘制数值图.py
习题图 22.5 需要前 1000 个零点（mpmath.zetazero，约需数分钟）；若环境变量
ZEROS_CACHE 指向一个每行一个零点虚部的文本文件，则直接读取。
习题图 22.9、22.13 用筛法计算到 1.005e7，需要约 200 MB 内存。浮点复算，非区间认证。
"""
from pathlib import Path
import math
import os
import numpy as np
import mpmath as mp
import matplotlib.pyplot as plt

out = Path(__file__).resolve().parent
blue, red, ink, grey, green = '#165f98', '#bf481e', '#233541', '#8a969e', '#2f7d4a'
plt.rcParams.update({'font.size': 10, 'mathtext.fontset': 'cm', 'font.family': 'serif',
    'font.serif': ['cmr10', 'DejaVu Serif'],
    'axes.formatter.use_mathtext': True,
    'pdf.fonttype': 42, 'axes.spines.top': False, 'axes.spines.right': False,
    'axes.edgecolor': ink, 'axes.linewidth': .7, 'axes.axisbelow': True,
    'axes.grid': True, 'grid.color': '#dee4e8', 'grid.linewidth': .5,
    'figure.dpi': 600, 'legend.frameon': False, 'lines.linewidth': 1.45, 'xtick.labelsize': 9, 'ytick.labelsize': 9})
# figure.dpi 取 600：测量标注坐标时减小像素取整，不影响矢量输出。
mp.mp.dps = 15


def save(fig, num):
    fig.savefig(out / f'fig-{num}.pdf', bbox_inches='tight', pad_inches=.045,
                metadata={'CreationDate': None, 'ModDate': None})
    plt.close(fig)


def save_zh(fig, num, marks):
    """保存图形，并把中文标注写入 fig-编号-zh.tex，由习题文件用正文宋体排印。

    marks 的每项为 (x, y, LaTeX 文字)，x、y 是画布像素坐标，指文字左端的中线。
    写出的坐标以图宽为单位，重画后随图更新。
    """
    fig.canvas.draw()
    box = fig.get_tightbbox(fig.canvas.get_renderer()).padded(.045)
    lines = []
    for x, y, text in marks:
        u = (x / fig.dpi - box.x0) / box.width
        v = (y / fig.dpi - box.y0) / box.width
        lines.append(rf'\put({u:.4f},{v:.4f}){{\makebox(0,0)[l]{{{text}}}}}%' + '\n')
    (out / f'fig-{num}-zh.tex').write_text(''.join(lines), encoding='utf8')
    save(fig, num)


def legend_mark(leg, i):
    """第 i 项图例线段右侧的文字起点，高度取线段的中线。"""
    leg.get_texts()[i].set_visible(False)  # 只占位置，文字由 LaTeX 排印
    fig = leg.figure
    fig.canvas.draw()
    r = fig.canvas.get_renderer()
    handle = leg.legend_handles[i].get_window_extent(r)
    gap = leg.handletextpad * leg.get_texts()[i].get_fontsize() * fig.dpi / 72
    return handle.x1 + gap, (handle.y0 + handle.y1) / 2


_SIEVE = {}


def sieve(n):
    if n not in _SIEVE:
        s = np.ones(n + 1, bool)
        s[:2] = False
        for i in range(2, int(n ** .5) + 1):
            if s[i]:
                s[i * i::i] = False
        _SIEVE[n] = s
    return _SIEVE[n]


# ---------- 习题图 21.5：Li 与 Riemann R 的误差 ----------
def fig21_5():
    X = 10 ** 6
    pi = np.cumsum(sieve(X))
    x = np.unique(np.geomspace(100, X, 1500).astype(int))
    li2 = float(mp.li(2))
    eLi = np.array([float(mp.li(int(u))) - li2 for u in x]) - pi[x]
    eR = np.array([float(mp.riemannr(int(u))) for u in x]) - pi[x]
    fig, ax = plt.subplots(figsize=(6.4, 3.0))
    ax.axhline(0, color=ink, lw=.7)
    ax.plot(x, eLi, color=blue, lw=1, label=r'$\mathrm{Li}(x)-\pi(x)$')
    ax.plot(x, eR, color=red, lw=1, label=r'$\mathcal{R}(x)-\pi(x)$')
    ax.plot(x, [float(mp.li(math.sqrt(u))) / 2 for u in x], color=ink, lw=1.3, ls='--', zorder=5,
            label=r'$\frac{1}{2}\mathrm{li}(\sqrt{x})$')
    ax.set(xscale='log', xlabel=r'$x$', xlim=(100, X))
    ax.legend(loc='upper left', fontsize=8.5)
    save(fig, '21-5')


# ---------- 习题图 22.5：对关联的累计计数 ----------
def zeros1000():
    path = os.environ.get('ZEROS_CACHE')
    if path and Path(path).exists():
        return np.array([float(v) for v in Path(path).read_text().split()][:1000])
    return np.array([float(mp.zetazero(k).imag) for k in range(1, 1001)])


def fig22_5():
    g = zeros1000()
    d = np.log(g / (2 * np.pi)) / (2 * np.pi)
    D = d[:, None] * (g[None, :] - g[:, None])
    D = D[np.triu_indices(len(g), 1)]
    a = np.linspace(0, 2, 401)
    cnt = np.array([(D < t).sum() for t in a]) / len(g)
    integ = np.array([float(mp.quad(lambda u: 1 - (mp.sin(mp.pi * u) / (mp.pi * u)) ** 2, [0, t]))
                      if t > 0 else 0.0 for t in a])
    fig, ax = plt.subplots(figsize=(6.4, 3.0))
    ax.plot(a, a, color=grey, lw=1, ls='--', label=r'$a$')
    ax.plot(a, integ, color=red, lw=1.3, label=r'$\int_0^a g(u)\,\mathrm{d}u$')
    ax.step(a, cnt, where='post', color=blue, lw=1.1, label=r'$N=1000$')
    for t in (.25, .5, 1):
        ax.axvline(t, color=grey, lw=.5, ls=':')
    ax.set(xlabel=r'$a$', xlim=(0, 2), ylim=(0, 2))
    ax.legend(loc='upper left', bbox_to_anchor=(.0, 1.16), ncol=3, fontsize=8.5, columnspacing=1.6)
    save(fig, '22-5')


# ---------- 习题图 22.9 与 22.13 共用的筛法数据 ----------
def prime_data(N):
    s = sieve(N)
    P = np.nonzero(s)[0]
    lam = np.zeros(N + 1)
    for p in P:
        pk = int(p)
        while pk <= N:
            lam[pk] = math.log(p)
            pk *= int(p)
    return np.cumsum(lam), np.cumsum(s)


def fig22_9():
    X = 10 ** 7
    psi, _ = prime_data(X)
    x = np.arange(2, X + 1)
    right = (psi[2:] - x) / np.sqrt(x)
    left = (psi[1:-1] - x) / np.sqrt(x)
    edges = np.unique(np.geomspace(10, X, 500).astype(int))
    lo, hi, mid = [], [], []
    edges[-1] = X+1
    for a, b in zip(edges[:-1], edges[1:]):
        lo.append(min(right[a - 2:b - 2].min(), left[a - 2:b - 2].min()))
        hi.append(max(right[a - 2:b - 2].max(), left[a - 2:b - 2].max()))
        mid.append(math.sqrt(a * b))
    mid = np.array(mid)
    lo, hi = np.array(lo), np.array(hi)
    env = np.log(mid) ** 2 / (8 * np.pi)
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(6.7, 2.9))
    ax.fill_between(mid, lo, hi, color=blue, alpha=.6, lw=0, label=r'$(\psi(x)-x)/\sqrt{x}$ mmmmmmmm')
    ax.plot(mid, env, color=red, lw=1.2, label=r'$\pm\log^2 x/(8\pi)$')
    ax.plot(mid, -env, color=red, lw=1.2)
    ax.axhline(0, color=ink, lw=.6)
    ax.set(xscale='log', xlabel=r'$x$', xlim=(10, X), ylim=(-2, 2))
    leg = ax.legend(loc='lower center', bbox_to_anchor=(.5, 1.0), ncol=2, fontsize=8,
                    columnspacing=1.2, handlelength=1.6)
    # 每个采样点先归一化，再在各段内取最大值。
    edges2 = np.unique(np.r_[74, edges[edges>74], X+1])
    ratios = []
    for a,b in zip(edges2[:-1],edges2[1:]):
        sl = slice(a-2,b-2)
        ratios.append((8*np.pi*np.maximum(abs(left[sl]),abs(right[sl]))/np.log(x[sl])**2).max())
    centers = np.sqrt(edges2[:-1]*(edges2[1:]-1))
    bx.plot(centers, ratios, color=blue, lw=1)
    bx.axhline(1, color=red, lw=1.2)
    bx.set(xscale='log', xlabel=r'$x$', xlim=(74, X), ylim=(0, 1.1),
           ylabel=r'$8\pi\,|\psi(x)-x|/(\sqrt{x}\log^2x)$')
    fig.tight_layout()
    save_zh(fig, '22-9', [(*legend_mark(leg, 0), r'$(\psi(x)-x)/\sqrt x$ 的取值范围')])


def fig22_13():
    N = 10 ** 7 + 50000
    _, pi = prime_data(N)
    x = np.unique(np.geomspace(1e4, 1e7, 300).astype(int))
    fig, ax = plt.subplots(figsize=(6.4, 3.0))
    ax.axhline(1, color=ink, lw=.7)
    for e, c, lab in [(2 / 3, blue, r'$h=x^{2/3}$'), (1 / 2, red, r'$h=\sqrt{x}$')]:
        h = np.floor(x ** e).astype(int)
        # 整数比较防止完全立方数出现浮点下取整误差。
        power, target = (3, x*x) if e > .6 else (2,x)
        h += ((h+1)**power <= target)
        h -= (h**power > target)
        r = [(pi[u + k] - pi[u]) / float(mp.li(u + k) - mp.li(u)) for u, k in zip(x, h)]
        ax.plot(x, r, color=c, lw=1, label=lab)
    ax.set(xscale='log', xlabel=r'$x$', ylabel=r'$\frac{\pi(x+h)-\pi(x)}{\mathrm{li}(x+h)-\mathrm{li}(x)}$',
           xlim=(1e4, 1e7))
    ax.legend(loc='upper right', fontsize=8.5)
    save(fig, '22-13')


if __name__ == '__main__':
    fig21_5(); fig22_5(); fig22_9(); fig22_13()
