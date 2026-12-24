"""用 Python 3、mpmath、NumPy 和 Matplotlib 生成第四部分的习题图（矢量 PDF）。

运行：python3 绘制数值图.py
优先使用仓库第 19 章的区间中点，独立运行时零点虚部由 mpmath.zetazero 计算（前 500 个，约一分钟），浮点复算，非区间认证。
"""
from pathlib import Path
import bisect
import numpy as np
import mpmath as mp
import matplotlib.pyplot as plt

out = Path(__file__).resolve().parent
blue, red, ink, grey = '#165f98', '#bf481e', '#233541', '#8a969e'
green = '#2f7d4a'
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


def xi(s):
    return s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)


def grid(f, sig, ts):
    v = np.array([[complex(f(mp.mpc(a, b))) for a in sig] for b in ts])
    return v.real, v.imag


def traces(ax, f, sig, ts, lw=1.4):
    S, T = np.meshgrid(sig, ts)
    re, im = grid(f, sig, ts)
    ax.contour(S, T, re, levels=[0], colors=[blue], linewidths=lw)
    ax.contour(S, T, im, levels=[0], colors=[red], linewidths=lw)
    ax.set_aspect('equal')
    ax.plot([], [], color=blue, label=r'$\mathrm{Re}=0$')
    ax.plot([], [], color=red, label=r'$\mathrm{Im}=0$')


# ---------- 习题图 17.1：Im ξ = 0 在 s = 1/2 处的十字 ----------
def fig17_1():
    sig = np.linspace(.3, .7, 121)
    ts = np.linspace(-.2, .2, 121)
    S, T = np.meshgrid(sig, ts)
    re, im = grid(xi, sig, ts)
    fig, ax = plt.subplots(figsize=(3.4, 3.4))
    m = np.abs(im).max()
    ax.contourf(S, T, im, levels=np.linspace(-m, m, 21), cmap='RdBu_r', alpha=.55)
    ax.contour(S, T, im, levels=[0], colors=[red], linewidths=1.6)
    ax.plot(.5, 0, 'o', ms=4, mfc='white', mec=ink)
    ax.annotate(r'$\xi(\frac{1}{2})\approx0.4971\neq0$', (.5, 0), xytext=(.525, .13),
                arrowprops=dict(arrowstyle='->', lw=.8, color=ink))
    # Im ξ(1/2+u+it) ≈ ξ''(1/2) u t，ξ''(1/2)>0：第一、三象限为正
    for (u, v, lab) in [(.315, .17, '<'), (.6, .17, '>'), (.315, -.18, '>'), (.6, -.18, '<')]:
        ax.text(u, v, r'$\mathrm{Im}\,\xi%s0$' % lab, fontsize=9)
    ax.set(xlabel=r'$\sigma$', ylabel=r'$t$', aspect='equal')
    ax.grid(False)
    save(fig, '17-1')


# ---------- 习题图 17.2：ρ1 附近 ζ 与 ξ 的零迹线（等比例坐标） ----------
def fig17_2():
    g1 = float(mp.zetazero(1).imag)
    sig = np.linspace(.35, .65, 91)
    ts = np.linspace(g1 - .15, g1 + .15, 91)
    fig, axs = plt.subplots(1, 2, figsize=(6.4, 3.2))
    for ax, f, ttl, ang in [(axs[0], mp.zeta, r'$\zeta$', 9.046), (axs[1], xi, r'$\xi$', 90.0)]:
        traces(ax, f, sig, ts)
        ax.plot(.5, g1, 'o', ms=3.5, color=ink, zorder=5)
        if f is xi:  # 临界线整条属于 Im ξ = 0，数值等值线在此退化，直接画出
            ax.axvline(.5, color=red, lw=1.4)
        else:
            ax.axvline(.5, color=grey, lw=.6, ls=':')
        ax.set_title(ttl + r'$\quad(\rho_1=\frac{1}{2}+i\gamma_1)$', fontsize=10)
        ax.set(xlabel=r'$\sigma$', xticks=[.4, .5, .6])
    axs[0].set_ylabel(r'$t$')
    axs[0].annotate(r'$\approx80.95^\circ$', (.5 + .1 * np.cos(np.radians(80.95)), g1 + .1 * np.sin(np.radians(80.95))),
                    xytext=(.56, g1 + .11), fontsize=9, arrowprops=dict(arrowstyle='->', lw=.7, color=ink))
    axs[0].annotate(r'$\approx-9.05^\circ$', (.62, g1 - .12 * np.tan(np.radians(9.05))),
                    xytext=(.53, g1 - .11), fontsize=9, arrowprops=dict(arrowstyle='->', lw=.7, color=ink))
    axs[1].legend(loc='lower right', fontsize=8.5)
    for ax in axs:
        ax.set_yticks([round(g1 - .1, 2), round(g1, 2), round(g1 + .1, 2)])
    fig.tight_layout()
    save(fig, '17-2')


# ---------- 习题图 17.4：平凡零点 -2 附近 ζ 的零迹线 ----------
def fig17_4():
    sig = np.linspace(-2.5, -1.5, 101)
    ts = np.linspace(-.5, .5, 101)
    fig, ax = plt.subplots(figsize=(3.4, 3.4))
    traces(ax, mp.zeta, sig, ts)
    ax.axhline(0, color=red, lw=1.4)  # 实轴整条在 Im ζ = 0 上
    ax.plot(-2, 0, 'o', ms=4, color=ink)
    ax.text(-1.97, .04, r'$-2$', fontsize=9)
    ax.set(xlabel=r'$\sigma$', ylabel=r'$t$')
    ax.legend(loc='upper left', fontsize=8.5)
    save(fig, '17-4')


# ---------- 习题图 18.5：周期 Fourier 部分和与端点处的 Gibbs 振荡 ----------
JUMPS = [(11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (40, -8)]


def fourier(x, N=100, L=30):
    t = np.asarray(x) - 10
    s = np.full_like(t, 26 / 3, dtype=float)
    for n in range(1, N + 1):
        c = sum(J * np.exp(-2j * np.pi * n * (tj - 10) / L) for tj, J in JUMPS) / (2j * np.pi * n)
        s += 2 * np.real(c * np.exp(2j * np.pi * n * t / L))
    return s


def step(x):
    x = np.asarray(x)
    y = (x - 10) % 30 + 10
    v = np.full_like(y, 4.0)
    for tj, J in JUMPS[:-1]:
        v += J * (y >= tj)
    return v


def fig18_5():
    fig, axs = plt.subplots(1, 2, figsize=(6.6, 2.9), gridspec_kw={'width_ratios': [1.7, 1]})
    for ax, (a, b) in [(axs[0], (5, 45)), (axs[1], (39, 41))]:
        xx = np.linspace(a, b, 8001)
        ax.plot(xx, step(xx), color=ink, lw=1, drawstyle='steps-post', label=r'$\pi(x)$ mmmmmm')
        ax.plot(xx, fourier(xx), color=blue, lw=1, label=r'$S_{100}(x)$')
    axs[0].axvspan(13, 35, color='#eef3f7', zorder=0)
    axs[0].set(xlabel=r'$x$', ylim=(1, 14), xticks=[10, 20, 30, 40])
    leg = axs[0].legend(loc='lower center', bbox_to_anchor=(.5, 1.0), ncol=2, fontsize=8.5)
    axs[1].axhline(12, color=grey, lw=.6, ls=':')
    axs[1].axhline(4, color=grey, lw=.6, ls=':')
    axs[1].annotate(r'$+0.73$', (39.85, 12.73), xytext=(39.1, 13.4), fontsize=9,
                    arrowprops=dict(arrowstyle='->', lw=.7, color=ink))
    axs[1].annotate(r'$-0.70$', (40.15, 3.30), xytext=(40.35, 1.6), fontsize=9,
                    arrowprops=dict(arrowstyle='->', lw=.7, color=ink))
    axs[1].set(xlabel=r'$x$', ylim=(1, 14), xticks=[39, 40, 41])
    fig.tight_layout()
    save_zh(fig, '18-5', [
        (*legend_mark(leg, 0), r'$\pi(x)$（周期 $30$）'),
        (*axs[0].transData.transform((17.2, 1.75)), r'\color{black!55}显示窗口 $[13,35]$')])


# ---------- 习题图 19.1：ϑ(t) 与 Gram 点 ----------
def fig19_1():
    t = np.linspace(0, 42, 1200)
    th = np.array([float(mp.siegeltheta(u)) for u in t])
    t0 = float(mp.findroot(lambda u: mp.diff(mp.siegeltheta, u), 6.3))
    fig, ax = plt.subplots(figsize=(6.4, 3.0))
    ax.plot(t, th / np.pi, color=blue)
    for n in range(-1, 6):
        g = float(mp.grampoint(n))
        ax.axhline(n, color=grey, lw=.5, ls=':')
        ax.plot([g, g], [-1.15, n], color=red, lw=.7, ls='--')
        ax.plot(g, n, 'o', ms=3.2, color=red)
        ax.text(g, -1.62, rf'$g_{{{n}}}$', ha='center', va='bottom', fontsize=8.5)
    ax.plot(t0, float(mp.siegeltheta(t0)) / np.pi, 's', ms=3.5, color=ink)
    ax.annotate(r'$t_0\approx6.29$', (t0, float(mp.siegeltheta(t0)) / np.pi), xytext=(8.5, 2.2),
                fontsize=9, arrowprops=dict(arrowstyle='->', lw=.7, color=ink))
    ax.plot(3.436218, -1, 'x', ms=5, color=ink)
    ax.annotate('', (3.436, -1), xytext=(3.0, 3.35), arrowprops=dict(arrowstyle='->', lw=.7, color=ink))
    ax.set(xlabel=r'$t$', ylabel=r'$\vartheta(t)/\pi$', xlim=(0, 42), ylim=(-1.8, 5.6))
    save_zh(fig, '19-1', [(*ax.transData.transform((.6, 3.62)), r'$t\approx3.44$（不是 Gram 点）')])


# ---------- 习题图 19.2：第一个坏 Gram 点附近的 Z(t) ----------
def fig19_2():
    t = np.linspace(278.6, 285.2, 1400)
    z = np.array([float(mp.siegelz(u)) for u in t])
    fig, ax = plt.subplots(figsize=(6.4, 2.9))
    ax.axhline(0, color=ink, lw=.7)
    ax.plot(t, z, color=blue)
    for n in (124, 125, 126, 127):
        g = float(mp.grampoint(n))
        ax.axvline(g, color=red, lw=.7, ls='--')
        ax.plot(g, float(mp.siegelz(g)), 'o', ms=3.3, color=red)
        ax.text(g, 3.45, rf'$g_{{{n}}}$', ha='center', fontsize=8.5,
                bbox=dict(boxstyle='square,pad=0.1', fc='white', ec='none'))
    for k in (126, 127, 128):
        gk = float(mp.zetazero(k).imag)
        ax.plot(gk, 0, 'x', ms=5, color=ink)
        ax.text(gk, -.62, rf'$\gamma_{{{k}}}$', ha='center', fontsize=8.5)
    ax.axvspan(float(mp.grampoint(125)), float(mp.grampoint(127)), color='#eef3f7', zorder=0)
    ax.set(xlabel=r'$t$', ylabel=r'$Z(t)$', xlim=(278.6, 285.2), ylim=(z.min() - .3, 3.9))
    zoom = ax.inset_axes([.52,.07,.44,.36])
    g, z0 = float(mp.grampoint(126)),float(mp.im(mp.zetazero(127)))
    t = np.linspace(g-.006, z0+.006, 80)
    zoom.axhline(0,color=ink,lw=.6)
    zoom.plot(t,[float(mp.siegelz(u)) for u in t],color=blue)
    zoom.plot(g,float(mp.siegelz(g)),'o',color=red,ms=4)
    zoom.plot(z0,0,'x',color=ink,ms=5)
    zoom.set(xticks=[g,z0],xticklabels=['$g_{126}$',r'$\gamma_{127}$'],yticks=[-.03,0])
    zoom.tick_params(labelsize=8,pad=1)
    save(fig, '19-2')


# ---------- 习题图 19.7 与 19.9 共用的零点表 ----------
ZEROS = None


def zeros():
    global ZEROS
    if ZEROS is None:
        import json
        path = out.parents[2]/'数值计算/numerical/ch19/results/zeros.json'
        if path.exists():
            rows = json.loads(path.read_text(encoding='utf8'))['intervals']
            ZEROS = [mp.mpf(r['gamma'].split()[0][1:]) for r in rows[:500]]
        else:
            ZEROS = [mp.zetazero(k).imag for k in range(1, 501)]
    return ZEROS


MU = {1: 1, 2: -1, 3: -1, 4: 0, 5: -1, 6: 1, 7: -1}


def piKM(x, K, M=10):
    G = zeros()[:K]
    nu = int(np.floor(np.log(x) / np.log(2)))
    v = mp.mpf(0)
    for n in range(1, nu + 1):
        if MU[n] == 0:
            continue
        y = mp.mpf(x) ** (mp.mpf(1) / n)
        L = mp.log(y)
        J = (mp.li(y) - sum(2 * mp.re(mp.ei(mp.mpc(.5, g) * L)) for g in G)
             - mp.log(2) - sum(mp.ei(-2 * m * L) for m in range(1, M + 1)))
        v += mp.mpf(MU[n]) / n * J
    return float(v)


def fig19_7():
    x = np.concatenate([np.linspace(30.6, 31.995, 140), np.linspace(32.005, 33.4, 140)])
    fig, ax = plt.subplots(figsize=(6.4, 2.9))
    for K, c in [(60, blue), (500, red)]:
        y = np.array([piKM(u, K) for u in x])
        ax.plot(x[x < 32], y[x < 32], color=c, lw=1.2, label=rf'$\pi_{{{K},10}}(x)$')
        ax.plot(x[x > 32], y[x > 32], color=c, lw=1.2)
    xs = np.linspace(30.6, 33.4, 2000)
    ax.plot(xs, np.where(xs < 31, 10, 11), color=ink, lw=1, drawstyle='steps-post', label=r'$\pi(x)$')
    ax.axvline(32, color=grey, lw=.6, ls=':')
    ax.set(xlabel=r'$x$', xlim=(30.6, 33.4), ylim=(9.6, 11.5))
    ax.legend(loc='lower right', fontsize=8.5)
    save_zh(fig, '19-7', [(*ax.transData.transform((32.03, 10.28)), r'$x=32=2^5$：新增 $n=5$ 一项')])


# ---------- 习题图 19.9：Turing 方法 ----------
def fig19_9():
    G = [float(g) for g in zeros()]
    count = lambda t: bisect.bisect_right(G, t)
    T = 530.0
    t = np.linspace(T, 545, 3001)
    th = np.array([float(mp.siegeltheta(u)) for u in t])
    n = np.array([count(u) for u in t])
    S = n - 1 - th / np.pi
    # 计数台阶的积分按跳跃位置精确分段，只有光滑项用梯形求积。
    I = (count(T)-1)*(t-T) - np.r_[0,np.cumsum((th[1:]+th[:-1]) * np.diff(t)/(2*np.pi))]
    for z in G:
        if T < z <= t[-1]:
            I += np.maximum(0,t-z)
    fig, axs = plt.subplots(1, 2, figsize=(6.7, 2.9))
    axs[0].axhline(0, color=ink, lw=.6)
    axs[0].plot(t, S, color=blue, lw=1)
    axs[0].set(xlabel=r'$t$', ylabel=r'$n(t)-1-\vartheta(t)/\pi$', xlim=(T, 545))
    bound = 2.067 + 0.059 * np.log(t)
    axs[1].plot(t, I, color=blue, lw=1.2, label=r'$I(T^\prime)$')
    axs[1].plot(t, I + (t - T), color=red, lw=1.2, label=r'$I(T^\prime)+(T^\prime-530)$')
    g292 = G[291]
    axs[1].plot(t, I + (t - T) - np.maximum(0, t - g292), color=green, lw=1.1, ls='--', label=r'$I(T^\prime)+(\gamma_{292}-530)$')
    axs[1].plot(t, bound, color=ink, lw=1, ls=':', label=r'$2.067+0.059\log T^\prime$')
    axs[1].set(xlabel=r'$T^\prime$', xlim=(T, 545), ylim=(-1, 9))
    fig.tight_layout(rect=(0, .13, 1, 1))
    fig.legend(*axs[1].get_legend_handles_labels(), loc='lower center', ncol=2, fontsize=8.3)
    save(fig, '19-9')
    print('19.9: max I on [530,545] =', I.max())


def panel4(size=(7.45,2.55)):
    fig, ax = plt.subplots(1,2,figsize=size,layout='constrained')
    for a in ax:
        a.spines[['right','top']].set_visible(False)
        a.grid(False)
        a.tick_params(length=3)
    return fig, ax

def style4():
    return plt.rc_context({'font.family':'serif','font.serif':['cmr10','DejaVu Serif'],
                           'font.size':10,'mathtext.fontset':'cm','pdf.fonttype':42,
                           'lines.linewidth':1.6,'legend.fontsize':9,'legend.frameon':False})

B4,O4,G4,T4 = '#175582','#b74414','#717780','#00766a'

def lines4(a, angles, title):
    a.set_aspect('equal')
    a.set(xlim=(-1.2,1.2),ylim=(-1.14,1.14),title=title)
    a.axis('off')
    for j, group in enumerate(angles):
        for deg in group:
            t = np.deg2rad(deg)
            a.plot(np.array([-1,1])*np.cos(t),np.array([-1,1])*np.sin(t),
                   ['-','--'][j],color=[B4,O4][j],lw=2)
    a.plot(0,0,'ko',ms=4)

# 图 17.3
def fig173():
    fig,ax = panel4((6.4,2.25))
    for m,a in zip([2,3],ax):
        v = np.arange(m)*180/m
        lines4(a,(v+90/m,v),'('+('a' if m==2 else 'b')+')  $s^'+str(m)+'$')
        u = np.linspace(0,np.pi/(2*m))
        a.plot(.43*np.cos(u),.43*np.sin(u),color='k',lw=.9)
        a.text(.56,.17 if m==2 else .1,'$%d^\\circ$'%(90/m))
    return fig

# 图 18.1
def fig181():
    fig,ax = panel4()
    g = float(mp.im(mp.zetazero(1)))
    u = np.linspace(np.log(2),np.log(50),1500)
    y = np.cos(g*u-np.arctan(2*g))
    for a,x,label in zip(ax,[np.exp(u),u],['(a)  $x$',r'(b)  $u=\log x$']):
        a.axhline(0,color=G4,lw=.6)
        a.plot(x,y,color=B4)
        a.set(xlim=(x[0],x[-1]),ylim=(-1.15,1.15),xlabel=label,yticks=[-1,0,1])
    return fig

# 图 20.2
def fig202():
    fig,(a,b) = panel4()
    r = mp.findroot(lambda s: mp.diff(mp.zeta,s)+1,(.03,.05))
    f = lambda s: (s+mp.zeta(s))/2
    h = np.linspace(-.12,.12,241)
    for d,c,ls in [(1,B4,'-'),(1j,O4,'--')]:
        z = d*h
        a.plot(z.real,z.imag,ls,color=c)
        w = np.array([complex(f(r+complex(t))-f(r)) for t in z])
        b.plot(w.real*1000,w.imag*1000,ls,color=c)
    a.set(xlabel=r'(a)  $\mathrm{Re}(s-\sigma_*)$',ylabel=r'$\mathrm{Im}(s-\sigma_*)$',aspect='equal')
    b.set(xlabel=r'(b)  $10^3\,\mathrm{Re}\,\Delta w$',ylabel=r'$10^3\,\mathrm{Im}\,\Delta w$')
    for p in (a,b): p.plot(0,0,'ko',ms=4)
    return fig

# 图 20.3
def fig203():
    fig,(a,b) = panel4()
    g = float(mp.grampoint(126))
    z = float(mp.im(mp.zetazero(127)))
    t = np.linspace(g-.014,z+.016,240)
    w = np.array([complex(mp.zeta(.5+1j*float(v))) for v in t])
    v = float(mp.siegelz(g))
    for p in (a,b):
        p.axhline(0,color=G4,lw=.7)
    a.plot(t,w.imag*1000,color=B4)
    a.set(xlabel='(a)  $t$',xticks=[g,z],xticklabels=['$g_{126}$',r'$\gamma_{127}$'],ylabel='$10^3Y$')
    a.plot(g,0,'s',color=O4)
    a.plot(z,0,'ko')
    b.plot(w.real,w.imag*1000,color=B4)
    b.plot(v,0,'s',color=O4)
    b.plot(0,0,'ko')
    b.set(xlabel='(b)  $X$',ylabel='$10^3Y$')
    b.text(v-.009,-.52,'$w(g_{126})$',color=O4)
    b.text(.002,.13,'$0$')
    b.annotate('',(w[199].real,1000*w[199].imag),(w[182].real,1000*w[182].imag),arrowprops=dict(arrowstyle='->',color=B4))
    return fig

if __name__ == '__main__':
    with style4():
        for num, draw in [('17-3',fig173),('18-1',fig181),('20-2',fig202),('20-3',fig203)]:
            save(draw(),num)
    fig17_1(); fig17_2(); fig17_4(); fig18_5(); fig19_1(); fig19_2(); fig19_7(); fig19_9()
