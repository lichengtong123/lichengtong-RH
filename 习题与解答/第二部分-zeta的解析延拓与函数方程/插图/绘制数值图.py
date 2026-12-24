"""用 Python 3、mpmath、NumPy 和 Matplotlib 重新生成第二部分的两份矢量图。"""
from pathlib import Path
import numpy as np
import mpmath as mp
import matplotlib.pyplot as plt

out = Path(__file__).resolve().parent
blue, red, ink = '#165f98', '#bf481e', '#233541'
plt.rcParams.update({'font.size':10, 'mathtext.fontset':'cm','font.family':'serif',
    'font.serif':['Latin Modern Roman','CMU Serif','Computer Modern Roman','cmr10','DejaVu Serif'],
    'axes.formatter.use_mathtext':True,
    'pdf.fonttype':42, 'axes.spines.top':False, 'axes.spines.right':False,
    'axes.edgecolor':ink,'axes.linewidth':.7, 'axes.axisbelow':True,
    'axes.grid':True,'grid.color':'#dee4e8','grid.linewidth':.5,
    'legend.frameon':False,'lines.linewidth':1.45, 'xtick.labelsize':9,'ytick.labelsize':9})

def save(fig,num):
    fig.savefig(out/f'fig-{num}.pdf',bbox_inches='tight',pad_inches=.045,
                metadata={'CreationDate':None,'ModDate':None})
    plt.close(fig)

def gamma_real():
    fig,ax=plt.subplots(figsize=(6.5,2.8))
    ax.axhline(0,color=ink,lw=.8)
    for k in range(-4,1):
        ax.axvline(k,color=ink,ls='--',lw=.7)
    for a,b in zip([-4.5,-4,-3,-2,-1,0],[-4,-3,-2,-1,0,3]):
        x=np.linspace(a+.0001,b-.0001,600)
        v=np.array([float(mp.gamma(z)) for z in x])
        ax.plot(x,v,color=blue if v[0]>0 else red,lw=1.45)
        if a<0:
            ax.text((a+b)/2,5 if v[0]>0 else -5,'$+$' if v[0]>0 else '$-$',ha='center',va='center')
    for z,xy in [(-.5,(.45,-4)),(-1.5,(-2.5,4.3))]:
        v=float(mp.gamma(z))
        ax.plot(z,v,'o',ms=4,color=ink)
        ax.annotate(r'$\Gamma(-%d/2)$'%int(-2*z),(z,v),xytext=xy,ha='center',
                    arrowprops=dict(arrowstyle='->',lw=.8,color=ink))
    ax.set(xlim=(-4.5,3),ylim=(-6,6),xticks=range(-4,4),xlabel='$x$',ylabel=r'$\Gamma(x)$')
    save(fig,'7-1')

def tracks():
    fig,(a,b)=plt.subplots(1,2,figsize=(6.65,3.05))
    n=np.arange(1,10001)
    s=1+2j
    z=complex(mp.zeta(s))
    v=np.cumsum(n**(-s))
    a.plot(v.real,v.imag,color=blue,lw=1,marker='.',ms=1.3,markevery=3)
    a.plot([1],[0],'o',ms=3,color=blue)
    circ=z+.5*np.exp(1j*np.linspace(0,2*np.pi,500))
    a.plot(circ.real,circ.imag,'--',color=red,lw=1.1)
    a.scatter(z.real,z.imag,marker='x',color=ink)
    a.text(z.real,z.imag+.08,r'$\zeta(1+2i)$',ha='center')
    a.set_title(r'$\mathrm{(a)}\quad s=1+2i$',fontsize=11)
    rho=complex(mp.zetazero(1))
    v=np.cumsum(n**(-rho))
    b.plot(v.real,v.imag,color=blue,lw=.9)
    b.plot(v[-1].real,v[-1].imag,'o',color=blue,ms=3)
    b.set_title(r'$\mathrm{(b)}\quad s=\rho_1$',fontsize=11)
    b.set(xlim=(-7.5,7.5),ylim=(-7.5,7.5),xticks=[-6,-3,0,3,6],yticks=[-6,-3,0,3,6])
    for ax in [a,b]:
        ax.set_aspect('equal',adjustable='box')
        ax.set(xlabel=r'$\mathrm{Re}\,S_N$',ylabel=r'$\mathrm{Im}\,S_N$')
    fig.tight_layout()
    save(fig,'8-1')

if __name__=='__main__':
    gamma_real()
    tracks()
