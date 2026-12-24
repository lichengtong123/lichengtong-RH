"""用 Python 3、mpmath、NumPy 和 Matplotlib 重新生成第一部分的五份矢量图。"""
from pathlib import Path
import numpy as np
import mpmath as mp
import matplotlib.pyplot as plt
from matplotlib.ticker import LogLocator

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

def truncation():
    with mp.workdps(40):
        x=10**6
        ns=np.arange(1,26)
        terms=[x*mp.factorial(k-1)/mp.log(x)**k for k in range(1,26)]
        errors=[abs(mp.fsum(terms[:n])-mp.li(x)) for n in ns]
    assert np.argmin(terms)==13 and np.argmin(errors)==12
    fig,ax=plt.subplots(figsize=(6.3,2.45))
    for data,style,col,name in [(terms,'o-',blue,r'$t_n$'),(errors,'s--',red,r'$|S_n-\mathrm{li}(10^6)|$')]:
        ax.semilogy(ns,list(map(float,data)),style,c=col,ms=3.7,label=name)
    ax.set(xlim=(.5,25.5),ylim=(.12,2e5),xticks=[1,4,8,13,14,18,22,25])
    ax.yaxis.set_major_locator(LogLocator(numticks=8))
    ax.set_xlabel('$n$',labelpad=0)
    for k,y,xy,col in [(13,errors[12],(6,.34),red),(14,terms[13],(17,49),blue)]:
        ax.annotate(f'$n={k}$',(k,float(y)),xytext=xy,ha='center',va='center',color=col,
                    arrowprops=dict(arrowstyle='->',color=col,lw=.9))
    ax.legend(loc='upper right',ncol=2)
    save(fig,'1-2')

def kernel(y,T,c):
    # 对 u=log y 求导，dK/du = exp(cu) sin(Tu)/(pi u)，再从 0 积到 u。
    z,w=np.polynomial.legendre.leggauss(96)
    u=np.log(y)
    v=u[:,None]*(1+z)/2
    return np.arctan(T/c)/np.pi+u*T/(2*np.pi)*((np.exp(c*v)*np.sinc(T*v/np.pi))@w)

def dots(ax,x,lo,hi,col):
    small=abs(hi-lo)<.6
    ax.scatter([x,x],[lo,hi],s=7 if small else 16,edgecolor=col,facecolor='white',zorder=5,lw=.75)
    ax.scatter(x,(lo+hi)/2,s=5 if small else 10,color=col,zorder=6,linewidths=0)

def perron():
    fig,(a,b)=plt.subplots(1,2,figsize=(6.6,2.55),sharey=True,gridspec_kw={'width_ratios':[1.25,1],'wspace':.12})
    for ax,end in [(a,1.6),(b,4)]:
        ax.hlines([0,1],[.4,1],[1,end],color=ink,lw=1,ls='--',zorder=3)
        ax.axvline(1,color='#89939b',lw=.6,ls=':')
        ax.set(xlim=(.4,end),ylim=(-.18,1.24),yticks=[0,.5,1],xlabel='$y$')
        dots(ax,1,0,1,ink)
    for T,col,ls in [(10,red,'-.'),(30,'#617583',':'),(100,blue,'-')]:
        y=np.linspace(.4,1.6,1201)
        a.plot(y,kernel(y,T,1),color=col,lw=1.15,ls=ls,label=f'$T={T}$')
    a.set_xticks([.4,.7,1,1.3,1.6])
    a.legend(loc='upper left',fontsize=8,handlelength=2.4,borderpad=.2)
    y=np.linspace(.4,4,800)
    b.plot(y,np.maximum(0,1-1/y),color=red,lw=1.65)
    b.set_xticks([1,2,3,4])
    b.text(2.4,1.07,r'$\delta(y)$',color=ink)
    b.text(1.62,.22,r'$\max(0,1-1/y)$',color=red)
    a.set_title(r'$\mathrm{(a)}\quad K_T(y),\quad c=1$',fontsize=11)
    b.set_title(r'$\mathrm{(b)}\quad \delta(y),\quad \max(0,1-1/y)$',fontsize=11)
    save(fig,'4-6')

# 图 4.7 统一嵌入 Computer Modern 的 TrueType 字体。
@plt.rc_context({'font.serif': ['cmr10', 'DejaVu Serif']})
def poisson():
    """f_t(x)=exp(-pi t x^2) 与其 Fourier 变换在整数处的取值，t=0.1。"""
    t=.1
    f=lambda x: np.exp(-np.pi*t*x**2)
    fh=lambda x: np.exp(-np.pi*x**2/t)/np.sqrt(t)
    n=np.arange(-20,21)
    assert abs(f(n).sum()-fh(n).sum())<1e-12
    fig,(a,b)=plt.subplots(1,2,figsize=(6.6,2.55),gridspec_kw={'width_ratios':[1.35,1],'wspace':.2})
    for ax,g,end,col,top,lab in [(a,f,7,blue,1.18,r'$\mathrm{(a)}\quad f_t(x)$'),(b,fh,2.5,red,3.73,r'$\mathrm{(b)}\quad \hat{f}_t(\xi)$')]:
        x=np.linspace(-end,end,1601)
        k=np.arange(-int(end),int(end)+1)
        ax.axhline(0,color=ink,lw=.65)
        ax.plot(x,g(x),color='#89939b',lw=1,ls='--')
        ax.vlines(k,0,g(k),color=col,lw=2.1,zorder=4)
        ax.scatter(k,g(k),s=13,color=col,zorder=5)
        ax.set(xlim=(-end,end),ylim=(-.04*top,top))
        ax.set_title(lab,fontsize=11)
    a.set(xticks=range(-6,7,2),yticks=[0,.5,1],xlabel='$x$')
    b.set(xticks=range(-2,3),yticks=[0,1,2,3],xlabel=r'$\xi$')
    save(fig,'4-7')

def residual():
    fig,(a,b)=plt.subplots(2,1,figsize=(6.4,3.35),sharex=True,gridspec_kw={'height_ratios':[1.5,1],'hspace':.14})
    a.plot([1,10],[.5,9.5],ls='--',color=red,label=r'$x-1/2$')
    a.plot([],[],color=blue,label=r'$\lfloor x\rfloor_0$')
    a.legend(loc='upper left',ncol=2,fontsize=9)
    b.axhline(0,c=ink,lw=.65)
    for n in range(1,11):
        dots(a,n,n-1,n,blue)
        dots(b,n,-.5,.5,blue)
        if n<10:
            a.hlines(n,n,n+1,color=blue,lw=1.55)
            b.plot([n,n+1],[.5,-.5],c=blue)
    a.set(ylim=(-.6,10.6),yticks=[0,2,4,6,8,10])
    b.set(xlim=(.88,10.12),xticks=range(1,11),ylim=(-.64,.64),yticks=[-.5,0,.5],
          yticklabels=[r'$-1/2$','$0$',r'$1/2$'],ylabel='$E(x)$',xlabel='$x$')
    save(fig,'6-2')

def inversion():
    fig,axs=plt.subplots(3,1,figsize=(6.45,5.05),sharex=True,gridspec_kw={'height_ratios':[2.15,1,1.2],'hspace':.19})
    jumps={2:1,3:1,4:.5,5:1,7:1,8:1/3,9:.5,11:1,13:1}
    for i,(ax,label,col) in enumerate(zip(axs,[r'$J_0(x)$',r'$C(x)$',r'$\pi_0(x)$'],[blue,red,ink])):
        for x in (4,8,9):
            ax.axvspan(x-.17,x+.17,color='#e6e8ea',lw=0)
        left,value=2,0
        for x,j in jumps.items():
            change=[j,-j if j<1 else 0,j if j==1 else 0][i]
            if not change: continue
            if x>left: ax.hlines(value,left,x,color=col,lw=1.55)
            dots(ax,x,value,value+change,col)
            left,value=x,value+change
        ax.hlines(value,left,15,color=col,lw=1.55)
        ax.set_ylabel(label,rotation=0,labelpad=18,va='center',fontsize=12,color=col)
        ax.set_xlim(1.8,15.1)
        ax.set_xticks(range(2,16))
        ax.grid(axis='x',visible=False)
    axs[0].set(ylim=(-.4,7.8),yticks=[0,2,4,6])
    axs[1].set(ylim=(-1.48,.14),yticks=[0,-.5,-5/6,-4/3],yticklabels=['$0$',r'$-1/2$',r'$-5/6$',r'$-4/3$'])
    axs[2].set(ylim=(-.4,6.45),yticks=[0,2,4,6],xlabel='$x$')
    save(fig,'6-6')

if __name__=='__main__':
    truncation()
    perron()
    poisson()
    residual()
    inversion()
