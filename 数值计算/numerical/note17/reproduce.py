"""第 17 篇。独立重算零点、周期 Fourier 部分和与离散误差，不读取缓存。"""
import argparse
from pathlib import Path
import numpy as np
from scipy.special import expi
from flint import ctx, acb


def prime_powers(limit):
    data = []
    for p in range(2, limit):
        if any(p % d == 0 for d in range(2, int(p**.5)+1)):
            continue
        q, k = p, 1
        while q < limit:
            data.append((q,1/k))
            q,k = q*p,k+1
    return np.array(sorted(data)).T


def fourier(a,b,N,x,q,w):
    """把各跳跃的锯齿级数相加，包括周期接缝。"""
    inside = (a < q) & (q < b)
    t,h = q[inside],w[inside]
    L = b-a
    mean = w[q<=a].sum() + h @ (b-t)/L
    t,h = np.r_[a,t],np.r_[-h.sum(),h]
    omega = 2*np.pi/L
    out = np.full_like(x,mean)
    for start in range(1,N+1,128):
        n = np.arange(start,min(N+1,start+128))
        coef = (np.exp(-1j*omega*np.outer(n,t-a)) @ h)/(np.pi*n)
        out += (coef @ np.exp(1j*omega*np.outer(n,x-a))).imag
    return out


def rms(e):
    return np.sqrt(np.mean(e**2,axis=-1))


def compute():
    q,w = prime_powers(1000)
    # 整数格点除以 200，避免累加步长后错过跳点。
    x = np.arange(2600,7001)/200
    target = sum(v*((x>t)+.5*(x==t)) for t,v in zip(q,w) if t<=35)
    z = np.array([complex(r) for r in acb.zeta_zeros(1,400)])
    u = np.log(x)
    # 尾积分 = -sum Ei(-2mu)。m>10 的余项在 x>=13 时小于 1e-25。
    base = expi(u)-np.log(2)-sum(expi(-2*m*u) for m in range(1,11))
    terms = expi(z[:,None]*u)
    errors = base-target-2*np.cumsum(terms.real,axis=0)
    F = fourier(10,40,100,x,q,w)-target
    sample = []
    for stride in [10,5,2,1]:
        e = rms(errors[:,::stride])
        f = rms(F[::stride])
        first = np.flatnonzero(e<=f)
        sample.append([stride/200,len(x[::stride]),f,*e[[99,249,399]],first[0]+1 if first.size else -1])
    print('step, count, F100, R100, R250, R400, first K',np.array(sample))
    xs = x[::10]
    far = np.min(abs(xs[:,None]-q),axis=1)>=.5
    if far.sum()!=260:
        raise ArithmeticError('远离跳点的网格有误')
    def stats(e):
        return rms(e),abs(e[far]).max()
    main = [[0,0,k,*stats(errors[k-1,::10])] for k in (25,50,100,200,250,400)]
    bw = []
    for a,b in [(10,40),(2,100),(2,1000)]:
        def measure(n):
            return stats(fourier(a,b,n,xs,q,w)-target[::10])
        for n in (25,100):
            main.append([a,b,n,*measure(n)])
        n = round((b-a)*100/30)
        bw.append([a,b,n,2*np.pi*n/(b-a),*measure(n)])
    print('a,b,N,omega,rms,maxfar',np.array(bw))
    # 最小二乘仅作病态性诊断。不同 BLAS 的秩和末位数可能不同。
    for k in (25,100):
        B = np.vstack([np.ones_like(xs),base[::10],terms[:k,::10].real,terms[:k,::10].imag]).T
        for cut in (None,1e-10,1e-8):
            coef,_,rank,sv = np.linalg.lstsq(B,target[::10],rcond=cut)
            print('fit',k,cut,rank,B.shape[1],sv[0]/sv[-1],stats(B@coef-target[::10]))
    return {'comparison':('a,b,order,rms,maxfar',main),
            'sampling':('step,count,F100,R100,R250,R400,first',sample),
            'bandwidth':('a,b,N,omega,rms,maxfar',bw)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=Path(__file__).resolve().parent / 'data')
    parser.add_argument('--check', action='store_true', help='只核对数据，不写入')
    parser.add_argument('--bits', type=int, default=160, help='FLINT 工作精度，至少 100 位')
    args = parser.parse_args()
    if args.bits < 100:
        parser.error('至少需要 100 位二进制精度')
    ctx.prec = args.bits
    if not args.check:
        args.out.mkdir(parents=True, exist_ok=True)
    for name, (header, rows) in compute().items():
        path = args.out / (name + '.csv')
        values = np.asarray(rows)
        if not np.isfinite(values).all():
            raise ArithmeticError(name)
        if args.check:
            with path.open(encoding='ascii') as f:
                if f.readline().strip() != header:
                    raise ValueError(f'列名不一致 {path}')
                old = np.loadtxt(f, delimiter=',', ndmin=2)
            np.testing.assert_allclose(old, values, rtol=2e-10, atol=2e-11)
        else:
            np.savetxt(path, values, delimiter=',', header=header, comments='', fmt='%.17g')
        print(name, len(values), 'OK')


if __name__ == '__main__':
    main()
