"""第 08 篇两幅图与习题 14.4。每次重新求零点，不使用缓存。"""
import argparse
from pathlib import Path
import numpy as np
import mpmath as mp
from flint import acb, ctx


def arithmetic(x):
    # 只需 2 至 30 的素数幂。筛出素数后逐次乘 p。
    psi = np.zeros_like(x)
    psi1 = np.zeros_like(x)
    jumps = []
    for p in range(2, 31):
        if any(p % d == 0 for d in range(2, p)):
            continue
        q = p
        while q <= 30:
            jumps.append(q)
            psi += np.log(p) * (x >= q)
            psi1 += np.log(p) * np.maximum(x - q, 0)
            q *= p
    return psi, psi1, sorted(jumps)


def compute():
    z = np.array([complex(r) for r in acb.zeta_zeros(1, 2000)])
    if not np.all(np.diff(z.imag) > 0) or not np.all(z.real == .5):
        raise ArithmeticError('零点位置或次序异常')
    k = np.array([1,2,3,4,5,7,10,15,20,30,40,50,70,100,150,200,300,400,500,700,1000,1500,2000])
    sums = np.c_[k, z.imag[k-1], np.cumsum(2/abs(z))[k-1],
                 np.cumsum(2/abs(z*(z+1)))[k-1]]
    x = np.linspace(2.02, 30, 700)
    psi, psi1, jumps = arithmetic(x)
    with mp.workprec(ctx.prec):
        c = float(mp.diff(mp.zeta, -1)/mp.zeta(-1))

    def main0(t):
        return t - np.log(2*np.pi) - .5*np.log1p(-t**-2)

    def main1(t):
        # 平凡零点和（正号定义）由 atanh 和 log 的幂级数合并。
        tail = np.arctanh(1/t) + t/2*np.log1p(-t**-2)
        return t*t/2 - t*np.log(2*np.pi) + c - tail

    # 在同一横坐标写出左、右极限。连接线只表示跳跃。
    edges = [x[0]] + [q for q in jumps if x[0] < q < x[-1]] + [x[-1]]
    steps = []
    for a,b in zip(edges, edges[1:]):
        t = np.linspace(a, b, 1 + int(np.ceil((b-a)/.07)))
        value = arithmetic(np.array([a],float))[0][0]
        steps.extend(zip(t, value - main0(t)))
    result = {'abs-data': ('K,gamma,s1,s2', sums),
              'psi-exact': ('x,y', steps)}
    term = -2*np.exp(np.log(x[:,None])*z[:50])/z[:50]
    errors = []
    for name, target, terms in [('psi', psi-main0(x), term),
                               ('psi1', psi1-main1(x), term*x[:,None]/(z[:50]+1))]:
        approx = np.cumsum(terms.real,axis=1)[:,[9,49]]
        diff = approx - target[:,None]
        print(name, 'RMS', np.sqrt(np.mean(diff**2,axis=0)), 'max', abs(diff).max(axis=0))
        errors.extend(zip([int(name=='psi1')]*2,[10,50],np.sqrt(np.mean(diff**2,axis=0)),abs(diff).max(axis=0)))
        result[name+'-data'] = ('x,ex,k10,k50', np.c_[x,target,approx])
    result['errors'] = ('integrated,K,rms,maxabs',errors)
    exact = arithmetic(np.array([20.]))[1][0]
    partial = main1(20.) - 2*np.cumsum((20**(z+1)/(z*(z+1))).real)
    print('psi1(20)', exact, 'K=10,100,1000', partial[[9,99,999]])
    np.testing.assert_allclose(partial[[9,99,999]],[165.70862,165.83574,165.83680],rtol=0,atol=5e-6)
    return result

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
