"""运行 --check 只读核对，--out 另存。"""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check', action='store_true')
parser.add_argument('--out', type=Path, default=Path(__file__).resolve().parent / 'data')
args = parser.parse_args()


def save(name, rows):
    path = args.out / name
    content = '\n'.join(rows) + '\n'
    if args.check:
        if path.read_text(encoding='ascii') != content:
            raise ValueError(f'数据不符 {path}')
    else:
        args.out.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding='ascii')
    print('OK', path)

import numpy as np
from scipy import special
from scipy.integrate import simpson


def hardy(T):
    # Euler–Maclaurin 公式，在 N 之前直接求和，尾项保留 20 个 Bernoulli 修正项。
    t = T + np.arange(T*400+1)*.0025
    s = .5+1j*t
    N = T+50
    logs = np.log(np.arange(1, N))
    step = np.exp(-.0025j*logs)
    z = np.empty(len(s), complex)
    # 每 500 个网格点重新计算初值，避免连续乘法误差积累。
    for i in range(0, len(s), 500):
        size = min(len(s)-i, 500)
        terms = np.empty((size, N-1), complex)
        terms[:] = step
        terms[0] = np.exp(-s[i]*logs)
        np.cumprod(terms, axis=0, out=terms)
        z[i:i+size] = terms.sum(axis=1)
    tail = N/(s-1)+.5
    factor = s/N
    for j, b in enumerate(special.bernoulli(40)[2::2], 1):
        tail += factor*(b/special.factorial(2*j))
        factor *= (s+2*j-1)*(s+2*j)/N**2
    z += tail*np.exp(-s*np.log(N))
    Z = z*np.exp(1j*(special.loggamma(s/2).imag-t*.5*np.log(np.pi)))
    assert max(abs(Z.imag)) < 1e-7
    return z, Z.real


table = ['T,real,imag,absolute,signed,power,changes']
steps = ['T,h,absolute,signed']
for T, count in zip([100, 300, 1000, 3000], [50, 203, 868, 3129]):
    z, fine = hardy(T)
    values = []
    for k in [8, 4, 2, 1]:
        h = .0025*k
        y = fine[::k]
        a = simpson(abs(y), dx=h)
        b = simpson(y, dx=h)
        values.append((a, b))
        steps.append(f'{T},{h},{a:.6f},{b:.8f}')
    da, db = abs(np.subtract(values[0], values[1]))
    print(T, '步长加倍后的变化', da, db, flush=True)
    assert da < .03 and db < 1e-7
    a, b = values[1]
    assert round(a, 2) == round(values[-1][0], 2)
    w = simpson(z[::4], dx=.01)
    Z = fine[::4]
    changes = np.count_nonzero(Z[1:]*Z[:-1] < 0)
    assert changes == count and abs(w-T) < 2.1
    table.append(f'{T},{w.real:.2f},{w.imag:.2f},{a:.2f},{b:.2f},{T**.75:.1f},{changes}')
    if T == 1000:
        def cumulative(y):
            return np.r_[0, np.cumsum(y[:-1:2]+4*y[1::2]+y[2::2])*.01/3]
        signed, absolute = cumulative(Z), cumulative(abs(Z))
        assert abs(signed[-1]-b) < 1e-8 and abs(absolute[-1]-a) < 1e-8
        print('累积积分极值', min(signed), max(signed))
        save('curve.csv', ['t,signed,absolute'] + [
            f'{T+i*.02:.1f},{signed[i]:.4f},{absolute[i]:.4f}'
            for i in range(0, len(signed), 25)])
save('table.csv', table)
save('steps.csv', steps)
t = np.arange(500, 1001, 2)
d = .5*(special.digamma(.25+.5j*t).real-np.log(np.pi))
save('phase.csv', ['t,n10,n11,n12'] + [
    str(x)+''.join(f',{v-np.log(n):.7f}' for n in [10, 11, 12]) for x, v in zip(t, d)])
