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

from math import isqrt, pi

# 直接划去平方倍数，与 Möbius 有限和交叉核对。
limit = 10**6
free = bytearray([1])*(limit+1)
mu = [1]*(isqrt(limit)+1)
prime = bytearray([1])*len(mu)
for p in range(2, len(mu)):
    if prime[p]:
        for k in range(p, len(mu), p):
            prime[k] = 0
            mu[k] *= -1
        for k in range(p*p, len(mu), p*p):
            mu[k] = 0
        free[p*p::p*p] = bytes(limit//(p*p))
table = {20:13, 100:61, 1000:608, 10000:6083, 100000:60794, limit:607926}
sample = set(table) | {round(10**(1+j/200)) for j in range(1001)}
rows = ['x,Q,ratio,error']
summary = ['x,Q,ratio,difference']
Q = 0
for x in range(1, limit+1):
    Q += free[x]
    if x not in sample:
        continue
    D = isqrt(x)
    assert Q == sum(mu[d]*(x//(d*d)) for d in range(1, D+1))
    err = Q-6*x/pi**2
    assert abs(err) <= D+x/D
    rows.append(f'{x},{Q},{Q/x:.9f},{err:.6f}')
    if x in table:
        assert Q == table[x]
        summary.append(f'{x},{Q},{Q/x:.6f},{err/x:+.6f}')
save('density.csv', rows)
save('counts.csv', summary)
