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

import math

weights = ['n,w,m3']
for n in range(1, 21):
    w = 6/(math.pi*n)**2
    weights.append(f'{n},{w:.6f},{w if n%3 == 0 else 0:.6f}')
save('weights.csv', weights)
primes = []
p = 2
while len(primes) < 100:
    if all(p % q for q in primes if q*q <= p):
        primes.append(p)
    p += 1
rows = ['r,s2,s15']
a = b = 1
for r, p in enumerate(primes, 1):
    a *= 1-p**-2
    b *= 1-p**-1.5
    rows.append(f'{r},{a:.6f},{b:.6f}')
assert p == 541 and a > 6/math.pi**2
save('product.csv', rows)
rows = ['k,p2,p3']
for k in range(4):
    rows.append(str(k)+''.join(f',{(1-p**-2)*p**(-2*k):.8f}' for p in (2, 3)))
for p in (2, 3):
    assert abs(sum((1-p**-2)*p**(-2*k) for k in range(4))+p**-8-1) < 1e-14
save('exponents.csv', rows)
