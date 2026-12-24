"""默认生成 data 下的文件，--check 只读核对。"""
import argparse
from pathlib import Path
import mpmath as mp

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check', action='store_true')
parser.add_argument('--out', type=Path, default=Path(__file__).resolve().parent / 'data')
args = parser.parse_args()


def save(name, content):
    path = args.out / name
    if args.check:
        if path.read_text(encoding='ascii') != content:
            raise ValueError(f'数据不符 {path}')
    else:
        args.out.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding='ascii')
    print('OK', path)


from math import fsum, isqrt

mp.mp.dps = 60
mu = [0,1]
for k in range(2,161):
    mu.append(-sum(mu[d] for d in range(1,k) if k % d == 0))


def transform(s, start):
    return mp.fsum(mu[k]*mp.log(mp.zeta(k*s))/k
                   for k in range(start,161) if mu[k])


H = -transform(mp.mpf(1),2)
M = mp.euler-H
assert abs(M-mp.mertens) < mp.mpf('1e-45')
print('H, M', mp.nstr(H,18),mp.nstr(M,18))
rows = ['d,P,approx,logzeta']
for j in range(41):
    h = mp.power(10,mp.mpf(j-40)/10)
    value = transform(1+h,1)
    assert abs(value-mp.primezeta(1+h)) < mp.mpf('1e-45')
    rows.append(','.join(mp.nstr(v,24) for v in
                        (h,value,-mp.log(h)-H,mp.log(mp.zeta(1+h)))))
save('P-data.csv','\n'.join(rows)+'\n')

# 下标 i 对应奇数 2i+1，素数 2 单独处理。
limit = 10**8
mask = bytearray([1])*(limit//2)
mask[0] = 0
for p in range(3,isqrt(limit)+1,2):
    if mask[p//2]:
        start = p*p//2
        mask[start::p] = bytes((len(mask)-start+p-1)//p)
assert mask.count(1)+1 == 5761455
rows = ['x,sum,mertens']
lo = 1
parts = [0.5]
for j in range(71):
    x = mp.power(10,1+mp.mpf(j)/10)
    hi = (int(x)+1)//2
    parts.append(fsum(1/(2*i+1) for i in range(lo,hi) if mask[i]))
    lo = hi
    rows.append(f'{mp.nstr(x,24)},{fsum(parts):.14f},{mp.nstr(mp.log(mp.log(x))+M,18)}')
assert abs(fsum(parts)-3.174975229920524) < 1e-14
print('Sum',fsum(parts))
save('recip-data.csv','\n'.join(rows)+'\n')
