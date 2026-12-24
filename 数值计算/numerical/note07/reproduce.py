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


mp.mp.dps = 50
p = mp.pi
for n in range(1, 81):
    for theta in (p/3, p/n):
        direct = abs(sum(mp.exp(1j*k*theta) for k in range(n)))
        closed = abs(mp.sin(n*theta/2)/mp.sin(theta/2))
        assert abs(direct-closed) < mp.mpf('1e-44')

g = [mp.im(mp.zetazero(k)) for k in (1,2,3)]
diffs = [g[j]-g[i] for j in range(3) for i in range(j)]


def power(u):
    return abs(sum(mp.exp(1j*t*u) for t in g))**2


def mean(u):
    # sinc(x) = sin(x)/x，原点取连续极限。
    return 3+2*sum(mp.sinc(d*u) for d in diffs)


for u in [1,4,10]:
    assert abs(mp.quad(power,[0,u])/u-mean(u)) < mp.mpf('1e-40')
    print(u, mp.nstr(mean(u),15))
rows = ['u,modulus,mean']
for k in range(1001):
    u = mp.mpf(k)/100
    rows.append(','.join(mp.nstr(v,16) for v in (u,mp.sqrt(power(u)),mean(u))))
save('oscillation.csv','\n'.join(rows)+'\n')
