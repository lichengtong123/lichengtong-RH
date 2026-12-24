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


def threshold(c):
    return (4*c+1)/(2*(2*mp.sqrt(c)-mp.sqrt(1+2*c*c))**2)


c0 = mp.findroot(lambda c: mp.sqrt(1/c+2*c)-(4*c*c+2*c-2), (.7,.8))
assert abs(mp.diff(threshold,c0)) < mp.mpf('1e-42')
assert abs(2*threshold(c0)-mp.mpf('53.1390720')) < mp.mpf('5e-8')
delta = 1/threshold(1)
x0 = delta*mp.sqrt(3)/(2-mp.sqrt(3))
assert abs(3/x0-4/(x0+delta)+mp.mpf('2.5')) < mp.mpf('1e-44')
print('c, R2, R341, delta, x*',*[mp.nstr(v,16) for v in (c0,threshold(c0),threshold(1),delta,x0)])
rows = ['c,R']
for j in range(601):
    c = mp.mpf('.45')+mp.mpf(j)/1000
    rows.append(f'{c},{mp.nstr(threshold(c),18)}')
save('optimization.csv','\n'.join(rows)+'\n')
# V_n 取自 Tan 表及定理，此处只计算门槛。
for n,v in enumerate('53.1390720 36.9199911 34.8992259 34.8992259 34.8992259 34.6494874 34.5399155'.split(),2):
    print(n,mp.mpf(v)/2)
g = mp.zetazero(1).imag
bound = 2/mp.log(g)
print('first zero bound',mp.nstr(bound,17))
rows = ['t,first,published,preprint,C8,classic']
for j in range(241):
    logt = mp.log(g)+(12*mp.log(10)-mp.log(g))*j/240
    widths = [1/(r*logt) for r in (bound,mp.mpf('5.558691'),mp.mpf('4.896'),
                                   mp.mpf('34.5399155')/2,threshold(1))]
    rows.append(','.join(mp.nstr(v,16) for v in [mp.exp(logt)]+widths))
save('width.csv','\n'.join(rows)+'\n')
