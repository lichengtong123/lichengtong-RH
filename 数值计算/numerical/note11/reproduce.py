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


mp.mp.dps = 60


def weight(y):
    return mp.exp(1-1/(1-y*y)) if y<1 else mp.mpf(0)


def smooth(n):
    return mp.fsum(k*weight(mp.mpf(k)/n) for k in range(1,n))


C = mp.quad(lambda y:y*weight(y),[0,1])
assert abs(C-(1-mp.e*mp.e1(1))/2) < mp.mpf('1e-50')
print('C',mp.nstr(C,20))
curve = ['x,w']
weights = ['n,hard,smooth']
for j in range(301):
    x = mp.mpf(j)/10
    y = x*weight(x/20)
    curve.append(f'{x},{mp.nstr(y,14)}')
    if j%10 == 0 and 0<j<=200:
        weights.append(f'{int(x)},{int(x)},{mp.nstr(y,14)}')
save('eta-curve.csv','\n'.join(curve)+'\n')
save('weights-data.csv','\n'.join(weights)+'\n')
rows = ['N,smooth,S']
for n in range(4,81,2):
    value = smooth(n)
    rows.append(f'{n},{mp.nstr(value-C*n*n,16)},{mp.nstr(value,16)}')
assert abs(value-C*n*n+mp.mpf(1)/12) < mp.mpf('2e-6')
save('constant-data.csv','\n'.join(rows)+'\n')
table = []
for n in (10,30,100,300,1000):
    rem = smooth(n)-C*n*n
    scaled = (rem+mp.mpf(1)/12)*n*n
    print(n, mp.nstr(rem,17),mp.nstr(scaled,17))
    table.append('%d & $%.12f$ & $%.12f$' % (n, float(rem),float(scaled))+r' \\')
assert abs(scaled+mp.mpf(1)/120) < mp.mpf('3e-9')
save('scaled.tex','\n'.join(table)+'\n')
err = mp.fsum(weight(mp.mpf(k)/100) for k in range(1,100))-100*mp.quad(weight,[0,1])+mp.mpf('.5')
assert abs(err)<mp.mpf('3e-11')
print('Constant sequence error',mp.nstr(err,12))
