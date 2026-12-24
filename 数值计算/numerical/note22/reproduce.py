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


def xi(t):
    s = mp.mpf('.5')+1j*t
    return mp.re(s*(s-1)*mp.pi**(-s/2)*mp.gamma(s/2)*mp.zeta(s)/2)


def phi(u):
    a = mp.pi*mp.exp(2*u)
    return mp.exp(u/2)*sum(a*n*n*(2*a*n*n-3)*mp.exp(-a*n*n) for n in range(1,9))


def integral(f):
    return 4*mp.quad(lambda u:phi(u)*f(u),[0,.5,1,2,3])


a = []
for k in range(4):
    v = integral(lambda u:u**(2*k))/mp.factorial(2*k)
    assert abs(v-(-1)**k*mp.diff(xi,0,2*k)/mp.factorial(2*k)) < mp.mpf('1e-40')
    a.append(v)
    print('a',k,mp.nstr(v,18))
gap = a[1]**2-2*a[0]*a[2]
assert gap > 0
print('Jensen gap',mp.nstr(gap,15))
zeros = [mp.zetazero(j).imag for j in range(1,11)]
for t in [0,5,zeros[0]]:
    y = integral(lambda u:mp.cos(t*u))
    assert abs(y-xi(t))<mp.mpf('1e-40')
    print('Xi',mp.nstr(t,12),mp.nstr(y,16))
rows = ['t,Z']
for j in range(201):
    t = mp.mpf(j)/4
    z = mp.siegelz(t)
    factor = -(t*t+mp.mpf('.25'))*mp.pi**(-mp.mpf('.25'))*abs(mp.gamma(mp.mpf('.25')+1j*t/2))/2
    assert abs(xi(t)-factor*z)<mp.mpf('1e-41')
    rows.append(f'{t},{mp.nstr(z,16)}')
save('hardy.csv','\n'.join(rows)+'\n')
assert all(abs(mp.siegelz(t))<mp.mpf('1e-40') for t in zeros)
save('zeros.csv','t,Z\n'+''.join(f'{mp.nstr(t,18)},0\n' for t in zeros))
