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

from flint import acb, ctx
import mpmath as mp

if not __debug__:
    raise RuntimeError('核对数值时请勿使用 -O')
mp.mp.dps = 35
ctx.prec = 160


def horizontal(w):
    """沿水平线积分的分支。输入避开正实轴。"""
    return -mp.e1(-w)


def branches(rho, x):
    w = rho*mp.log(x)
    folded = mp.log(mp.exp(w))
    return horizontal(w), horizontal(folded), mp.ei(w)


L = mp.log(2)
li2 = mp.li(2)
series = mp.euler + mp.log(L) + mp.fsum(L**j/(j*mp.factorial(j)) for j in range(1, 42))
assert abs(series-li2) < 1e-32
mu = mp.findroot(mp.li, (1.4, 1.5))
h = mp.quad(lambda u: 1/(mp.expm1(2*u)*u), [L, 1, mp.inf])
limit = li2-L+h-mp.mpf('.5')
constants = ['name,value']
for name, value in [('li2',li2), ('Soldner',mu), ('h2',h), ('C',-L),
                    ('Ca',li2-L), ('Cb',mp.mpf('.5')-h), ('S_limit',limit)]:
    constants.append(name+','+mp.nstr(value, 23))
for s in (2, 3):
    I = s*mp.quad(lambda u: mp.ei(u)*mp.exp(-s*u), [0, 1, mp.inf])
    assert abs(I+mp.log(s-1)) < 1e-28
save('constants.csv', constants)

# 以高精度球的中点作数值输入，输出本身不是区间证书。
zeros = [mp.mpc('.5', r.imag.mid().str(38, radius=False))
         for r in acb.zeta_zeros(1, 1500)]
rows = ['N,S']
S = mp.mpf(0)
for n, rho in enumerate(zeros, 1):
    S += 2*horizontal(rho*L).real
    if n <= 200 or n % 3 == 0:
        rows.append(f'{n},{round(float(S),7)}')
save('sum-li2rho.csv', rows)

rho = zeros[0]
rows = ['x,k,A_re,A_im,B_re,B_im,C_re,C_im,mean']
for x in map(mp.mpf, ['3','10','20.5','100']):
    a,b,c = branches(rho,x)
    assert abs(c-a-mp.pi*1j) < 1e-30
    k = int(mp.nint(rho.imag*mp.log(x)/(2*mp.pi)))
    assert abs(b-horizontal(rho*mp.log(x)-2j*k*mp.pi)) < 1e-30
    mean = 2/mp.pi*mp.quad(lambda t: horizontal(mp.log(x)/2+1j*t).real, [0,mp.pi])
    rows.append(f'{x},{k},'+','.join(mp.nstr(v,14) for v in
                [a.real,a.imag,b.real,b.imag,c.real,c.imag,mean]))
save('branches.csv',rows)

A = B = mp.mpf(0)
rows = ['N,A,B']
for n,r in enumerate(zeros[:200],1):
    a,b,_ = branches(r,10)
    A += 2*a.real
    B += 2*b.real
    if n in (10,50,100,200):
        rows.append(f'{n},{float(A):.9f},{float(B):.9f}')
save('partial10.csv',rows)

# 图 2 在割线处只断开 B，A 在这些位置仍有定义。
lo, hi = mp.mpf('1.05'), mp.mpf(12)
grid = [lo*(hi/lo)**(mp.mpf(i)/700) for i in range(701)]
cuts = [mp.exp(k*mp.pi/rho.imag) for k in range(1, int(rho.imag*mp.log(hi)/mp.pi)+1)]
grid += [x*(1+eps) for x in cuts for eps in (-mp.mpf('1e-7'),0,mp.mpf('1e-7'))]
rows = ['x,ReEi,ImEi,Reli,Imli']
for x in sorted(grid):
    a = horizontal(rho*mp.log(x))
    line = f'{float(x):.10f},{float(a.real):.6f},{float(a.imag):.6f},'
    if x in cuts:
        rows.append(line+'nan,nan')
    else:
        b = horizontal(mp.log(mp.exp(rho*mp.log(x))))
        rows.append(line+f'{float(b.real):.6f},{float(b.imag):.6f}')
save('branch-data.csv',rows)

assert len(cuts) == 11
rows = ['k,x,imaginary_jump']
for k,x in enumerate(cuts,1):
    jump = -2*horizontal(mp.log(x)/2+mp.pi*1j).imag if k%2 else -2*mp.pi
    rows.append(f'{k},{float(x):.10f},{float(jump):.9f}')
save('jumps.csv',rows)
