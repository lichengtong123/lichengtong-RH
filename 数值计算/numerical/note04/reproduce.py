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


mp.mp.dps = 70
t = mp.pi/mp.log(2)
s = 1+1j*t
center = mp.zeta(s)
rows = ['N,x,y,u,v,error']
total = 0
for n in range(1, 2049):
    total += mp.power(n, -s)
    phase = mp.power(n, 1-s)
    corrected = total-phase/(1-s)
    err = abs(corrected-center)
    assert err <= abs(s)/n
    if n & (n-1) == 0:
        assert abs(phase-(-1)**(n.bit_length()-1)) < mp.mpf('1e-60')
        # 用 Hurwitz zeta 独立核对有限和。
        assert abs(total-(center-mp.zeta(s,n+1))) < mp.mpf('1e-60')
        print(n, mp.nstr(total, 10), mp.nstr(err, 9))
    if n >= 16:
        row = [total.real,total.imag,corrected.real,corrected.imag,err]
        rows.append(str(n)+','+','.join(mp.nstr(v,18) for v in row))
save('trajectory.csv', '\n'.join(rows)+'\n')
save('circle.tex', ''.join('\\newcommand{\\'+k+'}{'+mp.nstr(v,14)+'}\n'
     for k,v in [('zReal',center.real),('zImag',center.imag),('zRadius',1/t)]))
