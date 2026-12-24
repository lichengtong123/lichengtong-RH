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
# Fungrim entry 5404ce，pi(10^k) 为已知输入。
counts = [4, 25, 168, 1229, 9592, 78498, 664579, 5761455, 50847534, 455052511, 4118054813, 37607912018, 346065536839, 3204941750802, 29844570422669, 279238341033925, 2623557157654233, 24739954287740860, 234057667276344607, 2220819602560918840, 21127269486018731928, 201467286689315906290]
rows = ['k,rLi,rxlog,abserr,relerr']
for k,count in enumerate(counts,1):
    x = 10**k
    li = mp.li(x,offset=True)
    with mp.workdps(80):
        check = mp.ei(mp.log(x))-mp.ei(mp.log(2))
        assert abs(li/check-1) < mp.mpf('1e-48')
    err = abs(li-count)
    assert abs(abs(1-count/li)-err/li)<mp.mpf('1e-47')
    vals = [count/li,count*mp.log(x)/x,err,err/li]
    rows.append(str(k)+','+','.join(mp.nstr(v,22) for v in vals))
print('k=22',rows[-1])
save('ratio-data.csv','\n'.join(rows)+'\n')
g = mp.zetazero(1).imag
rows = ['lx,half,hyp,envh,envy']
for j in range(3000):
    lx = 1+mp.mpf(7)*j/2999
    u = lx*mp.log(10)
    terms, envelopes = [], []
    for b in (mp.mpf('.5'),mp.mpf('.8')):
        rho = b+1j*g
        env = 2*mp.exp((b-1)*u)/abs(rho)
        value = env*mp.cos(g*u-mp.arg(rho))
        assert abs(value-2*mp.re(mp.exp((rho-1)*u)/rho))<mp.mpf('1e-45')
        terms.append(value)
        envelopes.append(env)
    rows.append(mp.nstr(lx,32)+','+','.join(mp.nstr(v,18) for v in terms+envelopes))
save('pair-data.csv','\n'.join(rows)+'\n')
