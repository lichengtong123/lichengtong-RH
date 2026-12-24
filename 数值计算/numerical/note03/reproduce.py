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


mp.mp.dps = 80
rows = ['x,L,R']
audit = ['index,x,status,L,R']
errors = []
for i in range(1200):
    # 用有理数判断极点，避免舍入造成误判。
    a, b = -245*1199 + 495*i, 100*1199
    x = mp.mpf(a)/b
    key = mp.nstr(x, 55)
    if a <= 0 and (2*a) % b == 0:
        rows.append(f'{key},nan,nan')
        audit.append(f'{i},{key},pole,nan,nan')
        continue
    left = mp.gamma(x)*mp.gamma(x+mp.mpf('0.5'))
    right = mp.power(2, 1-2*x)*mp.sqrt(mp.pi)*mp.gamma(2*x)
    errors.append(abs(left-right)/abs(left))
    # 距极点不足 0.004 时只在绘图文件中断线。
    gap = min(abs(2*a+j*b) for j in range(5))*1000 < 8*b
    values = ','.join(mp.nstr(y, 45) for y in (left, right))
    audit.append(f'{i},{key},{"gap" if gap else "ok"},{values}')
    rows.append(key + ',' + ('nan,nan' if gap else values))
assert len(errors) == 1199 and max(errors) < mp.mpf('1e-60')
assert sum('nan' in r for r in rows) == 9
print('1199 non-poles, max relative difference', mp.nstr(max(errors), 6))
save('dup-data.csv', '\n'.join(rows)+'\n')
save('grid.csv', '\n'.join(audit)+'\n')
