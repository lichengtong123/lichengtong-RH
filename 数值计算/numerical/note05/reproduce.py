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


def calculate(dps):
    with mp.workdps(dps):
        t = mp.mpf('0.095')
        value = mp.quad(lambda u: mp.exp(-u) / (1 + t * u), [0, 1, 10, mp.inf])
        partial = mp.mpf(0)
        rows = []
        for n in range(1, 26):
            partial += (-1) ** (n - 1) * mp.factorial(n - 1) * t ** (n - 1)
            bound = mp.factorial(n) * t ** n
            integral = t ** n * mp.quad(
                lambda u: mp.exp(-u) * u ** n / (1 + t * u),
                [0, 1, n, 2 * n, mp.inf],
            )
            remainder = value - partial
            assert 0 < integral < bound
            assert (-1) ** n * remainder > 0
            assert mp.almosteq(abs(remainder), integral, rel_eps=mp.mpf('1e-60'))
            rows.append((n, bound, integral))
        return value, rows


def main():
    value, rows = calculate(80)
    reference, checked = calculate(120)
    with mp.workdps(80):
        assert abs(value - reference) < mp.mpf('1e-70')
        for first, second in zip(rows, checked):
            assert first[0] == second[0]
            assert all(abs(a - b) < mp.mpf('1e-70') for a, b in zip(first[1:], second[1:]))
    bound_min = min(rows, key=lambda r: r[1])
    error_min = min(rows, key=lambda r: r[2])
    assert bound_min[0] == 10 and error_min[0] == 11
    csv = ['N,bound,error']
    csv.extend(f'{n},{mp.nstr(bound, 18)},{mp.nstr(error, 18)}' for n, bound, error in rows)
    save('truncation-data.csv', '\n'.join(csv) + '\n')
    macros = {
        'trialF': mp.nstr(value, 16),
        'trialBoundN': str(bound_min[0]),
        'trialErrorN': str(error_min[0]),
        'trialBoundMin': mp.nstr(bound_min[1], 18),
        'trialErrorMin': mp.nstr(error_min[2], 18),
    }
    summary = '\n'.join('\\newcommand{\\' + key + '}{' + val + '}' for key, val in macros.items())
    save('truncation-summary.tex', summary + '\n')
    print(f'Validated 25 rows at 80/120 digits. Minimum bound N={bound_min[0]}; error N={error_min[0]}.')


def comparison(dps):
    with mp.workdps(dps):
        a, b = mp.log(2), mp.log(10**6)
        li = mp.ei(b)
        target = mp.quad(lambda u: mp.exp(u)/u, [a, b])
        assert abs(li-mp.ei(a)-target) < mp.mpf('1e-65')
        partial = constant = 0
        rows = []
        for n in range(1, 26):
            fac = mp.factorial(n-1)
            partial += 10**6*fac/b**n
            constant += 2*fac/a**n
            if 11 <= n <= 14:
                integral = n*fac*mp.quad(lambda u: mp.exp(u)/u**(n+1), [a, 1, 3, b])
                assert abs(integral-constant-(target-partial)) < mp.mpf('1e-55')
            rows.append((n,partial-li,partial-target,constant))
        for j,expected in [(1,13),(2,12)]:
            assert min(rows,key=lambda r:abs(r[j]))[0] == expected
        return rows


if __name__ == '__main__':
    main()
    mp.mp.dps = 80
    rows = comparison(80)
    for a,b in zip(rows,comparison(120)):
        assert all(abs(x-y) < mp.mpf('1e-45') for x,y in zip(a,b))
    save('comparison.csv', 'N,S_minus_li,S_minus_Li,C_N\n'+''.join(
        ','.join(mp.nstr(v,20) for v in row)+'\n' for row in rows))
    save('comparison.tex', ''.join(
        f'{n} & {float(a):.6f} & {float(b):.6f}'+r' \\'+'\n'
        for n,a,b,_ in rows[10:14]))
