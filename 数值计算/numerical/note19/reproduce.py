"""第 19 篇图 1。Python 3.9+，pip install mpmath。默认写入同目录的 data/。"""
import argparse
import math
from pathlib import Path

from mpmath import mp

# OEIS A006880, https://oeis.org/A006880 ，按 k=4,...,22 列出 pi(10**k)。
COUNTS = [
    1229, 9592, 78498, 664579, 5761455, 50847534, 455052511,
    4118054813, 37607912018, 346065536839, 3204941750802,
    29844570422669, 279238341033925, 2623557157654233,
    24739954287740860, 234057667276344607, 2220819602560918840,
    21127269486018731928, 201467286689315906290,
]


def sieve_counts(points):
    """只保存奇数，数组下标 j 对应 2j+1。逐段计数，避免对每个样点重新扫描。"""
    n = max(points)
    flags = bytearray(b'\x01') * ((n + 1) // 2)
    flags[0] = 0
    for p in range(3, math.isqrt(n) + 1, 2):
        if flags[p // 2]:
            first = p * p // 2
            flags[first::p] = bytes(1 + (len(flags) - first - 1) // p)
    result = {}
    left, count = 0, 1  # 包括素数 2，所有样点都大于 2
    for x in sorted(points):
        right = (x + 1) // 2
        count += flags.count(1, left, right)
        result[x] = count
        left = right
    return result


def generate():
    # 每十倍取 20 点。先取最近整数，再计算全部纵坐标。
    xs = [int(mp.nint(2657 * mp.power(10, mp.mpf(j) / 20))) for j in range(92)]
    powers = dict(zip((10**k for k in range(4, 23)), COUNTS))
    small = {x for x in powers if x <= 10**8}
    counts = sieve_counts(set(xs) | small)
    if any(counts[x] != powers[x] for x in small):
        raise ArithmeticError("筛法与 A006880 的重叠数据不符")

    def bound(x):
        return mp.sqrt(x) * mp.log(x) / (8 * mp.pi)

    def row(x, count):
        err = mp.li(x) - count  # Cauchy 主值，不减 li(2)
        if not 0 < err < bound(x):
            raise ArithmeticError(f"检查采样点 x={x} 的计数与误差")
        return x, err, bound(x), mp.sqrt(x) / mp.log(x)

    def csv(header, rows):
        lines = [header]
        for x, *values in rows:
            lines.append(','.join([str(x)] + [mp.nstr(v, 18) for v in values]))
        return ('\n'.join(lines) + '\n').encode('ascii')

    grid = [int(mp.nint(2657 * mp.power(mp.mpf(10)**22 / 2657, mp.mpf(j) / 199)))
            for j in range(200)]
    return {
        'dense-data.csv': csv('x,err,bound,scale', (row(x, counts[x]) for x in xs)),
        'oeis-data.csv': csv('x,err,bound,scale', (row(x, n) for x, n in powers.items())),
        'bound-data.csv': csv('x,bound', ((x, bound(x)) for x in grid)),
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=Path(__file__).resolve().parent / 'data')
    parser.add_argument('--check', action='store_true', help='只比对现有文件，不写入')
    args = parser.parse_args()
    if not args.check:
        args.out.mkdir(parents=True, exist_ok=True)
    with mp.workdps(60):
        for name, data in generate().items():
            path = args.out / name
            if args.check:
                if path.read_bytes().replace(b'\r\n', b'\n') != data:
                    raise SystemExit(f'数据不符：{path}')
            else:
                path.write_bytes(data)
            print(name, len(data.splitlines()) - 1, 'OK')
