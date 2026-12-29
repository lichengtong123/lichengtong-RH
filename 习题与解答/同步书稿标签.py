"""用同一份中文书稿 aux 核对五册标签，指定 --write 才写入。"""
import argparse
import re
from pathlib import Path

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("aux", type=Path, nargs="?",
                    default=root.parent / "书稿/素数计数与黎曼猜想-预印本.aux")
parser.add_argument("--write", action="store_true", help="同步五册的书稿标签.aux")
args = parser.parse_args()
books = sorted(root.glob("第*部分-*/*.tex"))
if len(books) != 5 or len({p.parent for p in books}) != 5:
    parser.error("请确认五册习题主文件齐全。")
lines = [s for s in args.aux.read_text(encoding="utf-8").splitlines()
         if s.startswith(r"\newlabel{")]
target = "\n".join(lines) + "\n"
pattern = re.compile(r"^\\newlabel\{([^}]+)\}\{\{([^}]*)", re.M)
numbers = dict(pattern.findall(target))
refs = {p: set(re.findall(r"\\bref\{([^}]+)\}", p.read_text(encoding="utf-8")))
        for p in books}
missing = set().union(*refs.values()) - numbers.keys()
if missing or not numbers:
    parser.error("书稿标签不完整，请先编译正文。缺少 " + ", ".join(sorted(missing)))
stale = []
for p, keys in refs.items():
    out = p.with_name("书稿标签.aux")
    old = out.read_text(encoding="utf-8") if out.exists() else ""
    previous = dict(pattern.findall(old))
    changed = sorted(k for k in keys if previous.get(k) != numbers[k])
    print(f"{p.parent.name[:4]}核对 {len(keys)} 个引用键，编号差异 {len(changed)} 个")
    for k in changed:
        print(f"  {k}  {previous.get(k)} → {numbers[k]}")
    if old != target:
        stale.append(out)
if args.write:
    for out in stale:
        out.write_text(target, encoding="utf-8")
    print(f"已更新 {len(stale)} 册，请重新编译相应习题。")
elif stale:
    for out in stale:
        print(f"{out.parent.name} 的标签副本需要更新。")
    raise SystemExit(1)
else:
    print(f"五册均与正文的 {len(numbers)} 个标签一致。")
