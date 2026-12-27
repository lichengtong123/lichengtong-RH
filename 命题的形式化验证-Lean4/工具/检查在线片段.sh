#!/bin/bash
# 用本目录固定版本的 Lean 与 Mathlib 逐个检查 工具/在线片段/*.lean（只 import Mathlib 的自足片段）。
# 通过的写入 工具/在线片段/通过.txt（名称 内容摘要）；生成脚本只为摘要相符的条目显示"在线运行"按钮。
# 用法：在 命题的形式化验证-Lean4 目录下运行 bash 工具/检查在线片段.sh，再运行 python3 工具/生成形式化谱系图.py
cd "$(dirname "$0")/.." || exit 1
out=工具/在线片段/通过.txt
tmp=$(mktemp)
log=$(mktemp)
ok=0; bad=0
touch "$out"
for f in 工具/在线片段/*.lean; do
  n=$(basename "$f" .lean)
  h=$(shasum "$f" | cut -c1-12)
  if grep -qx "$n $h" "$out"; then              # 内容未变、已检查通过的跳过
    echo "$n $h" >> "$tmp"; echo "· ${n}（未变）"; ok=$((ok+1)); continue
  fi
  if lake env lean "$f" > "$log" 2>&1; then
    echo "$n $h" >> "$tmp"; echo "✓ $n"; ok=$((ok+1))
  else
    echo "✗ $n"; grep -m3 "error" "$log" | cut -c1-200; bad=$((bad+1))
  fi
done
sort "$tmp" > "$out"; rm -f "$tmp" "$log"
echo "通过 $ok 个，未通过 $bad 个；结果写入 $out"
