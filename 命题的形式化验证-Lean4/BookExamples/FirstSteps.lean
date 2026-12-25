import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

-- 第一次运行。把光标放在 by 后面观察目标，再放在 norm_num 之后。
-- 试把 5 改为 6，观察错误，然后改回来。
example : 2 + 3 = 5 := by
  norm_num

-- a、b 是任意实数。把等式两边展开，比较同类项。
-- 试将左边改成 (a - b)^2，右边哪一项的符号也要改？
example (a b : ℝ) : (a + b)^2 = a^2 + 2*a*b + b^2 := by
  ring
