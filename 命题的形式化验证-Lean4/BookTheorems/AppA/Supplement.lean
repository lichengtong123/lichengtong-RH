import BookTheorems.AppA.Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# 附录 A　Möbius 反演公式：补充证明（A′ 类）

定理 A.3.1（幂次族）在 mathlib 中没有现成形式，这里补写证明。
书中的两种形式（加权、不加权）都是下面一般形式的特例：
权重 w 完全积性（w(mn) = w(m)w(n)，w(1) = 1），
若 G(x) = ∑_k w(k) F(x^{1/k})，则 F(x) = ∑_n μ(n) w(n) G(x^{1/n})。
不加权形式取 w ≡ 1，加权形式取 w(k) = 1/k。
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace BookTheorems.AppA

/-- ν(x) = ⌊log₂ x⌋。 -/
noncomputable def nu (x : ℝ) : ℕ := ⌊Real.logb 2 x⌋₊

lemma one_le_rpow_one_div {y : ℝ} (hy : 1 ≤ y) (k : ℕ) : 1 ≤ y ^ (1 / (k : ℝ)) :=
  Real.one_le_rpow hy (by positivity)

/-- k > ν(y) 时 y^{1/k} < 2。 -/
lemma rpow_one_div_lt_two {y : ℝ} (hy : 1 ≤ y) {k : ℕ} (hk : nu y < k) : y ^ (1 / (k : ℝ)) < 2 := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have h1 : Real.logb 2 y < k := Nat.lt_of_floor_lt hk
  have hy0 : 0 < y := by linarith
  rw [Real.logb, div_lt_iff₀ (Real.log_pos one_lt_two)] at h1
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hy0 _) two_pos, Real.log_rpow hy0, one_div,
    inv_mul_lt_iff₀ hk0]
  exact h1

/-- n ≥ 1 时 ν(x^{1/n}) ≤ ν(x)。 -/
lemma nu_rpow_le {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) : nu (x ^ (1 / (n : ℝ))) ≤ nu x := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply Nat.floor_le_floor
  apply Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos (by linarith) _)
  calc x ^ (1 / (n : ℝ)) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by rw [div_le_one hn0]; exact_mod_cast hn)
    _ = x := Real.rpow_one x

/-- 求和上限可以放大到任意 N ≥ ν(y)：多出的项 F(y^{1/k}) 中 1 ≤ y^{1/k} < 2，都为 0。 -/
lemma sum_extend {F : ℝ → ℂ} (hF0 : ∀ y, 1 ≤ y → y < 2 → F y = 0) {y : ℝ} (hy : 1 ≤ y)
    {N : ℕ} (hN : nu y ≤ N) (c : ℕ → ℂ) :
    ∑ k ∈ Icc 1 N, c k * F (y ^ (1 / (k : ℝ))) = ∑ k ∈ Icc 1 (nu y), c k * F (y ^ (1 / (k : ℝ))) := by
  symm
  refine sum_subset (Icc_subset_Icc_right hN) fun k hk hk' => ?_
  have : nu y < k := by
    rw [mem_Icc] at hk hk'
    omega
  rw [hF0 _ (one_le_rpow_one_div hy k) (rpow_one_div_lt_two hy this), mul_zero]

/-- 定理 A.3.1（Möbius 反演，幂次族）的一般形式：设 F(y) = 0（1 ≤ y < 2），
w 完全积性且 w(1) = 1。若对一切 y ≥ 1，G(y) = ∑_{k=1}^{ν(y)} w(k) F(y^{1/k})，
则对一切 x ≥ 1，F(x) = ∑_{n=1}^{ν(x)} μ(n) w(n) G(x^{1/n})。

书中还假设 G(y) = 0（1 ≤ y < 2）；它由 G 的表达式自动成立，证明用不到，所以略去。 -/
theorem thm_A_3_1 {F G : ℝ → ℂ} (w : ℕ → ℂ) (hw : ∀ m n, w (m * n) = w m * w n)
    (hw1 : w 1 = 1) (hF0 : ∀ y, 1 ≤ y → y < 2 → F y = 0)
    (hG : ∀ y, 1 ≤ y → G y = ∑ k ∈ Icc 1 (nu y), w k * F (y ^ (1 / (k : ℝ))))
    {x : ℝ} (hx : 1 ≤ x) :
    F x = ∑ n ∈ Icc 1 (nu x), (μ n : ℂ) * w n * G (x ^ (1 / (n : ℝ))) := by
  set M := nu x with hM
  -- 第一步：把 G(x^{1/n}) 展开，求和上限统一取 M = ν(x)
  have step1 : ∀ n ∈ Icc 1 M, G (x ^ (1 / (n : ℝ)))
      = ∑ k ∈ Icc 1 M, w k * F (x ^ (1 / ((n * k : ℕ) : ℝ))) := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hy : 1 ≤ x ^ (1 / (n : ℝ)) := one_le_rpow_one_div hx n
    rw [hG _ hy, ← sum_extend hF0 hy (nu_rpow_le hx hn1) w]
    refine sum_congr rfl fun k _ => ?_
    rw [← Real.rpow_mul (by linarith),
      show (1 / (n : ℝ)) * (1 / (k : ℝ)) = 1 / ((n * k : ℕ) : ℝ) by push_cast; ring]
  -- 第二步：写成 (n, k) 上的二重和
  have step2 : ∑ n ∈ Icc 1 M, (μ n : ℂ) * w n * G (x ^ (1 / (n : ℝ)))
      = ∑ p ∈ Icc 1 M ×ˢ Icc 1 M,
          (μ p.1 : ℂ) * w (p.1 * p.2) * F (x ^ (1 / ((p.1 * p.2 : ℕ) : ℝ))) := by
    rw [sum_product]
    refine sum_congr rfl fun n hn => ?_
    rw [step1 n hn, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [hw]
    ring
  -- 第三步：nk > M 的项为 0，只保留 nk ≤ M 的项
  have step3 : ∑ p ∈ Icc 1 M ×ˢ Icc 1 M,
        (μ p.1 : ℂ) * w (p.1 * p.2) * F (x ^ (1 / ((p.1 * p.2 : ℕ) : ℝ)))
      = ∑ p ∈ (Icc 1 M ×ˢ Icc 1 M).filter (fun p => p.1 * p.2 ≤ M),
          (μ p.1 : ℂ) * w (p.1 * p.2) * F (x ^ (1 / ((p.1 * p.2 : ℕ) : ℝ))) := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with hle
    · rfl
    · have hlt : nu x < p.1 * p.2 := by omega
      rw [hF0 _ (one_le_rpow_one_div hx _) (rpow_one_div_lt_two hx hlt), mul_zero]
  -- 第四步：按 m = nk 分组；每组恰是 m 的因子对
  have step4 : ∀ j ∈ Icc 1 M,
      ∑ p ∈ ((Icc 1 M ×ˢ Icc 1 M).filter (fun p => p.1 * p.2 ≤ M)).filter
          (fun p => p.1 * p.2 = j),
        (μ p.1 : ℂ) * w (p.1 * p.2) * F (x ^ (1 / ((p.1 * p.2 : ℕ) : ℝ)))
      = (if j = 1 then 1 else 0) * (w j * F (x ^ (1 / (j : ℝ)))) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hjM : j ≤ M := (mem_Icc.mp hj).2
    have hfib : ((Icc 1 M ×ˢ Icc 1 M).filter (fun p => p.1 * p.2 ≤ M)).filter
        (fun p => p.1 * p.2 = j) = Nat.divisorsAntidiagonal j := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
      constructor
      · rintro ⟨_, hab⟩
        exact ⟨hab, by omega⟩
      · rintro ⟨hab, _⟩
        have ha : a ∣ j := ⟨b, hab.symm⟩
        have hb : b ∣ j := ⟨a, by rw [← hab, mul_comm]⟩
        have ha' := Nat.le_of_dvd (by omega) ha
        have hb' := Nat.le_of_dvd (by omega) hb
        have ha0 := Nat.pos_of_dvd_of_pos ha (by omega)
        have hb0 := Nat.pos_of_dvd_of_pos hb (by omega)
        exact ⟨⟨⟨⟨ha0, by omega⟩, hb0, by omega⟩, by rw [hab]; exact hjM⟩, hab⟩
    rw [hfib]
    have hterm : ∀ p ∈ Nat.divisorsAntidiagonal j,
        (μ p.1 : ℂ) * w (p.1 * p.2) * F (x ^ (1 / ((p.1 * p.2 : ℕ) : ℝ)))
          = (μ p.1 : ℂ) * (w j * F (x ^ (1 / (j : ℝ)))) := by
      intro p hp
      rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
      ring
    rw [sum_congr rfl hterm, ← sum_mul,
      Nat.sum_divisorsAntidiagonal (fun a _ => (μ a : ℂ))]
    have h := congrArg (Int.cast : ℤ → ℂ) (lem_A_1_1 j)
    push_cast at h
    rw [h]
  -- 第五步：只剩 m = 1 一项，即 F(x)
  rw [step2, step3, ← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)
    (t := Icc 1 M) (fun p hp => ?_), sum_congr rfl step4]
  · rw [sum_eq_single 1 (fun b _ hb => by simp [hb]) (fun h1 => ?_)]
    · simp [hw1]
    · have hM0 : nu x < 1 := by rw [mem_Icc] at h1; omega
      rw [hF0 _ (one_le_rpow_one_div hx 1) (rpow_one_div_lt_two hx hM0), mul_zero, mul_zero]
  · rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hp
    exact mem_Icc.mpr ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩

/-- 定理 A.3.1（不加权形式）：若 G(x) = ∑_{k=1}^{ν(x)} F(x^{1/k})，则 F(x) = ∑_{n=1}^{ν(x)} μ(n) G(x^{1/n})。 -/
theorem thm_A_3_1_unweighted {F G : ℝ → ℂ} (hF0 : ∀ y, 1 ≤ y → y < 2 → F y = 0)
    (hG : ∀ y, 1 ≤ y → G y = ∑ k ∈ Icc 1 (nu y), F (y ^ (1 / (k : ℝ))))
    {x : ℝ} (hx : 1 ≤ x) :
    F x = ∑ n ∈ Icc 1 (nu x), (μ n : ℂ) * G (x ^ (1 / (n : ℝ))) := by
  simpa using thm_A_3_1 (fun _ => 1) (by simp) rfl hF0 (by simpa using hG) hx

/-- 定理 A.3.1（加权形式）：若 G(x) = ∑_{k=1}^{ν(x)} (1/k) F(x^{1/k})，
则 F(x) = ∑_{n=1}^{ν(x)} (μ(n)/n) G(x^{1/n})。 -/
theorem thm_A_3_1_weighted {F G : ℝ → ℂ} (hF0 : ∀ y, 1 ≤ y → y < 2 → F y = 0)
    (hG : ∀ y, 1 ≤ y → G y = ∑ k ∈ Icc 1 (nu y), 1 / (k : ℂ) * F (y ^ (1 / (k : ℝ))))
    {x : ℝ} (hx : 1 ≤ x) :
    F x = ∑ n ∈ Icc 1 (nu x), (μ n : ℂ) / n * G (x ^ (1 / (n : ℝ))) := by
  rw [thm_A_3_1 (fun k => 1 / (k : ℂ))
    (fun m n => by push_cast; rw [one_div_mul_one_div]) (by simp) hF0 hG hx]
  refine sum_congr rfl fun n _ => ?_
  ring

end BookTheorems.AppA
