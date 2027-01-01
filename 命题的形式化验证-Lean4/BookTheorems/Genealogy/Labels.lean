import BookTheorems.Genealogy.Objects
import BookTheorems.Ch02.Supplement
import BookTheorems.Ch05.Mathlib
import BookTheorems.Ch05.Supplement
import BookTheorems.Ch07.Supplement
import BookTheorems.Ch09.Supplement
import BookTheorems.Ch10.Supplement
import BookExamples.S4b_CriticalStrip
import BookTheorems.AppA.Supplement
import Mathlib.NumberTheory.PrimeCounting
import BookTheorems.Ch04.Mathlib
import BookTheorems.Ch04.Supplement
import BookTheorems.Ch09.Mathlib
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Complex.Convex

/-!
# 谱系图的关系（标注 L1–L34）

谱系图上每个标注对应一条关系。这里把已经形式化的标注写成定理，名字以标注号开头，
陈述尽量与谱系图上的公式一致；证明直接调用各章的定理（地基在 `BookTheorems/ChXX/` 与附录目录）。
各标注的状态（已验证、部分、未验证及原因）见同目录的 `Status.md`。
-/

open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory

namespace BookTheorems.Genealogy

/-- L6　由 θ 表出 ψ：ψ(x) = Σ_{k ≥ 1} θ(x^{1/k})。

k > log₂ x 时 x^{1/k} < 2，θ(x^{1/k}) = 0，所以和式只到 ⌊log₂ x⌋。（第 2 章） -/
theorem L06_psi_eq_sum_theta {x : ℝ} (hx : 1 ≤ x) :
    psi x = ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊, theta (x ^ ((1 : ℝ) / k)) :=
  BookTheorems.Ch02.thm_2_psi_eq_sum_theta hx

/-- L9　ψ 的定义：ψ(x) = Σ_{n ≤ x} Λ(n)。 -/
theorem L09_psi_def (x : ℝ) : psi x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Lam n := rfl

/-- L12　1/ζ 的 Dirichlet 级数：Σ μ(n) n^{−s} = 1/ζ(s)（Re s > 1）。（定理 5.8.1） -/
theorem L12_inv_zeta {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (mu n : ℂ) / (n : ℂ) ^ s = (riemannZeta s)⁻¹ :=
  BookTheorems.Ch05.thm_5_8_1 hs

/-- L13　由 J 表出 ψ：ψ(x) = ∫_{2⁻}^{x} log t dJ(t)（附录 B 的阶梯 Stieltjes 积分）。 -/
theorem L13_psi_eq_stieltjes_J (x : ℝ) :
    psi x = BookTheorems.Ch02.stieltjesStep (fun t => Real.log t) (fun n => Λ n / Real.log n) x :=
  BookTheorems.Ch02.thm_2_psi_eq_stieltjes_J x

/-- L14　由 ψ 表出 J：J(x) = ∫_{2⁻}^{x} dψ(t)/log t（附录 B 的阶梯 Stieltjes 积分）。 -/
theorem L14_J_eq_stieltjes_psi (x : ℝ) :
    J x = BookTheorems.Ch02.stieltjesStep (fun t => 1 / Real.log t) (fun n => Λ n) x :=
  BookTheorems.Ch02.thm_2_J_eq_stieltjes_psi x

/-- L17　−ζ′/ζ 的 Dirichlet 级数：Σ Λ(n) n^{−s} = −ζ′(s)/ζ(s)（Re s > 1）。（定理 5.8.3） -/
theorem L17_neg_logDeriv_zeta {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (Lam n : ℂ) / (n : ℂ) ^ s = -deriv riemannZeta s / riemannZeta s :=
  BookTheorems.Ch05.thm_5_8_3_vonMangoldt hs

/-- L20　ξ 的定义：ξ(s) = ½ s(s − 1) π^{−s/2} Γ(s/2) ζ(s)（在 s = 1, 0, −2, −4, … 处按可去延拓），
ξ 是整函数，且 ξ(s) = ξ(1 − s)。（命题 10.2.2、10.2.3） -/
theorem L20_xi (s : ℂ) :
    ((s ≠ 1 ∧ ∀ n : ℕ, s ≠ -(2 * n)) →
      xi s = 1 / 2 * s * (s - 1) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)
        * riemannZeta s) ∧
      Differentiable ℂ xi ∧ xi s = xi (1 - s) :=
  ⟨fun h => BookTheorems.Ch10.xi_eq_book h.1 h.2, BookTheorems.Ch10.prop_10_2_2,
    BookTheorems.Ch10.prop_10_2_3 s⟩

/-- L26　非平凡零点在开临界带内：ζ(ρ) = 0 且 ρ 不是平凡零点 −2, −4, … 时 0 < Re ρ < 1。
（推论 9.6.3；其中用到 ζ(1 + it) ≠ 0，即定理 9.6.2） -/
theorem L26_zeros_in_critical_strip {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (hnt : ¬∃ n : ℕ, ρ = -2 * (n + 1)) : 0 < ρ.re ∧ ρ.re < 1 :=
  BookTheorems.Ch09.cor_9_6_3 hz hnt

/-- L28　RH 的内容：临界带内的零点实部都等于 ½。它与 mathlib 的陈述 `RiemannHypothesis` 等价。
本书主线不以 RH 为前提；这里只核对陈述，不证明 RH。 -/
theorem L28_RH_statement :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 :=
  BookExamples.CriticalStrip.riemannHypothesis_iff_book

/-- L31　Γ 的递推延拓：Γ(s) = Γ(s + n)/[s(s + 1)⋯(s + n − 1)]（s 不是极点 0, −1, −2, …）。
（推论 7.4.2） -/
theorem L31_Gamma_shift (s : ℂ) (hs : ∀ m : ℕ, s ≠ -m) (n : ℕ) :
    Complex.Gamma s = Complex.Gamma (s + n) / ∏ k ∈ Finset.range n, (s + k) := by
  have hP : ∏ k ∈ Finset.range n, (s + k) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _ hk
    exact hs k (by linear_combination hk)
  rw [BookTheorems.Ch07.cor_7_4_2 s hs n, mul_div_cancel_left₀ _ hP]

/-! ### 左上角：π、θ、ψ、J、μ、Λ 之间的关系 -/

/-- 区间 (0, N] 中的素数个数就是 π(N)。 -/
lemma card_primes_Ioc (N : ℕ) : ((Finset.Ioc 0 N).filter Nat.Prime).card = Nat.primeCounting N := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.primesLE, Nat.primesBelow, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩

/-- J(x) 只在素数幂处有贡献。 -/
lemma J_eq_sum_primePow (x : ℝ) :
    J x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with IsPrimePow n, Λ n / Real.log n := by
  show BookTheorems.Ch02.J x = _
  rw [BookTheorems.Ch02.J, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs with h
  · rfl
  · simp [ArithmeticFunction.vonMangoldt_apply, h]

/-- L3　由 π 表出 J：J(x) = Σ_{k ≥ 1} (1/k) π(x^{1/k})。

p^k ≤ x 当且仅当 p ≤ x^{1/k}；把素数幂按指数 k 分组，每组贡献 (1/k) π(x^{1/k})。
k > log₂ x 时 π(x^{1/k}) = 0，所以和式只到 ⌊log₂ x⌋。 -/
theorem L03_J_eq_sum_pi {x : ℝ} (hx : 0 ≤ x) :
    J x = ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊, 1 / (k : ℝ) * primePi (x ^ ((1 : ℝ) / k)) := by
  rw [J_eq_sum_primePow, Chebyshev.sum_PrimePow_eq_sum_sum _ hx, Real.logb]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1
    omega
  rw [Finset.sum_congr rfl fun p hp => BookTheorems.Ch02.J_jump (Finset.mem_filter.mp hp).2 hk0,
    Finset.sum_const, nsmul_eq_mul, card_primes_Ioc]
  exact mul_comm _ _

/-- L2　由 J 回到 π：π(x) = Σ_{n ≥ 1} (μ(n)/n) J(x^{1/n})（x ≥ 1，有限和）。

由 L3 与 Möbius 反演（幂次族，加权形式，定理 A.3.1）得到。 -/
theorem L02_pi_eq_sum_mobius_J {x : ℝ} (hx : 1 ≤ x) :
    primePi x = ∑ n ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊, (mu n : ℝ) / n * J (x ^ ((1 : ℝ) / n)) := by
  -- 【导读】思路与附录 A 相同：L3 给出 J(x) = Σ (1/k) π(x^{1/k})，再用 Möbius 反演把它"倒过来"。
  -- 第一步：y < 2 时 π(y) = 0。这是反演定理的起点条件，保证各个和式都只有有限项。
  have hF0 : ∀ y : ℝ, 1 ≤ y → y < 2 → ((primePi y : ℝ) : ℂ) = 0 := by
    intro y h1 h2
    have hfl : ⌊y⌋₊ = 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by exact_mod_cast h1, by push_cast; linarith⟩
    simp [primePi, hfl]
  -- 第二步：把 L3 写成反演定理要求的形式（取复数值，求和上界 ν(y) = ⌊log₂ y⌋）。
  have hG : ∀ y : ℝ, 1 ≤ y → ((J y : ℝ) : ℂ) = ∑ k ∈ Finset.Icc 1 (BookTheorems.AppA.nu y),
      1 / (k : ℂ) * ((primePi (y ^ (1 / (k : ℝ))) : ℝ) : ℂ) := by
    intro y hy
    rw [show BookTheorems.AppA.nu y = ⌊Real.logb 2 y⌋₊ from rfl, L03_J_eq_sum_pi (by linarith),
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  -- 第三步：代入定理 A.3.1（加权形式）：由 G(y) = Σ (1/k) F(y^{1/k}) 得 F(y) = Σ (μ(n)/n) G(y^{1/n})。
  -- 最后 exact_mod_cast 把复数等式转回实数等式。
  have h := BookTheorems.AppA.thm_A_3_1_weighted (F := fun y => ((primePi y : ℝ) : ℂ))
    (G := fun y => ((J y : ℝ) : ℂ)) hF0 hG hx
  exact_mod_cast h

/-- L7　由 ψ 表出 θ：θ(x) = Σ_{n ≥ 1} μ(n) ψ(x^{1/n})（x ≥ 1，有限和）。

由 L6 与 Möbius 反演（幂次族，不加权形式，定理 A.3.1）得到。 -/
theorem L07_theta_eq_sum_mobius_psi {x : ℝ} (hx : 1 ≤ x) :
    theta x = ∑ n ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊, (mu n : ℝ) * psi (x ^ ((1 : ℝ) / n)) := by
  have hF0 : ∀ y : ℝ, 1 ≤ y → y < 2 → ((theta y : ℝ) : ℂ) = 0 := by
    intro y _ h2
    rw [show theta y = Chebyshev.theta y from rfl, Chebyshev.theta_eq_zero_of_lt_two h2,
      Complex.ofReal_zero]
  have hG : ∀ y : ℝ, 1 ≤ y → ((psi y : ℝ) : ℂ) = ∑ k ∈ Finset.Icc 1 (BookTheorems.AppA.nu y),
      ((theta (y ^ (1 / (k : ℝ))) : ℝ) : ℂ) := by
    intro y hy
    rw [show BookTheorems.AppA.nu y = ⌊Real.logb 2 y⌋₊ from rfl, L06_psi_eq_sum_theta hy,
      Complex.ofReal_sum]
  have h := BookTheorems.AppA.thm_A_3_1_unweighted (F := fun y => ((theta y : ℝ) : ℂ))
    (G := fun y => ((psi y : ℝ) : ℂ)) hF0 hG hx
  exact_mod_cast h

/-- L8　由 μ 表出 Λ：Λ(n) = −Σ_{d ∣ n} μ(d) log d。 -/
theorem L08_vonMangoldt_eq_neg_sum_mobius_log (n : ℕ) :
    Lam n = -∑ d ∈ n.divisors, (mu d : ℝ) * Real.log d := by
  have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
  simp only [ArithmeticFunction.log_apply] at h
  show ArithmeticFunction.vonMangoldt n
    = -∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log d
  rw [h, neg_neg]

/-- L4　由 π 表出 θ（Abel 求和）：θ(x) = π(x) log x − ∫_2^x π(t)/t dt（x ≥ 2）。

【导读】θ(x) = Σ_{p ≤ x} log p 是以 log 为权重对素数求和。Abel 求和（分部求和）把"对素数求和"
换成"对 π 的积分"：Σ_{p ≤ x} log p = π(x) log x − ∫_2^x π(t) (log t)′ dt，其中 (log t)′ = 1/t；
下限取 2 是因为 t < 2 时 π(t) = 0。Mathlib 已有这条定理，这里直接引用并换成谱系图的记号。
对照附录 B（Abel 求和与 Stieltjes 积分）。 -/
theorem L04_theta_eq_pi_log_sub_integral {x : ℝ} (hx : 2 ≤ x) :
    theta x = primePi x * Real.log x - ∫ t in (2 : ℝ)..x, primePi t / t :=
  Chebyshev.theta_eq_primeCounting_mul_log_sub_integral hx

/-- L5　由 θ 表出 π（Abel 求和）：π(x) = θ(x)/log x + ∫_2^x θ(t)/(t log² t) dt（x ≥ 2）。 -/
theorem L05_pi_eq_theta_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    primePi x = theta x / Real.log x + ∫ t in (2 : ℝ)..x, theta t / (t * Real.log t ^ 2) :=
  Chebyshev.primeCounting_eq_theta_div_log_add_integral hx

/-! ### ζ 与计数函数之间的 Mellin 变换 -/

/-- L16　Mellin 变换：由 ψ 到 ζ：−ζ′(s)/ζ(s) = s ∫_1^∞ ψ(x) x^{−s−1} dx（Re s > 1）。

由定理 4.3.6（Dirichlet 级数与部分和的积分联系）取系数 Λ(n)，再用 L17。 -/
theorem L16_mellin_psi {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s
      = s * ∫ t in Set.Ioi (1 : ℝ), ((psi t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have habs : LSeries.abscissaOfAbsConv (fun n => (Λ n : ℂ)) < s.re :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun y hy =>
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy)).trans_lt
      (by exact_mod_cast hs)
  have hI : ∀ t : ℝ, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (Λ k : ℂ)) = ((psi t : ℝ) : ℂ) := fun t => by
    have hset : Finset.Icc 1 ⌊t⌋₊ = Finset.Ioc 0 ⌊t⌋₊ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [show psi t = ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, Λ n from rfl, Complex.ofReal_sum, hset]
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    BookTheorems.Ch04.thm_4_3_6 _ (by linarith) habs]
  simp_rw [hI]

/-- L19　Mellin 变换：由 J 到 ζ：log ζ(s) = s ∫_1^∞ J(x) x^{−s−1} dx（Re s > 1）。

这里 log ζ(s) 取 Σ Λ(n)/(n^s log n)（定理 5.8.3：它的指数是 ζ(s)，在实轴上取实值）；
由定理 4.3.6 取系数 Λ(n)/log n 得到。 -/
theorem L19_mellin_J {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries BookTheorems.Ch05.lambdaDivLog s) = riemannZeta s ∧
      LSeries BookTheorems.Ch05.lambdaDivLog s
        = s * ∫ t in Set.Ioi (1 : ℝ), ((J t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  refine ⟨BookTheorems.Ch05.thm_5_8_3_exp hs, ?_⟩
  have habs := BookTheorems.Ch05.abscissa_lambdaDivLog_le.trans_lt
    (show (1 : EReal) < s.re by exact_mod_cast hs)
  have hI : ∀ t : ℝ, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, BookTheorems.Ch05.lambdaDivLog k)
      = ((J t : ℝ) : ℂ) := fun t => by
    rw [show J t = ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, Λ n / Real.log n from rfl, Complex.ofReal_sum]
    have hset : Finset.Icc 1 ⌊t⌋₊ = Finset.Ioc 0 ⌊t⌋₊ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hset]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [BookTheorems.Ch05.lambdaDivLog]
  rw [BookTheorems.Ch04.thm_4_3_6 _ (by linarith) habs]
  simp_rw [hI]

/-! ### ζ 的解析延拓 -/

/-- L24　第二法（Jacobi ϑ）：
θ 的模反演 θ(x) = x^{−1/2} θ(1/x)（定理 4.2.9）；由它得到在全平面有效、关于 s ↔ 1 − s 对称的积分表示
π^{−s/2}Γ(s/2)ζ(s) = 1/(s(s−1)) + ∫_1^∞ (x^{s/2−1} + x^{−(s+1)/2}) ω(x) dx（定理 9.4.1，
ω(x) = Σ_{n≥1} e^{−πn²x}）；以及函数方程（定理 9.3.1）。 -/
theorem L24_second_method :
    (∀ x : ℝ, 0 < x → BookTheorems.Ch04.theta x
        = 1 / ((Real.sqrt x : ℝ) : ℂ) * BookTheorems.Ch04.theta (1 / x)) ∧
      (∀ s : ℂ, s ≠ 1 → (∀ n : ℕ, s ≠ -(2 * n)) →
        (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s
          = 1 / (s * (s - 1)) + ∫ x in Set.Ioi (1 : ℝ),
            ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ (-(s + 1) / 2)) * BookTheorems.Ch09.omega x) ∧
      (∀ s : ℂ, (∀ n : ℤ, s ≠ n) →
        riemannZeta s = 2 ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2)
          * Complex.Gamma (1 - s) * riemannZeta (1 - s)) :=
  ⟨fun _ hx => BookTheorems.Ch04.thm_4_2_9 hx, fun _ h1 h2 => BookTheorems.Ch09.thm_9_4_1 h1 h2,
    fun _ hs => BookTheorems.Ch09.thm_9_3_1 hs⟩

/-! ### 变量代换 Ξ(z) = ξ(½ + iz) -/

/-- ξ 的共轭对称性：ξ(s̄) = ξ(s)‾。由 mathlib 的 `completedRiemannZeta_conj` 得到。 -/
theorem xi_conj (s : ℂ) :
    BookExamples.Xi.xi (starRingEnd ℂ s) = starRingEnd ℂ (BookExamples.Xi.xi s) := by
  have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat _ 2
  by_cases h0 : s = 0
  · subst h0
    simp [BookExamples.Xi.xi_zero, h2]
  by_cases h1 : s = 1
  · subst h1
    simp [BookExamples.Xi.xi_one, h2]
  have h0' : starRingEnd ℂ s ≠ 0 := by simpa using h0
  have h1' : starRingEnd ℂ s ≠ 1 := by
    intro h
    apply h1
    simpa using congrArg (starRingEnd ℂ) h
  rw [BookExamples.Xi.xi_eq s h0 h1, BookExamples.Xi.xi_eq _ h0' h1', completedRiemannZeta_conj]
  simp [map_div₀, map_mul, map_sub, h2]

/-- Re s ≥ 1 时 ξ(s) ≠ 0（s = 1 时 ξ(1) = ½；其余用 ζ(s) ≠ 0）。 -/
theorem xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : BookExamples.Xi.xi s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1
    rw [BookExamples.Xi.xi_one]
    norm_num
  have h0 : s ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at hs
    linarith
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos (show 0 < s.re by linarith)
  have hz := riemannZeta_ne_zero_of_one_le_re hs
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [BookExamples.Xi.xi_eq_zeta s (by linarith) h1]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1') hG) hz) two_ne_zero

/-- ξ 的零点都在开临界带 0 < Re s < 1 内（Re s ≤ 0 的情形由 ξ(1 − s) = ξ(s) 化归）。 -/
theorem xi_zero_mem_strip {s : ℂ} (h : BookExamples.Xi.xi s = 0) : 0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra hc
    have hc' := not_lt.mp hc
    apply xi_ne_zero_of_one_le_re (s := 1 - s) (by rw [Complex.sub_re, Complex.one_re]; linarith)
    rw [BookExamples.Xi.xi_one_sub]
    exact h
  · by_contra hc
    exact xi_ne_zero_of_one_le_re (not_lt.mp hc) h

theorem re_half_add_I_mul (w : ℂ) : (1 / 2 + Complex.I * w).re = 1 / 2 - w.im := by
  simp
  ring

/-- L30　变量代换 Ξ(z) = ξ(½ + iz)：Ξ 是偶函数，在实轴上取实值；
并且 RH 等价于 Ξ 的零点全为实数。 -/
theorem L30_Xi :
    (∀ z : ℂ, Xi (-z) = Xi z) ∧ (∀ t : ℝ, (Xi t).im = 0) ∧
      (RiemannHypothesis ↔ ∀ z : ℂ, Xi z = 0 → z.im = 0) := by
  -- 【导读】第一部分：Ξ 是偶函数。½ − iz = 1 − (½ + iz)，所以 Ξ(−z) = ξ(1 − s) = ξ(s) = Ξ(z)，
  -- 用的是函数方程 ξ(1 − s) = ξ(s)。
  have heven : ∀ z : ℂ, Xi (-z) = Xi z := fun z => by
    show BookExamples.Xi.xi (1 / 2 + Complex.I * -z) = BookExamples.Xi.xi (1 / 2 + Complex.I * z)
    rw [← BookExamples.Xi.xi_one_sub (1 / 2 + Complex.I * z)]
    congr 1
    ring
  refine ⟨heven, fun t => ?_, ?_⟩
  -- 第二部分：t 为实数时 Ξ(t) 是实数。ξ 满足 ξ(s̄) = ξ(s)‾（xi_conj），½ + it 的共轭是 ½ − it，
  -- 于是 Ξ(t)‾ = Ξ(−t) = Ξ(t)，虚部为 0。
  · have hc : starRingEnd ℂ (Xi t) = Xi t := by
      show starRingEnd ℂ (BookExamples.Xi.xi (1 / 2 + Complex.I * t))
        = BookExamples.Xi.xi (1 / 2 + Complex.I * t)
      rw [← xi_conj]
      have harg : starRingEnd ℂ (1 / 2 + Complex.I * (t : ℂ)) = 1 / 2 + Complex.I * -(t : ℂ) := by
        apply Complex.ext <;> simp
      rw [harg]
      exact heven (t : ℂ)
    exact Complex.conj_eq_iff_im.mp hc
  -- 第三部分：RH ⇔ Ξ 的零点全为实数。关键是 Re(½ + iz) = ½ − Im z（re_half_add_I_mul），
  -- 所以"零点的实部为 ½"与"z 是实数"是同一件事；再用临界带内 ξ 与 ζ 的零点相同（xi_eq_zero_iff）。
  · rw [L28_RH_statement]
    constructor
    -- （⇒）设 RH 成立且 Ξ(z) = 0。令 s = ½ + iz，则 ξ(s) = 0；ξ 的零点都在临界带内（xi_zero_mem_strip），
    -- 那里 ζ(s) = 0，由 RH 得 Re s = ½，即 Im z = 0。
    · intro h z hz
      have hx : BookExamples.Xi.xi (1 / 2 + Complex.I * z) = 0 := hz
      obtain ⟨h0, h1⟩ := xi_zero_mem_strip hx
      have hζ := (BookExamples.Xi.xi_eq_zero_iff _ h0 h1).mp hx
      have hre := h _ hζ h0 h1
      rw [re_half_add_I_mul] at hre
      linarith
    -- （⇐）设 Ξ 的零点都是实数，ζ(s) = 0 且 s 在临界带内。取 z = −i(s − ½)，则 ½ + iz = s，
    -- 于是 Ξ(z) = ξ(s) = 0，z 是实数，所以 Re s = ½。
    · intro h s hz h0 h1
      have hx := (BookExamples.Xi.xi_eq_zero_iff s h0 h1).mpr hz
      have hs : 1 / 2 + Complex.I * (-Complex.I * (s - 1 / 2)) = s := by
        linear_combination (-(s - 1 / 2)) * Complex.I_sq
      have him := h (-Complex.I * (s - 1 / 2)) (by
        show BookExamples.Xi.xi (1 / 2 + Complex.I * (-Complex.I * (s - 1 / 2))) = 0
        rw [hs]
        exact hx)
      have hre := re_half_add_I_mul (-Complex.I * (s - 1 / 2))
      rw [hs, him] at hre
      linarith

/-! ### ζ 的积分表示 ζ(s)Γ(s) = ∫_0^∞ x^{s−1}/(eˣ − 1) dx -/

/-- 第 n 项：x^{s−1} e^{−(n+1)x}；对 n 求和得到 x^{s−1}/(eˣ − 1)。 -/
noncomputable def l11Term (s : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (s - 1) * Complex.exp (-((((n : ℝ) + 1 : ℝ) : ℂ) * (x : ℂ)))

theorem l11Term_norm (s : ℂ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖l11Term s n x‖ = x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + 1) * x)) := by
  unfold l11Term
  have harg : -((((n : ℝ) + 1 : ℝ) : ℂ) * (x : ℂ)) = ((-(((n : ℝ) + 1) * x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.ofReal_mul]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, harg, Complex.norm_exp_ofReal,
    Complex.sub_re, Complex.one_re]

theorem l11Term_integrableOn {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    IntegrableOn (l11Term s n) (Set.Ioi 0) := by
  have hg : IntegrableOn (fun x : ℝ => x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + 1) * x)))
      (Set.Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s.re - 1) (b := (n : ℝ) + 1)
      (by linarith) one_pos (by positivity)
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
  refine hg.mono' ?_ ?_
  · exact (by unfold l11Term; fun_prop : Measurable (l11Term s n)).aestronglyMeasurable
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun x hx => (l11Term_norm s n hx).le)

theorem l11Term_integral {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), l11Term s n x = 1 / ((n : ℂ) + 1) ^ s * Complex.Gamma s := by
  unfold l11Term
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)]
  have harg : ((n : ℂ) + 1).arg ≠ Real.pi := by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.natCast_arg]
    exact Real.pi_ne_zero.symm
  congr 1
  push_cast
  rw [one_div, Complex.inv_cpow _ _ harg, one_div]

theorem l11Term_tsum {s : ℂ} {x : ℝ} (hx : 0 < x) :
    ∑' n, l11Term s n x = (x : ℂ) ^ (s - 1) / (Complex.exp x - 1) := by
  set q := Real.exp (-x) with hqdef
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have he1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hterm : ∀ n : ℕ, l11Term s n x = (x : ℂ) ^ (s - 1) * ((q ^ (n + 1) : ℝ) : ℂ) := fun n => by
    unfold l11Term
    congr 1
    rw [hqdef, ← Real.exp_natCast_mul, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hgeo : ∑' n : ℕ, q ^ (n + 1) = (Real.exp x - 1)⁻¹ := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have hqe : Real.exp x * q = 1 := by
      rw [hqdef, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    have key : q * (Real.exp x - 1) = 1 - q := by linear_combination hqe
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_right_comm, key, mul_inv_cancel₀ h1q]
  have hr : (((Real.exp x - 1)⁻¹ : ℝ) : ℂ) = (Complex.exp x - 1)⁻¹ := by
    rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]
  simp_rw [hterm]
  rw [tsum_mul_left, ← Complex.ofReal_tsum, hgeo, hr, div_eq_mul_inv]

/-- L11　ζ 的积分表示：ζ(s)Γ(s) = ∫_0^∞ x^{s−1}/(eˣ − 1) dx（Re s > 1）。

把 1/(eˣ − 1) 展开为 Σ_{n≥1} e^{−nx}，逐项用 Γ(s)/n^s = ∫_0^∞ x^{s−1}e^{−nx} dx，
逐项积分由各项范数积分之和收敛（Σ Γ(σ)/n^σ，σ = Re s > 1）保证。 -/
theorem L11_zeta_Gamma_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * Complex.Gamma s
      = ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) / (Complex.exp x - 1) := by
  -- 【导读】第一步：第 n 项 x^{s−1}e^{−(n+1)x} 的绝对值是 x^{σ−1}e^{−(n+1)x}（σ = Re s），
  -- 它的积分由实的 Γ 积分算出：Γ(σ)/(n+1)^σ。
  have hval : ∀ n : ℕ, ∫ x in Set.Ioi (0 : ℝ), ‖l11Term s n x‖
      = (1 / ((n : ℝ) + 1)) ^ s.re * Real.Gamma s.re := fun n => by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => l11Term_norm s n hx)]
    exact Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)
  -- 第二步：σ > 1 时 Σ 1/(n+1)^σ 收敛，所以这些绝对值积分之和有限；这正是逐项积分的条件。
  have hsum : Summable fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ), ‖l11Term s n x‖ := by
    simp_rw [hval]
    refine Summable.mul_right _ ?_
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
    refine this.congr fun n => ?_
    push_cast
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  -- 第三步：把被积函数换成级数 Σ x^{s−1}e^{−(n+1)x}，即 1/(eˣ − 1) 的几何级数展开（l11Term_tsum）。
  have h1 : ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) / (Complex.exp x - 1)
      = ∫ x in Set.Ioi (0 : ℝ), ∑' n, l11Term s n x :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => (l11Term_tsum hx).symm)
  -- 第四步：交换积分与求和。每一项的积分是 Γ(s)/(n+1)^s（l11Term_integral），
  -- 提出公因子 Γ(s) 后，剩下的级数 Σ 1/(n+1)^s 就是 ζ(s)。
  rw [h1, ← integral_tsum_of_summable_integral_norm (l11Term_integrableOn hs) hsum]
  simp_rw [l11Term_integral hs]
  rw [tsum_mul_right, ← zeta_eq_tsum_one_div_nat_add_one_cpow hs]

/-! ### 两种对数积分：主值积分 li 与 Li -/

section LogIntegral

open Filter Topology Set

/-- Li(x) = ∫_2^x dt/log t。 -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- 主值积分的截断：∫_0^{1−ε} dt/log t + ∫_{1+ε}^x dt/log t。 -/
noncomputable def liPV (ε x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1 - ε, 1 / Real.log t) + ∫ t in 1 + ε..x, 1 / Real.log t

/-- 主值积分 li(x) = lim_{ε→0+} liPV(ε, x)（x > 1 时极限存在，见 `liPV_tendsto`）。 -/
noncomputable def li (x : ℝ) : ℝ := limUnder (𝓝[>] (0 : ℝ)) fun ε => liPV ε x

/-- 1/log t 减去它在 t = 1 处的奇异部分 1/(t − 1)。 -/
noncomputable def liG (t : ℝ) : ℝ := 1 / Real.log t - 1 / (t - 1)

theorem one_div_log_eq (t : ℝ) : 1 / Real.log t = liG t + 1 / (t - 1) := by
  unfold liG
  ring

/-- 对 t ≥ 0，0 ≤ 1/log t − 1/(t − 1) ≤ 1（由 1 − 1/t ≤ log t ≤ t − 1）。 -/
theorem liG_bound {t : ℝ} (ht : 0 ≤ t) : 0 ≤ liG t ∧ liG t ≤ 1 := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    norm_num [liG]
  by_cases h1 : t = 1
  · subst h1
    norm_num [liG]
  have ht0 : t ≠ 0 := hpos.ne'
  have hLa : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos hpos
  have hLb : t - 1 ≤ Real.log t * t := by
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - t⁻¹ = (t - 1) / t := by rw [sub_div, div_self ht0, one_div]
    rw [e, div_le_iff₀ hpos] at h
    exact h
  have hprod : 0 < Real.log t * (t - 1) := by
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have ha0 : t - 1 < 0 := by linarith
      exact mul_pos_of_neg_of_neg (lt_of_le_of_lt hLa ha0) ha0
    · exact mul_pos (Real.log_pos hgt) (by linarith)
  have hL0 : Real.log t ≠ 0 := fun h => by rw [h, zero_mul] at hprod; exact lt_irrefl 0 hprod
  have ha0 : t - 1 ≠ 0 := fun h => by rw [h, mul_zero] at hprod; exact lt_irrefl 0 hprod
  have e : liG t = (1 * (t - 1) - Real.log t * 1) / (Real.log t * (t - 1)) :=
    div_sub_div 1 1 hL0 ha0
  rw [e]
  refine ⟨div_nonneg (by linarith) hprod.le, (div_le_one₀ hprod).mpr ?_⟩
  linarith [show Real.log t * t = Real.log t * (t - 1) + Real.log t by ring]

theorem liG_measurable : Measurable liG := by
  unfold liG
  exact (measurable_const.div Real.measurable_log).sub (measurable_const.div (measurable_id.sub_const 1))

theorem liG_ii {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable liG volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun liG_measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 ≤ t := (lt_of_le_of_lt (le_min ha hb) ht.1).le
  obtain ⟨h1, h2⟩ := liG_bound ht0
  show ‖liG t‖ ≤ |(1 : ℝ)|
  rw [Real.norm_eq_abs, abs_of_nonneg h1, abs_one]
  exact h2

theorem nm_uIcc_lt {a b c : ℝ} (ha : a < c) (hb : b < c) : c ∉ uIcc a b := by
  intro h
  rw [mem_uIcc] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith

theorem nm_uIcc_gt {a b c : ℝ} (ha : c < a) (hb : c < b) : c ∉ uIcc a b := by
  intro h
  rw [mem_uIcc] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

theorem int_inv_sub_one {a b : ℝ} (h : (0 : ℝ) ∉ uIcc (a - 1) (b - 1)) :
    ∫ t in a..b, 1 / (t - 1) = Real.log ((b - 1) / (a - 1)) := by
  have e := intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1 / u) (a := a) (b := b) 1
  rw [e, integral_one_div h]

theorem ii_inv_sub_one {a b : ℝ} (h : (1 : ℝ) ∉ uIcc a b) :
    IntervalIntegrable (fun t : ℝ => 1 / (t - 1)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine ContinuousOn.div continuousOn_const (continuous_sub_right 1).continuousOn fun t ht => ?_
  refine sub_ne_zero.mpr ?_
  rintro rfl
  exact h ht

theorem int_one_div_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : (1 : ℝ) ∉ uIcc a b) :
    ∫ t in a..b, 1 / Real.log t = (∫ t in a..b, liG t) + ∫ t in a..b, 1 / (t - 1) := by
  simp_rw [one_div_log_eq]
  exact intervalIntegral.integral_add (liG_ii ha hb) (ii_inv_sub_one h1)

theorem liPV_eq {x ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hεx : 1 + ε < x) :
    liPV ε x = (∫ t in (0 : ℝ)..x, liG t) - (∫ t in 1 - ε..1 + ε, liG t) + Real.log (x - 1) := by
  have h0 : (0 : ℝ) ≤ 1 - ε := by linarith
  have h0' : (0 : ℝ) ≤ 1 + ε := by linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hm1 : (1 : ℝ) ∉ uIcc 0 (1 - ε) := nm_uIcc_lt (by norm_num) (by linarith)
  have hm2 : (0 : ℝ) ∉ uIcc (0 - 1) (1 - ε - 1) := nm_uIcc_lt (by norm_num) (by linarith)
  have hm3 : (1 : ℝ) ∉ uIcc (1 + ε) x := nm_uIcc_gt (by linarith) (by linarith)
  have hm4 : (0 : ℝ) ∉ uIcc (1 + ε - 1) (x - 1) := nm_uIcc_gt (by linarith) (by linarith)
  unfold liPV
  rw [int_one_div_log le_rfl h0 hm1, int_one_div_log h0' hx0 hm3, int_inv_sub_one hm2,
    int_inv_sub_one hm4]
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals (liG_ii le_rfl h0) (liG_ii h0 h0')
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals (liG_ii le_rfl h0') (liG_ii h0' hx0)
  have hlog : Real.log ((1 - ε - 1) / (0 - 1)) + Real.log ((x - 1) / (1 + ε - 1))
      = Real.log (x - 1) := by
    rw [show (1 - ε - 1) / (0 - 1) = ε by ring, show 1 + ε - 1 = ε by ring,
      Real.log_div (by linarith : (0 : ℝ) < x - 1).ne' hε.ne']
    ring
  linarith [hadd1, hadd2, hlog]

/-- x > 1 时主值积分存在：liPV(ε, x) → ∫_0^x (1/log t − 1/(t − 1)) dt + log(x − 1)（ε → 0+）。 -/
theorem liPV_tendsto {x : ℝ} (hx : 1 < x) :
    Tendsto (fun ε => liPV ε x) (𝓝[>] 0)
      (𝓝 ((∫ t in (0 : ℝ)..x, liG t) + Real.log (x - 1))) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (min 1 ((x - 1) / 2)) :=
    Ioo_mem_nhdsGT (lt_min one_pos (by linarith))
  have hI : Tendsto (fun ε => ∫ t in 1 - ε..1 + ε, liG t) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (?_ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖∫ t in 1 - ε..1 + ε, liG t‖ ≤ 1 * |1 + ε - (1 - ε)|) ?_
    · filter_upwards [hev] with ε hε
      have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      have ht0 : 0 ≤ t :=
        (lt_of_le_of_lt (le_min (by linarith [hε.1]) (by linarith [hε.1])) ht.1).le
      obtain ⟨h1, h2⟩ := liG_bound ht0
      rw [Real.norm_eq_abs, abs_of_nonneg h1]
      exact h2
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      have h := (by fun_prop : Continuous fun ε : ℝ => 1 * |1 + ε - (1 - ε)|).tendsto 0
      simpa using h
  have h2 := (hI.const_sub (∫ t in (0 : ℝ)..x, liG t)).add_const (Real.log (x - 1))
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hev] with ε hε
  have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε2 : ε < (x - 1) / 2 := lt_of_lt_of_le hε.2 (min_le_right _ _)
  exact (liPV_eq hε.1 hε1 (by linarith)).symm

theorem li_eq {x : ℝ} (hx : 1 < x) : li x = (∫ t in (0 : ℝ)..x, liG t) + Real.log (x - 1) :=
  (liPV_tendsto hx).limUnder_eq

theorem Li_eq {x : ℝ} (hx : 1 < x) : Li x = (∫ t in (2 : ℝ)..x, liG t) + Real.log (x - 1) := by
  unfold Li
  rw [int_one_div_log (by norm_num) (by linarith) (nm_uIcc_gt (by norm_num) hx),
    int_inv_sub_one (nm_uIcc_gt (by norm_num) (by linarith)),
    show (2 : ℝ) - 1 = 1 by norm_num, div_one]

/-- L32　两种对数积分只差常数：对 x > 1，主值积分 li(x) 存在，且 Li(x) = li(x) − li(2)。 -/
theorem L32_Li_eq_li_sub {x : ℝ} (hx : 1 < x) :
    (∃ L, Tendsto (fun ε => liPV ε x) (𝓝[>] 0) (𝓝 L)) ∧ Li x = li x - li 2 := by
  refine ⟨⟨_, liPV_tendsto hx⟩, ?_⟩
  rw [Li_eq hx, li_eq hx, li_eq (by norm_num : (1 : ℝ) < 2)]
  have h := intervalIntegral.integral_interval_sub_left (liG_ii le_rfl (by linarith : (0 : ℝ) ≤ x))
    (liG_ii le_rfl (by norm_num : (0 : ℝ) ≤ 2))
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one]
  linarith

end LogIntegral

/-! ### L1　RH 的算术等价：由误差界推出 RH（充分性方向） -/

section ArithmeticEquiv

open Filter Topology Set Asymptotics

/-- Mertens 函数 M(x) = Σ_{n ≤ x} μ(n)。 -/
noncomputable def mertens (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)

/-- 尾部函数：t > 1 时取 E(t)，否则取 0。它的 Mellin 变换在 −s 处就是 ∫_1^∞ E(t) t^{−s−1} dt。 -/
noncomputable def tailFn (E : ℝ → ℝ) : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun t => (E t : ℂ)

theorem tailFn_measurable {E : ℝ → ℝ} (hE : Measurable E) : Measurable (tailFn E) :=
  (Complex.measurable_ofReal.comp hE).indicator measurableSet_Ioi

theorem tailFn_locInt {E : ℝ → ℝ} (hE : Measurable E) {β C : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ t : ℝ, 1 ≤ t → |E t| ≤ C * t ^ β) : LocallyIntegrableOn (tailFn E) (Ioi 0) := by
  have hC : 0 ≤ C := by
    have h := hb 1 le_rfl
    rw [Real.one_rpow, mul_one] at h
    exact (abs_nonneg _).trans h
  have hcont : Continuous fun t : ℝ => C * (|t| + 1) ^ β :=
    continuous_const.mul ((continuous_abs.add continuous_const).rpow_const fun _ => Or.inr hβ)
  refine (LocallyIntegrable.mono hcont.locallyIntegrable (tailFn_measurable hE).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)).locallyIntegrableOn _
  show ‖tailFn E t‖ ≤ ‖C * (|t| + 1) ^ β‖
  have hpos : 0 ≤ C * (|t| + 1) ^ β := mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  rw [Real.norm_of_nonneg hpos]
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    rw [tailFn, indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs]
    calc |E t| ≤ C * t ^ β := hb t ht1
      _ ≤ C * (|t| + 1) ^ β := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact Real.rpow_le_rpow (by linarith) (by rw [abs_of_nonneg (by linarith)]; linarith) hβ
  · rw [tailFn, indicator_of_notMem ht, norm_zero]
    exact hpos

theorem tailFn_top {E : ℝ → ℝ} {β C : ℝ} (hb : ∀ t : ℝ, 1 ≤ t → |E t| ≤ C * t ^ β) :
    tailFn E =O[atTop] (· ^ (-(-β))) := by
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  rw [tailFn, indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht), Complex.norm_real, Real.norm_eq_abs,
    neg_neg, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact hb t ht.le

theorem tailFn_bot (E : ℝ → ℝ) (b : ℝ) : tailFn E =O[𝓝[>] 0] (· ^ (-b)) := by
  refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t ht
  have hnot : t ∉ Ioi (1 : ℝ) := fun h => absurd ht.2 (not_lt.mpr (le_of_lt h))
  exact (indicator_of_notMem hnot _).symm

theorem tailFn_differentiableAt {E : ℝ → ℝ} (hE : Measurable E) {β C : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ t : ℝ, 1 ≤ t → |E t| ≤ C * t ^ β) {s : ℂ} (hs : β < s.re) :
    DifferentiableAt ℂ (fun s => mellin (tailFn E) (-s)) s := by
  have h := mellin_differentiableAt_of_isBigO_rpow (a := -β) (b := (-s).re - 1) (s := -s)
    (tailFn_locInt hE hβ hb) (tailFn_top hb) (by rw [Complex.neg_re]; linarith) (tailFn_bot E _)
    (by linarith)
  exact h.comp s differentiableAt_id.neg

theorem tailFn_smul_eq (E : ℝ → ℝ) (s : ℂ) :
    (fun t : ℝ => (t : ℂ) ^ (-s - 1) • tailFn E t)
      = (Ioi (1 : ℝ)).indicator (fun t => (E t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  funext t
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [tailFn, indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul,
      show -s - 1 = -(s + 1) by ring]
    ring
  · rw [tailFn, indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]

theorem tailFn_mellin_eq (E : ℝ → ℝ) (s : ℂ) :
    ∫ t in Ioi (1 : ℝ), (E t : ℂ) * (t : ℂ) ^ (-(s + 1)) = mellin (tailFn E) (-s) := by
  unfold mellin
  rw [tailFn_smul_eq, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]

theorem tailFn_integrableOn {E : ℝ → ℝ} (hE : Measurable E) {β C : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ t : ℝ, 1 ≤ t → |E t| ≤ C * t ^ β) {s : ℂ} (hs : β < s.re) :
    IntegrableOn (fun t => (E t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have hc := mellinConvergent_of_isBigO_rpow (a := -β) (b := (-s).re - 1) (s := -s)
    (tailFn_locInt hE hβ hb) (tailFn_top hb) (by rw [Complex.neg_re]; linarith) (tailFn_bot E _)
    (by linarith)
  unfold MellinConvergent at hc
  rw [tailFn_smul_eq, IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one)]
    at hc
  exact hc

/-- 半平面 Re s > β 去掉 s = 1 后仍是连通的（β < 1）。 -/
theorem halfPlane_diff_one_isPreconnected {β : ℝ} (hβ : β < 1) :
    IsPreconnected ({s : ℂ | β < s.re} \ {1}) := by
  have hU : {s : ℂ | β < s.re} \ {1}
      = ((({s : ℂ | β < s.re} ∩ {s : ℂ | s.re < 1}) ∪ ({s : ℂ | β < s.re} ∩ {s : ℂ | 0 < s.im}))
        ∪ {s : ℂ | 1 < s.re}) ∪ ({s : ℂ | β < s.re} ∩ {s : ℂ | s.im < 0}) := by
    ext s
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy s.re 1 with h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨h1, h⟩))
      · rcases lt_trichotomy s.im 0 with h' | h' | h'
        · exact Or.inr ⟨h1, h'⟩
        · exact absurd (Complex.ext (by simp [h]) (by simp [h'])) h2
        · exact Or.inl (Or.inl (Or.inr ⟨h1, h'⟩))
      · exact Or.inl (Or.inr h)
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | h) | ⟨h1, h2⟩)
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
      · exact ⟨by linarith, fun h' => by rw [h'] at h; simp at h⟩
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
  rw [hU]
  have c1 := ((convex_halfSpace_re_gt β).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have c3 := ((convex_halfSpace_re_gt β).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have c2 := (convex_halfSpace_re_gt 1).isPreconnected
  have c4 := ((convex_halfSpace_re_gt β).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have h13 := c1.union (⟨(β + 1) / 2, 1⟩ : ℂ)
    (show β < (β + 1) / 2 ∧ (β + 1) / 2 < 1 from ⟨by linarith, by linarith⟩)
    (show β < (β + 1) / 2 ∧ (0 : ℝ) < 1 from ⟨by linarith, one_pos⟩) c3
  have h132 := h13.union (⟨2, 1⟩ : ℂ)
    (Or.inr (show β < 2 ∧ (0 : ℝ) < 1 from ⟨by linarith, one_pos⟩))
    (show (1 : ℝ) < 2 by norm_num) c2
  exact h132.union (⟨2, -1⟩ : ℂ) (Or.inr (show (1 : ℝ) < 2 by norm_num))
    (show β < 2 ∧ (-1 : ℝ) < 0 from ⟨by linarith, by norm_num⟩) c4

theorem halfPlane_diff_one_isOpen (β : ℝ) : IsOpen ({s : ℂ | β < s.re} \ {1}) :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton

theorem two_mem_halfPlane_diff_one {β : ℝ} (hβ : β < 1) :
    (⟨2, 0⟩ : ℂ) ∈ {s : ℂ | β < s.re} \ {1} :=
  ⟨show β < 2 by linarith, fun h => by
    have h' := congrArg Complex.re h
    norm_num at h'⟩

theorem riemannZeta_analyticOnNhd (β : ℝ) :
    AnalyticOnNhd ℂ riemannZeta ({s : ℂ | β < s.re} \ {1}) :=
  DifferentiableOn.analyticOnNhd (fun _ hs => (differentiableAt_riemannZeta hs.2).differentiableWithinAt)
    (halfPlane_diff_one_isOpen β)

/-- 恒等定理：在 {Re s > β} \ {1} 上解析、且在 Re s > 1 上相等的两个函数处处相等。 -/
theorem eqOn_halfPlane_diff_one {β : ℝ} (hβ : β < 1) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f ({s : ℂ | β < s.re} \ {1}))
    (hg : AnalyticOnNhd ℂ g ({s : ℂ | β < s.re} \ {1}))
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) : EqOn f g ({s : ℂ | β < s.re} \ {1}) := by
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg (halfPlane_diff_one_isPreconnected hβ)
    (two_mem_halfPlane_diff_one hβ) ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (⟨2, 0⟩ : ℂ) ∈ {s : ℂ | 1 < s.re} from show (1 : ℝ) < 2 by norm_num)] with s hs
  exact h s hs

/-- 只要 ζ 在 ½ < Re s < 1 内没有零点，RH 就成立（左半边的零点由 ξ(1 − s) = ξ(s) 对称过来）。 -/
theorem RH_of_no_zeros_right
    (h : ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 < ρ.re → ρ.re < 1 → False) : RiemannHypothesis := by
  rw [L28_RH_statement]
  intro s hs h0 h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hx : BookExamples.Xi.xi s = 0 := (BookExamples.Xi.xi_eq_zero_iff s h0 h1).mpr hs
    have h0' : 0 < (1 - s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    have h1' : (1 - s).re < 1 := by rw [Complex.sub_re, Complex.one_re]; linarith
    have hz := (BookExamples.Xi.xi_eq_zero_iff (1 - s) h0' h1').mp
      (by rw [BookExamples.Xi.xi_one_sub]; exact hx)
    exact h (1 - s) hz (by rw [Complex.sub_re, Complex.one_re]; linarith) h1'
  · exact h s hs hgt h1

theorem mertens_measurable : Measurable mertens :=
  (measurable_from_nat (f := fun n : ℕ =>
    ∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius k : ℤ) : ℝ))).comp Nat.measurable_floor

theorem psi_sub_measurable : Measurable fun t : ℝ => psi t - t :=
  ((measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Ioc 0 n, Λ k)).comp
    Nat.measurable_floor).sub measurable_id

/-- L1（Mertens 一条的充分性）：若对每个 δ > 0 都有 |M(x)| ≤ C x^{1/2+δ}（x ≥ 1），则 RH 成立。
证明：1/ζ(s) = s ∫_1^∞ M(x) x^{−s−1} dx 的右边在 Re s > ½ + δ 上解析，由恒等定理
ζ(s) · s∫… = 1 在 {Re s > ½ + δ} \ {1} 上成立，故 ζ 在那里没有零点。 -/
theorem L01_RH_of_mertens_bound
    (hM : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |mertens x| ≤ C * x ^ (1 / 2 + δ)) :
    RiemannHypothesis := by
  refine RH_of_no_zeros_right fun ρ hρ h1 h2 => ?_
  set β := (1 / 2 + ρ.re) / 2 with hβdef
  have hβ0 : 0 ≤ β := by linarith
  have hβ1 : β < 1 := by linarith
  have hβρ : β < ρ.re := by linarith
  obtain ⟨C, hC⟩ := hM (β - 1 / 2) (by linarith)
  have hb : ∀ t : ℝ, 1 ≤ t → |mertens t| ≤ C * t ^ β := fun t ht => by
    have h := hC t ht
    rwa [show 1 / 2 + (β - 1 / 2) = β by ring] at h
  have hid : ∀ s : ℂ, 1 < s.re → riemannZeta s * (s * mellin (tailFn mertens) (-s)) = 1 := by
    intro s hs
    have habs : LSeries.abscissaOfAbsConv (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
        < s.re := by
      rw [ArithmeticFunction.abscissaOfAbsConv_moebius]
      exact_mod_cast hs
    have hpart : ∀ t : ℝ, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius k : ℤ) : ℂ))
        = ((mertens t : ℝ) : ℂ) := fun t => by
      rw [mertens, Complex.ofReal_sum]
      simp
    have hL : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s
        = s * mellin (tailFn mertens) (-s) := by
      rw [BookTheorems.Ch04.thm_4_3_6 _ (by linarith) habs]
      simp_rw [hpart]
      rw [tailFn_mellin_eq]
    rw [← hL, ← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  have hG : AnalyticOnNhd ℂ (fun s => riemannZeta s * (s * mellin (tailFn mertens) (-s)))
      ({s : ℂ | β < s.re} \ {1}) := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) (halfPlane_diff_one_isOpen β)
    exact ((differentiableAt_riemannZeta hs.2).mul (differentiableAt_id.mul
      (tailFn_differentiableAt mertens_measurable hβ0 hb hs.1))).differentiableWithinAt
  have hEq := eqOn_halfPlane_diff_one hβ1 hG analyticOnNhd_const hid
  have hρD : ρ ∈ {s : ℂ | β < s.re} \ {1} :=
    ⟨hβρ, fun h => by rw [h] at h2; simp at h2⟩
  have := hEq hρD
  simp [hρ] at this

/-- L1（ψ 一条的充分性）：若对每个 δ > 0 都有 |ψ(x) − x| ≤ C x^{1/2+δ}（x ≥ 1），则 RH 成立。
证明：−ζ′/ζ(s) − s/(s − 1) = s ∫_1^∞ (ψ(x) − x) x^{−s−1} dx 的右边在 Re s > ½ + δ 上解析；
由恒等定理 ζ′ = −ζ · A 在 {Re s > ½ + δ} \ {1} 上成立（A 解析）。若 ζ(ρ) = 0 且阶为 m + 1，
则左边在 ρ 的阶为 m，右边的阶至少为 m + 1，矛盾。 -/
theorem L01_RH_of_psi_bound
    (hψ : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |psi x - x| ≤ C * x ^ (1 / 2 + δ)) :
    RiemannHypothesis := by
  refine RH_of_no_zeros_right fun ρ hρ h1 h2 => ?_
  -- 【导读】只需证明 ½ < Re ρ < 1 处 ζ(ρ) ≠ 0（左半边的零点由函数方程对称过来）。
  -- 取 β 介于 ½ 与 Re ρ 之间，使用 δ = β − ½ 时的误差界 |ψ(x) − x| ≤ C x^β。
  set β := (1 / 2 + ρ.re) / 2 with hβdef
  have hβ0 : 0 ≤ β := by linarith
  have hβ1 : β < 1 := by linarith
  have hβρ : β < ρ.re := by linarith
  obtain ⟨C, hC⟩ := hψ (β - 1 / 2) (by linarith)
  have hb : ∀ t : ℝ, 1 ≤ t → |(fun t : ℝ => psi t - t) t| ≤ C * t ^ β := fun t ht => by
    have h := hC t ht
    rwa [show 1 / 2 + (β - 1 / 2) = β by ring] at h
  set E : ℝ → ℝ := fun t => psi t - t with hEdef
  set F : ℂ → ℂ := fun s => mellin (tailFn E) (-s) with hFdef
  set A : ℂ → ℂ := fun s => s * (F s + 1 / (s - 1)) with hAdef
  -- 第一步（Re s > 1）：由 L16，−ζ′/ζ(s) = s ∫₁^∞ ψ(x) x^{−s−1} dx。把 ψ(x) 拆成 (ψ(x) − x) + x，
  -- x 那一部分积出 s/(s − 1)，于是 −ζ′/ζ = s·(F(s) + 1/(s − 1)) = A(s)，即 ζ′ = −ζ·A。
  -- 这里 F(s) = ∫₁^∞ (ψ(x) − x) x^{−s−1} dx，写成尾部函数 tailFn 的 Mellin 变换。
  have hid : ∀ s : ℂ, 1 < s.re → deriv riemannZeta s = -(riemannZeta s * A s) := by
    intro s hs
    have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
    have hs1 : s - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    have hs1' : -s + 1 ≠ 0 := fun h => hs1 (by linear_combination -h)
    have hsplit : ∫ t in Ioi (1 : ℝ), ((psi t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
        = (∫ t in Ioi (1 : ℝ), (E t : ℂ) * (t : ℂ) ^ (-(s + 1)))
          + ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) := by
      rw [← integral_add (tailFn_integrableOn psi_sub_measurable hβ0 hb (by linarith))
        (integrableOn_Ioi_cpow_of_lt (by rw [Complex.neg_re]; linarith) zero_lt_one)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
      have hc : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
        rw [show -s = -(s + 1) + 1 by ring, Complex.cpow_add _ _ ht0, Complex.cpow_one]
        ring
      rw [hc]
      push_cast
      ring
    have hpow : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
      rw [integral_Ioi_cpow_of_lt (by rw [Complex.neg_re]; linarith) zero_lt_one,
        Complex.ofReal_one, Complex.one_cpow, eq_div_iff hs1, div_mul_eq_mul_div, div_eq_iff hs1']
      ring
    have h16 := L16_mellin_psi hs
    rw [hsplit, hpow, tailFn_mellin_eq] at h16
    have h16' : -deriv riemannZeta s = A s * riemannZeta s := by
      rw [div_eq_iff hz] at h16
      exact h16
    linear_combination (-1 : ℂ) * h16'
  -- 第二步：误差界保证 F 在 Re s > β 上解析，所以 A 在 {Re s > β} 去掉 s = 1 的区域上解析。
  -- 这个区域连通，由恒等定理，ζ′ = −ζ·A 在整个区域上成立，而不只是在 Re s > 1 上。
  have hD := halfPlane_diff_one_isOpen β
  have hζ := riemannZeta_analyticOnNhd β
  have hAd : DifferentiableOn ℂ A ({s : ℂ | β < s.re} \ {1}) := fun s hs =>
    (differentiableAt_id.mul ((tailFn_differentiableAt psi_sub_measurable hβ0 hb hs.1).add
      ((differentiableAt_const _).div (differentiableAt_id.sub_const 1)
        (sub_ne_zero.mpr hs.2)))).differentiableWithinAt
  have hAa := hAd.analyticOnNhd hD
  have hR : AnalyticOnNhd ℂ (fun s => -(riemannZeta s * A s)) ({s : ℂ | β < s.re} \ {1}) :=
    (hζ.mul hAa).neg
  have hEq := eqOn_halfPlane_diff_one hβ1 hζ.deriv hR hid
  have hρD : ρ ∈ {s : ℂ | β < s.re} \ {1} :=
    ⟨hβρ, fun h => by rw [h] at h2; simp at h2⟩
  -- 第三步：零点阶数的矛盾。ζ 不恒为零，所以它在 ρ 处的零点阶有限，记为 m + 1（≥ 1，因为 ζ(ρ) = 0）。
  -- 求导后 ζ′ 在 ρ 处的阶是 m；而 −ζ·A 的阶是 (m + 1) 加上 A 的阶，至少为 m + 1。两者相等，矛盾。
  have hζρ : AnalyticAt ℂ riemannZeta ρ := hζ ρ hρD
  have hfin : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hζ
      (halfPlane_diff_one_isPreconnected hβ1) (two_mem_halfPlane_diff_one hβ1) hρD ?_
    rw [(hζ _ (two_mem_halfPlane_diff_one hβ1)).analyticOrderAt_eq_zero.mpr
      (riemannZeta_ne_zero_of_one_lt_re (show (1 : ℝ) < 2 by norm_num))]
    simp
  set n := (analyticOrderAt riemannZeta ρ).toNat with hndef
  have hn : analyticOrderAt riemannZeta ρ = n := (ENat.natCast_toNat_eq_self.mpr hfin).symm
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, hζρ.analyticOrderAt_eq_zero] at hn
    exact hn hρ
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hderiv := analyticOrderAt_deriv_of_pos hζρ (n := m) (by rw [hn, hm, Nat.cast_succ])
  have hev : deriv riemannZeta =ᶠ[𝓝 ρ] -(riemannZeta * A) :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hρD) hEq
  rw [analyticOrderAt_congr hev, analyticOrderAt_neg, analyticOrderAt_mul hζρ (hAa ρ hρD), hn, hm]
    at hderiv
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := by
    rw [← hderiv]
    exact le_self_add
  have : m + 1 ≤ m := by exact_mod_cast hle
  omega

end ArithmeticEquiv

/-! ### L1（von Koch 一条的充分性）：π 的误差界 ⇒ ψ 的误差界 ⇒ RH -/

section VonKoch

open Filter Topology Set

theorem continuousOn_one_div_log : ContinuousOn (fun u : ℝ => 1 / Real.log u) (Ioi 1) :=
  continuousOn_const.div
    (Real.continuousOn_log.mono fun u (hu : u ∈ Ioi (1 : ℝ)) =>
      mem_compl_singleton_iff.mpr (zero_lt_one.trans hu).ne')
    fun u (hu : u ∈ Ioi (1 : ℝ)) => (Real.log_pos hu).ne'

theorem ii_one_div_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun u : ℝ => 1 / Real.log u) volume a b :=
  (continuousOn_one_div_log.mono fun u (hu : u ∈ uIcc a b) =>
    show (1 : ℝ) < u from lt_of_lt_of_le (lt_min ha hb) hu.1).intervalIntegrable

theorem hasDerivAt_Li {t : ℝ} (ht : 1 < t) : HasDerivAt Li (1 / Real.log t) t := by
  unfold Li
  exact intervalIntegral.integral_hasDerivAt_right (ii_one_div_log (by norm_num) ht)
    (continuousOn_one_div_log.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (continuousOn_one_div_log.continuousAt (Ioi_mem_nhds ht))

theorem Li_two : Li 2 = 0 := intervalIntegral.integral_same

theorem continuousOn_Li {x : ℝ} (hx : 2 ≤ x) : ContinuousOn Li (uIcc 2 x) := fun _ ht =>
  (hasDerivAt_Li (by have := (le_min le_rfl hx).trans ht.1; linarith)).continuousAt.continuousWithinAt

theorem continuousOn_inv_uIcc {x : ℝ} (hx : 2 ≤ x) : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc 2 x) :=
  continuousOn_inv₀.mono fun _ ht => mem_compl_singleton_iff.mpr
    (lt_of_lt_of_le two_pos ((le_min le_rfl hx).trans ht.1)).ne'

/-- 分部积分：∫_2^x Li(t)/t dt = Li(x) log x − (x − 2)。 -/
theorem integral_Li_div {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, Li t / t = Li x * Real.log x - (x - 2) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := Li)
    (u' := fun t => 1 / Real.log t) (v := Real.log) (v' := fun t => t⁻¹) (a := 2) (b := x)
    (fun t ht => hasDerivAt_Li (by have := (le_min le_rfl hx).trans ht.1; linarith))
    (fun t ht => Real.hasDerivAt_log
      (lt_of_lt_of_le two_pos ((le_min le_rfl hx).trans ht.1)).ne')
    (ii_one_div_log (by norm_num) (by linarith)) (continuousOn_inv_uIcc hx).intervalIntegrable
  have h1 : ∫ t in (2 : ℝ)..x, 1 / Real.log t * Real.log t = ∫ t in (2 : ℝ)..x, (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      have h2 : (2 : ℝ) ≤ t := (le_min le_rfl hx).trans ht.1
      exact div_mul_cancel₀ (1 : ℝ) (Real.log_pos (by linarith)).ne'
  rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one, Li_two, zero_mul, sub_zero] at h
  simp_rw [div_eq_mul_inv]
  exact h

theorem primePi_monotone : Monotone primePi := fun _ _ hab =>
  Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_le_floor hab))

/-- 由 π 的误差界得到 θ 的误差界：|θ(x) − x| ≤ 2 + 2C x^β log x（x ≥ 2）。 -/
theorem theta_sub_bound {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hb : ∀ t : ℝ, 2 ≤ t → |primePi t - Li t| ≤ C * t ^ β) {x : ℝ} (hx : 2 ≤ x) :
    |theta x - x| ≤ 2 + 2 * C * x ^ β * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hπi : IntervalIntegrable (fun t => primePi t / t) volume 2 x := by
    have h := primePi_monotone.intervalIntegrable.mul_continuousOn (continuousOn_inv_uIcc hx)
      (μ := volume) (a := 2) (b := x)
    simp_rw [← div_eq_mul_inv] at h
    exact h
  have hLii : IntervalIntegrable (fun t => Li t / t) volume 2 x :=
    ((continuousOn_Li hx).div continuousOn_id fun t ht =>
      (lt_of_lt_of_le two_pos ((le_min le_rfl hx).trans ht.1)).ne').intervalIntegrable
  have hsplit : ∫ t in (2 : ℝ)..x, primePi t / t
      = (∫ t in (2 : ℝ)..x, Li t / t) + ∫ t in (2 : ℝ)..x, (primePi t / t - Li t / t) := by
    rw [← intervalIntegral.integral_add hLii (hπi.sub hLii)]
    congr 1
    ext t
    ring
  have hI : |∫ t in (2 : ℝ)..x, (primePi t / t - Li t / t)| ≤ C * x ^ β * Real.log x := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hx
      (f := fun t => primePi t / t - Li t / t) (g := fun t => C * x ^ β * t⁻¹) (Eventually.of_forall fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        show ‖primePi t / t - Li t / t‖ ≤ C * x ^ β * t⁻¹
        rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos ht0, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ((hb t (by linarith [ht.1])).trans ?_)
          (inv_nonneg.mpr ht0.le)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le ht.2 hβ) hC)
      ((continuousOn_const.mul (continuousOn_inv_uIcc hx)).intervalIntegrable)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_inv_of_pos two_pos hx0]
      at hle
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (Real.rpow_nonneg hx0.le _)))
    exact Real.log_le_log (by linarith) (by linarith)
  have hE := hb x hx
  rw [L04_theta_eq_pi_log_sub_integral hx, hsplit, integral_Li_div hx]
  have expr : primePi x * Real.log x - (Li x * Real.log x - (x - 2)
      + ∫ t in (2 : ℝ)..x, (primePi t / t - Li t / t)) - x
      = (primePi x - Li x) * Real.log x - 2 - ∫ t in (2 : ℝ)..x, (primePi t / t - Li t / t) := by
    ring
  rw [expr]
  have h1 := abs_le.mp hE
  have h2 := abs_le.mp hI
  have h3 := mul_le_mul_of_nonneg_right h1.2 hlog0
  have h4 := mul_le_mul_of_nonneg_right h1.1 hlog0
  refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [h2.1, h2.2, h3, h4]

/-- ψ(x) − θ(x) = Σ_{k ≥ 2} θ(x^{1/k}) ∈ [0, 2√x log x]（x ≥ 2）。 -/
theorem psi_sub_theta_bound {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ psi x - theta x ∧ psi x - theta x ≤ 2 * Real.log x * x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  rw [L06_psi_eq_sum_theta hx1]
  have hK1 : 1 ≤ ⌊Real.logb 2 x⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one, Real.le_logb_iff_rpow_le (by norm_num) hx0, Real.rpow_one]
    exact hx)
  have hmem : 1 ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩
  rw [← Finset.add_sum_erase _ _ hmem, Nat.cast_one, div_one, Real.rpow_one, add_sub_cancel_left]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  constructor
  · exact Finset.sum_nonneg fun k _ => Chebyshev.theta_nonneg _
  have hterm : ∀ k ∈ (Finset.Icc 1 ⌊Real.logb 2 x⌋₊).erase 1,
      theta (x ^ ((1 : ℝ) / k)) ≤ Real.log 4 * x ^ (1 / 2 : ℝ) := by
    intro k hk
    have hk1 := Finset.ne_of_mem_erase hk
    have hk2 : 2 ≤ k := by
      have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)).1
      omega
    refine (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le _)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
      (Real.log_nonneg (by norm_num))
    exact one_div_le_one_div_of_le two_pos (by exact_mod_cast hk2)
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hsum
  have hcard : (((Finset.Icc 1 ⌊Real.logb 2 x⌋₊).erase 1).card : ℝ) ≤ Real.logb 2 x := by
    have h1 : ((Finset.Icc 1 ⌊Real.logb 2 x⌋₊).erase 1).card ≤ ⌊Real.logb 2 x⌋₊ :=
      Finset.card_erase_le.trans (by simp)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.logb_nonneg (by norm_num) hx1))
  have hlogb : Real.logb 2 x * Real.log 2 = Real.log x := by
    rw [Real.logb, div_mul_cancel₀ _ hlog2.ne']
  calc _ ≤ _ := hsum
    _ ≤ Real.logb 2 x * (Real.log 4 * x ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (Real.log_nonneg (by norm_num)) hR0)
    _ = 2 * Real.log x * x ^ (1 / 2 : ℝ) := by
        rw [hlog4, ← hlogb]
        ring

/-- L1（von Koch 一条的充分性）：若对每个 δ > 0 都有 |π(x) − Li(x)| ≤ C x^{1/2+δ}（x ≥ 2），则 RH 成立。
证明：由 Abel 求和（L4）与 Li 的分部积分得 θ 的误差界，加上 ψ − θ = O(√x log x)（L6），
得到 ψ 的误差界，再用 `L01_RH_of_psi_bound`。 -/
theorem L01_RH_of_pi_bound
    (hπ : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |primePi x - Li x| ≤ C * x ^ (1 / 2 + δ)) :
    RiemannHypothesis := by
  refine L01_RH_of_psi_bound fun δ hδ => ?_
  obtain ⟨C, hC⟩ := hπ (δ / 2) (by linarith)
  have hC0 : 0 ≤ C := by
    by_contra hneg
    have hp : 0 < (2 : ℝ) ^ (1 / 2 + δ / 2) := Real.rpow_pos_of_pos two_pos _
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hp
    linarith [(abs_nonneg _).trans (hC 2 le_rfl)]
  refine ⟨(4 + 4 * C) / δ + 2, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  have hX1 : 1 ≤ x ^ (1 / 2 + δ) := Real.one_le_rpow hx (by linarith)
  have hK : 2 ≤ (4 + 4 * C) / δ + 2 := by
    have : 0 ≤ (4 + 4 * C) / δ := div_nonneg (by linarith) hδ.le
    linarith
  rcases lt_or_ge x 2 with hx2 | hx2
  · have h0 : psi x = 0 := Chebyshev.psi_eq_zero_of_lt_two hx2
    rw [h0, zero_sub, abs_neg, abs_of_pos hxpos]
    calc x ≤ 2 * 1 := by linarith
      _ ≤ ((4 + 4 * C) / δ + 2) * x ^ (1 / 2 + δ) :=
          mul_le_mul hK hX1 zero_le_one (by linarith)
  have hθ := theta_sub_bound (by linarith) hC0 hC hx2
  obtain ⟨hψ0, hψ1⟩ := psi_sub_theta_bound hx2
  set L := Real.log x with hLdef
  set P := x ^ (1 / 2 + δ / 2) with hPdef
  set Q := x ^ (δ / 2) with hQdef
  set R := x ^ (1 / 2 : ℝ) with hRdef
  set X := x ^ (1 / 2 + δ) with hXdef
  have hL0 : 0 ≤ L := Real.log_nonneg hx
  have hP0 : 0 ≤ P := Real.rpow_nonneg hxpos.le _
  have hR0 : 0 ≤ R := Real.rpow_nonneg hxpos.le _
  have hL : L * (δ / 2) ≤ Q := (le_div_iff₀ (by linarith)).mp (Real.log_le_rpow_div hxpos.le (by linarith))
  have e1 : P * Q = X := by
    rw [hPdef, hQdef, hXdef, ← Real.rpow_add hxpos]
    ring_nf
  have e2 : R * Q ≤ X := by
    rw [hRdef, hQdef, hXdef, ← Real.rpow_add hxpos]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hS : |psi x - x| ≤ 2 * L * R + (2 + 2 * C * P * L) := by
    have h := abs_le.mp hθ
    have hLR : 0 ≤ L * R := mul_nonneg hL0 hR0
    refine abs_le.mpr ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  have t1 : 2 * L * R * δ ≤ 4 * X := by
    have h := mul_le_mul_of_nonneg_left hL hR0
    nlinarith [h, e2]
  have t2 : 2 * C * P * L * δ ≤ 4 * C * X := by
    have h := mul_le_mul_of_nonneg_left hL (mul_nonneg hC0 hP0)
    have e1' : C * (P * Q) = C * X := by rw [e1]
    nlinarith [h, e1']
  have t3 : 2 * δ ≤ 2 * δ * X := by nlinarith [hX1, hδ]
  have key : δ * |psi x - x| ≤ 4 * X + 4 * C * X + 2 * δ * X := by
    have h := mul_le_mul_of_nonneg_left hS hδ.le
    nlinarith [h, t1, t2, t3]
  have h1 : |psi x - x| - 2 * X ≤ (4 + 4 * C) * X / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith [key]
  calc |psi x - x| ≤ (4 + 4 * C) * X / δ + 2 * X := by linarith
    _ = ((4 + 4 * C) / δ + 2) * X := by ring

end VonKoch

end BookTheorems.Genealogy
