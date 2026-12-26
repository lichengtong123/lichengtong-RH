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

/-!
# 谱系图的关系（标注 L1–L34）

谱系图上每个标注对应一条关系。这里把已经形式化的标注写成定理，名字以标注号开头，
陈述尽量与谱系图上的公式一致；证明直接调用各章的定理（地基在 `BookTheorems/ChXX/` 与附录目录）。
各标注的状态（已验证、部分、未验证及原因）见同目录的 `Status.md`。
-/

open scoped ArithmeticFunction.vonMangoldt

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
  have hF0 : ∀ y : ℝ, 1 ≤ y → y < 2 → ((primePi y : ℝ) : ℂ) = 0 := by
    intro y h1 h2
    have hfl : ⌊y⌋₊ = 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by exact_mod_cast h1, by push_cast; linarith⟩
    simp [primePi, hfl]
  have hG : ∀ y : ℝ, 1 ≤ y → ((J y : ℝ) : ℂ) = ∑ k ∈ Finset.Icc 1 (BookTheorems.AppA.nu y),
      1 / (k : ℂ) * ((primePi (y ^ (1 / (k : ℝ))) : ℝ) : ℂ) := by
    intro y hy
    rw [show BookTheorems.AppA.nu y = ⌊Real.logb 2 y⌋₊ from rfl, L03_J_eq_sum_pi (by linarith),
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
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

/-- L4　由 π 表出 θ（Abel 求和）：θ(x) = π(x) log x − ∫_2^x π(t)/t dt（x ≥ 2）。 -/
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

end BookTheorems.Genealogy
