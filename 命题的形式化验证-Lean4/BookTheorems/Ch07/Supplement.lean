import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Normed.Group.FunctionSeries
import BookTheorems.AppD.Supplement

/-!
# 第 7 章　Γ 函数：补充证明（A′ 类）

mathlib 的 `Complex.Gamma` 定义在整个复平面上（极点 0, −1, −2, … 处取约定值 0）。
-/

open Filter Topology
open scoped Nat

namespace BookTheorems.Ch07

/-- 定理 7.4.1（Γ 的全平面亚纯定义）之一：Γ 是整个复平面上的亚纯函数，
在 s ≠ 0, −1, −2, … 处解析，在 s = −n 处不连续（是极点）。 -/
theorem thm_7_4_1 :
    MeromorphicOn Complex.Gamma Set.univ ∧
      (∀ s : ℂ, (∀ m : ℕ, s ≠ -m) → DifferentiableAt ℂ Complex.Gamma s) ∧
      ∀ n : ℕ, ¬ ContinuousAt Complex.Gamma (-n) :=
  ⟨MeromorphicOn.Gamma, Complex.differentiableAt_Gamma, Complex.not_continuousAt_Gamma_neg_nat⟩

/-- 定理 7.4.1 之二：s = −n 是单极点，留数为 (−1)ⁿ/n!，即
s → −n 时 (s + n) Γ(s) → (−1)ⁿ/n!。

极限存在且非零，说明 −n 是单极点、留数等于这个极限。mathlib 只给出 n = 0 的情形，
一般情形由 Γ(s + 1) = s Γ(s) 对 n 归纳得到：(s + n + 1) Γ(s) = (t + n) Γ(t) / s，t = s + 1。 -/
theorem thm_7_4_1_residue (n : ℕ) :
    Tendsto (fun s : ℂ => (s + n) * Complex.Gamma s) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1) ^ n / (n ! : ℂ))) := by
  induction n with
  | zero => simpa using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ n ih =>
    have hn0 : -((n + 1 : ℕ) : ℂ) ≠ 0 := by
      push_cast
      exact neg_ne_zero.mpr (Nat.cast_add_one_ne_zero n)
    -- s ↦ s + 1 把 −(n+1) 的去心邻域映到 −n 的去心邻域
    have hshift : Tendsto (fun s : ℂ => s + 1) (𝓝[≠] (-((n + 1 : ℕ) : ℂ))) (𝓝[≠] (-(n : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h : Tendsto (fun s : ℂ => s + 1) (𝓝[≠] (-((n + 1 : ℕ) : ℂ)))
            (𝓝 (-((n + 1 : ℕ) : ℂ) + 1)) :=
          ((continuous_add_const (1 : ℂ)).tendsto (-((n + 1 : ℕ) : ℂ))).mono_left
            nhdsWithin_le_nhds
        rwa [show -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring] at h
      · filter_upwards [self_mem_nhdsWithin] with s hs h
        have h' : s + 1 = -(n : ℂ) := h
        exact hs (show s = -((n + 1 : ℕ) : ℂ) by push_cast; linear_combination h')
    have hinv : Tendsto (fun s : ℂ => s⁻¹) (𝓝[≠] (-((n + 1 : ℕ) : ℂ)))
        (𝓝 (-((n + 1 : ℕ) : ℂ))⁻¹) :=
      (continuousAt_inv₀ hn0).tendsto.mono_left nhdsWithin_le_nhds
    have h := (ih.comp hshift).mul hinv
    have hval : (-1 : ℂ) ^ n / (n ! : ℂ) * (-((n + 1 : ℕ) : ℂ))⁻¹
        = (-1) ^ (n + 1) / ((n + 1)! : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [hval] at h
    refine h.congr' ?_
    have hne : ∀ᶠ s in 𝓝[≠] (-((n + 1 : ℕ) : ℂ)), s ≠ 0 :=
      (eventually_ne_nhds hn0).filter_mono nhdsWithin_le_nhds
    filter_upwards [hne] with s hs
    simp only [Function.comp_apply]
    rw [Complex.Gamma_add_one s hs, mul_comm s (Complex.Gamma s), mul_assoc, mul_assoc,
      mul_inv_cancel₀ hs, mul_one]
    push_cast
    ring

/-- 推论 7.4.2（移位公式）：对正整数 n，Γ(s + n) = s(s + 1)⋯(s + n − 1) Γ(s)。

在 Γ 的极点之外逐点成立；两边作为亚纯函数相等。n = 0 时右边是空积，结论平凡成立。 -/
theorem cor_7_4_2 (s : ℂ) (hs : ∀ m : ℕ, s ≠ -m) (n : ℕ) :
    Complex.Gamma (s + n) = (∏ k ∈ Finset.range n, (s + k)) * Complex.Gamma s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : s + n ≠ 0 := fun h => hs n (by linear_combination h)
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, ih, Finset.prod_range_succ]
    ring

/-! ## 引理 7.7.5（log Γ 的 Gauss 极限形式）

书中的 log Γ 是割平面 ℂ \ (−∞, 0] 上的一个分支：全纯、指数为 Γ、在正实轴上取实值。
mathlib 没有复的 log Γ，这里把它构造出来：令
L(s) = −[Σ_{k≥1} (Log(1 + s/k) − s/k) + Log s + γs]（Weierstrass 乘积的对数），证明
* Gauss 序列 G_n(s) = s log n + log n! − Σ_{k=0}^{n} Log(s + k) 在割平面上局部一致收敛到 L；
* L 全纯，exp L = Γ，且 L(x) = log Γ(x)（x > 0）；
* 满足这些条件（全纯、exp = Γ、在 1 处为 0）的分支只有 L 一个。

证明与书中相同：G_n(s) = −[Log s + Σ_{k≤n}(Log(1 + s/k) − s/k) + s(H_n − log n)]，
尾项 |Log(1 + s/k) − s/k| ≤ A²/k²（|s| ≤ A，k ≥ 2A，见附录 D 的命题），H_n − log n → γ。 -/

section LogGamma

open Complex

/-- 书中 Gauss 极限里的序列 s log n + log n! − Σ_{k=0}^{n} Log(s + k)。 -/
noncomputable def logGammaSeqC (s : ℂ) (n : ℕ) : ℂ :=
  s * ((Real.log n : ℝ) : ℂ) + ((Real.log (n ! : ℝ) : ℝ) : ℂ)
    - ∑ k ∈ Finset.range (n + 1), Complex.log (s + k)

/-- Weierstrass 对数级数的一般项 Log(1 + s/(k+1)) − s/(k+1)。 -/
noncomputable def wTerm (s : ℂ) (k : ℕ) : ℂ :=
  Complex.log (1 + s / ((k : ℂ) + 1)) - s / ((k : ℂ) + 1)

/-- 割平面上的 log Γ：−[Σ_{k≥1}(Log(1 + s/k) − s/k) + Log s + γs]。 -/
noncomputable def logGammaC (s : ℂ) : ℂ :=
  -(∑' k : ℕ, wTerm s k + (Complex.log s + s * (Real.eulerMascheroniConstant : ℂ)))

lemma add_nat_mem_slitPlane {s : ℂ} (hs : s ∈ slitPlane) (k : ℕ) : s + k ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hs ⊢
  rcases hs with h | h
  · left
    simp only [add_re, natCast_re]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · right
    simpa using h

lemma one_add_div_ne_zero {s : ℂ} (hs : s ∈ slitPlane) (k : ℕ) : 1 + s / ((k : ℂ) + 1) ≠ 0 := by
  have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  intro h
  have e : s + ((k + 1 : ℕ) : ℂ) = (1 + s / ((k : ℂ) + 1)) * ((k : ℂ) + 1) := by
    rw [add_mul, one_mul, div_mul_cancel₀ s hk]
    push_cast
    ring
  rw [h, zero_mul] at e
  exact slitPlane_ne_zero (add_nat_mem_slitPlane hs (k + 1)) e

lemma sum_log_succ (n : ℕ) : ∑ k ∈ Finset.range n, Real.log ((k : ℝ) + 1) = Real.log (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    push_cast
    ring

/-- G_n(s) = −[Σ_{k≤n}(Log(1 + s/k) − s/k) + (Log s + s(H_n − log n))]。 -/
lemma logGammaSeqC_eq {s : ℂ} (hs : s ∈ slitPlane) (n : ℕ) :
    logGammaSeqC s n = -(∑ k ∈ Finset.range n, wTerm s k
      + (Complex.log s + s * ((((harmonic n : ℝ) - Real.log n : ℝ)) : ℂ))) := by
  have hlog : ∀ k : ℕ, Complex.log (s + ((k + 1 : ℕ) : ℂ))
      = ((Real.log ((k : ℝ) + 1) : ℝ) : ℂ) + Complex.log (1 + s / ((k : ℂ) + 1)) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk' : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [← Complex.log_ofReal_mul hk (one_add_div_ne_zero hs k)]
    congr 1
    push_cast
    rw [mul_add, mul_one, mul_div_assoc', mul_div_cancel_left₀ s hk']
    ring
  have hS : ∑ k ∈ Finset.range (n + 1), Complex.log (s + k)
      = Complex.log s + ((Real.log (n ! : ℝ) : ℝ) : ℂ)
        + ∑ k ∈ Finset.range n, Complex.log (1 + s / ((k : ℂ) + 1)) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, add_zero]
    simp only [hlog, Finset.sum_add_distrib, ← Complex.ofReal_sum, sum_log_succ]
    ring
  have hharm : s * ((harmonic n : ℝ) : ℂ) = ∑ k ∈ Finset.range n, s / ((k : ℂ) + 1) := by
    simp only [harmonic]
    push_cast
    rw [Finset.mul_sum]
    simp only [div_eq_mul_inv]
  have hW : ∑ k ∈ Finset.range n, wTerm s k
      = ∑ k ∈ Finset.range n, Complex.log (1 + s / ((k : ℂ) + 1))
        - s * ((harmonic n : ℝ) : ℂ) := by
    rw [hharm, ← Finset.sum_sub_distrib]
    rfl
  rw [logGammaSeqC, hS, hW]
  push_cast
  ring

/-- 尾项级数在紧集上一致收敛（附录 D 的估计 |Log(1 + s/k) − s/k| ≤ A²/k²）。 -/
lemma tendstoUniformlyOn_sum_wTerm {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n s => ∑ k ∈ Finset.range n, wTerm s k)
      (fun s => ∑' k, wTerm s k) atTop K := by
  obtain ⟨A0, hA0⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max A0 1 := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hu : Summable (fun k : ℕ => A ^ 2 / ((k : ℝ) + 1) ^ 2) := by
    have h := ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left (A ^ 2)
    refine h.congr fun k => ?_
    push_cast
    rw [div_eq_mul_inv]
  have hev : ∀ᶠ k in cofinite, ∀ s ∈ K, ‖wTerm s k‖ ≤ A ^ 2 / ((k : ℝ) + 1) ^ 2 := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop ⌈2 * A⌉₊] with k hk s hs
    have hsA : ‖s‖ ≤ A := by
      have : ‖s‖ ≤ A0 := by simpa using hA0 hs
      rw [hA]
      exact this.trans (le_max_left _ _)
    have h2 : 2 * A ≤ ((k + 1 : ℕ) : ℝ) := by
      calc 2 * A ≤ ⌈2 * A⌉₊ := Nat.le_ceil _
        _ ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk.trans (Nat.le_succ k)
    have := BookTheorems.AppD.prop_D_log_estimate hsA h2 (Nat.succ_pos k)
    push_cast at this
    exact this
  have h := tendstoUniformlyOn_tsum_of_cofinite_eventually hu hev
  exact fun v hv => tendsto_finset_range.eventually (h v hv)

/-- Log s + s(H_n − log n) → Log s + γs，在有界集上一致。 -/
lemma tendstoUniformlyOn_harmonic_part {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n s => Complex.log s + s * ((((harmonic n : ℝ) - Real.log n : ℝ)) : ℂ))
      (fun s => Complex.log s + s * (Real.eulerMascheroniConstant : ℂ)) atTop K := by
  obtain ⟨A0, hA0⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max A0 1 := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp Real.tendsto_harmonic_sub_log) (ε / (A + 1))
    (by positivity)] with n hn s hs
  have hsA : ‖s‖ ≤ A := by
    have : ‖s‖ ≤ A0 := by simpa using hA0 hs
    rw [hA]
    exact this.trans (le_max_left _ _)
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
  calc ‖s‖ * dist ((harmonic n : ℝ) - Real.log n) Real.eulerMascheroniConstant
      ≤ A * dist ((harmonic n : ℝ) - Real.log n) Real.eulerMascheroniConstant :=
        mul_le_mul_of_nonneg_right hsA dist_nonneg
    _ < A * (ε / (A + 1)) := mul_lt_mul_of_pos_left hn hApos
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith

lemma differentiableOn_logGammaSeqC (n : ℕ) :
    DifferentiableOn ℂ (fun s => logGammaSeqC s n) slitPlane := by
  intro s hs
  have h : DifferentiableAt ℂ (fun s => logGammaSeqC s n) s := by
    have hsum := DifferentiableAt.sum (u := Finset.range (n + 1))
      (A := fun k y => Complex.log (y + k))
      fun k _ => (differentiableAt_id.add_const _).clog (add_nat_mem_slitPlane hs k)
    rw [Finset.sum_fn] at hsum
    simp only [logGammaSeqC]
    exact ((differentiableAt_id.mul_const _).add_const _).sub hsum
  exact h.differentiableWithinAt

lemma exp_logGammaSeqC {s : ℂ} (hs : s ∈ slitPlane) {n : ℕ} (hn : n ≠ 0) :
    Complex.exp (logGammaSeqC s n) = GammaSeq s n := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfac : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hlogn : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
  have h1 : Complex.exp (s * ((Real.log n : ℝ) : ℂ)) = (n : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hn', hlogn, mul_comm]
  have h2 : Complex.exp ((Real.log (n ! : ℝ) : ℝ) : ℂ) = (n ! : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hfac, Complex.ofReal_natCast]
  have h3 : Complex.exp (∑ k ∈ Finset.range (n + 1), Complex.log (s + k))
      = ∏ k ∈ Finset.range (n + 1), (s + k) := by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun k _ =>
      Complex.exp_log (slitPlane_ne_zero (add_nat_mem_slitPlane hs k))
  rw [logGammaSeqC, GammaSeq, Complex.exp_sub, Complex.exp_add, h1, h2, h3]

/-- 引理 7.7.5（log Γ 的 Gauss 极限形式）：在割平面 ℂ \ (−∞, 0] 上，
G_n(s) = s log n + log n! − Σ_{k=0}^{n} Log(s + k) 局部一致收敛到 log Γ(s)，其中 log Γ 是
割平面上全纯、指数为 Γ、在正实轴上等于实对数 log Γ(x) 的分支。 -/
theorem lem_7_7_5 :
    TendstoLocallyUniformlyOn (fun n s => logGammaSeqC s n) logGammaC atTop slitPlane ∧
      DifferentiableOn ℂ logGammaC slitPlane ∧
      (∀ s ∈ slitPlane, Complex.exp (logGammaC s) = Gamma s) ∧
      (∀ x : ℝ, 0 < x → logGammaC x = ((Real.log (Real.Gamma x) : ℝ) : ℂ)) := by
  -- 局部一致收敛
  have hloc : TendstoLocallyUniformlyOn (fun n s => logGammaSeqC s n) logGammaC atTop
      slitPlane := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitPlane]
    intro K hKs hK
    have h := ((tendstoUniformlyOn_sum_wTerm hK).add (tendstoUniformlyOn_harmonic_part hK)).neg
    refine (h.congr (Eventually.of_forall fun n s hs => ?_)).congr_right fun s _ => ?_
    · simp only [Pi.add_apply, Pi.neg_apply]
      rw [logGammaSeqC_eq (hKs hs) n]
    · simp only [Pi.add_apply, Pi.neg_apply, logGammaC]
  refine ⟨hloc, ?_, ?_, ?_⟩
  · exact hloc.differentiableOn (Eventually.of_forall differentiableOn_logGammaSeqC)
      isOpen_slitPlane
  · intro s hs
    have hT := hloc.tendsto_at hs
    have h1 := (Complex.continuous_exp.tendsto _).comp hT
    refine tendsto_nhds_unique h1 ((GammaSeq_tendsto_Gamma s).congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (exp_logGammaSeqC hs hn).symm
  · intro x hx
    have hT := hloc.tendsto_at (ofReal_mem_slitPlane.mpr hx)
    have hR := (Complex.continuous_ofReal.tendsto _).comp (Real.BohrMollerup.tendsto_log_gamma hx)
    refine tendsto_nhds_unique hT (hR.congr fun n => ?_)
    simp only [Function.comp_apply, logGammaSeqC, Real.BohrMollerup.logGammaSeq]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_log (by positivity)]

lemma Gamma_ne_zero_of_mem_slitPlane {s : ℂ} (hs : s ∈ slitPlane) : Gamma s ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m hm => ?_
  rw [hm, mem_slitPlane_iff] at hs
  simp only [neg_re, natCast_re, neg_im, natCast_im, neg_zero, ne_eq, not_true_eq_false,
    or_false] at hs
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- 引理 7.7.5（续）：分支的唯一性。若 M 在割平面上全纯、exp M = Γ、M(1) = 0，则 M = logGammaC。
即 logGammaC 正是书中选定的 log Γ 分支。 -/
theorem lem_7_7_5_unique {M : ℂ → ℂ} (hM : DifferentiableOn ℂ M slitPlane)
    (hexp : ∀ s ∈ slitPlane, Complex.exp (M s) = Gamma s) (h1 : M 1 = 0) :
    ∀ s ∈ slitPlane, M s = logGammaC s := by
  obtain ⟨-, hL, hLexp, hLreal⟩ := lem_7_7_5
  obtain ⟨g, hg_def⟩ : ∃ g : ℂ → ℂ, g = fun s => M s - logGammaC s := ⟨_, rfl⟩
  have hg : DifferentiableOn ℂ g slitPlane := by rw [hg_def]; exact hM.sub hL
  have hg1 : ∀ s ∈ slitPlane, Complex.exp (g s) = 1 := fun s hs => by
    simp only [hg_def]
    rw [Complex.exp_sub, hexp s hs, hLexp s hs, div_self (Gamma_ne_zero_of_mem_slitPlane hs)]
  have hdg : Set.EqOn (deriv g) 0 slitPlane := by
    intro s hs
    have hd : HasDerivAt g (deriv g s) s :=
      (hg.differentiableAt (isOpen_slitPlane.mem_nhds hs)).hasDerivAt
    have h1' : HasDerivAt (fun z => Complex.exp (g z)) (Complex.exp (g s) * deriv g s) s :=
      hd.cexp
    have h2' : HasDerivAt (fun z => Complex.exp (g z)) 0 s :=
      (hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hs) fun z hz => hg1 z hz)
    have := h1'.unique h2'
    rw [hg1 s hs, one_mul] at this
    exact this
  intro s hs
  have hc := isOpen_slitPlane.is_const_of_deriv_eq_zero (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    hg hdg hs one_mem_slitPlane
  have hL1 : logGammaC 1 = 0 := by
    have := hLreal 1 one_pos
    rw [Real.Gamma_one, Real.log_one] at this
    simpa using this
  rw [hg_def] at hc
  simp only [h1, hL1, sub_zero] at hc
  exact sub_eq_zero.mp hc

end LogGamma

end BookTheorems.Ch07
