import Mathlib

/-!
# The endpoint `p = 3` for `(1 - z)(1 - F(z))⁻¹`

Let `F(z) = ∑_{k ≥ 1} a_k z^k` with `a_k ≥ 0`, `∑ a_k = 1`, aperiodic in the sense of
Gomilko–Tomilov (Rev. Mat. Iberoam. 37(3) (2021) 1045–1081; arXiv:1701.04357): `F(z) = 1` with `‖z‖ ≤ 1` forces `z = 1`.
Gomilko and Tomilov proved `(1 - z)(1 - F)⁻¹ ∈ L²(𝕋)` for every such `F`, showed that
`L^p` membership fails in general for `p ∈ (3, ∞)`, and left the range `p ∈ (2, 3]` open.

This file proves that membership also fails in general for `p = 3`: there is an aperiodic
`F` of this class with `(1 - e^{iθ}) / (1 - F(e^{iθ})) ∉ L³(-π, π]`
(`exists_aperiodic_not_memLp_three`). The range `p ∈ (2, 3)` is settled in `RenewalCriticalWindow`
(`memLp_of_lt_three`), and weak-`L³` in `RenewalWeakLThreeAndContinuousTime`.

The function is lacunary, `F(z) = ∑_m w_m z^{N_m}` with `N_0 = 1`, `w_0 = 1/2`.
At stage `m`, with `μ = ∑_{j<m} w_j N_j` and `v = w_m`, the points
`t_r = 2π r / (N_m + μ / v)` satisfy an exact cancellation of the first order terms of
`1 - F(e^{iθ})`, so `‖1 - F(e^{iθ})‖ ≤ K t_r²` on `[t_r - t_r² / N_m, t_r + t_r² / N_m]`.
Each such interval contributes at least `c / r` to `∫ ‖R‖³`, and summing over
`r ≤ N_m / 13` gives a harmonic sum (`stage_lintegral_lower_bound`). The stage constants
do not depend on `N_m`, so `N_m` can be chosen to make the stage contribution exceed `m`.
-/

open MeasureTheory Finset Filter Topology
open scoped Real

namespace OperatorTheoryNotes.RenewalCriticalExponentThree

noncomputable section

/-- `ex x = exp(i x)`. -/
def ex (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

lemma norm_ex (x : ℝ) : ‖ex x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma ex_pow (θ : ℝ) (n : ℕ) : ex θ ^ n = ex (n * θ) := by
  unfold ex
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma norm_ex_sub_ex_le (a b : ℝ) : ‖ex a - ex b‖ ≤ |a - b| := by
  have h : ex a - ex b = ex b * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    unfold ex
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_ex, one_mul]
  simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b))

lemma norm_ex_sub_one_le (x : ℝ) : ‖ex x - 1‖ ≤ |x| := by
  have h := norm_ex_sub_ex_le x 0
  simpa [ex] using h

/-- Second order remainder of `exp(i x)`, valid for all real `x`. -/
lemma norm_ex_sub_one_sub_le (x : ℝ) : ‖ex x - 1 - x * Complex.I‖ ≤ 2 * x ^ 2 := by
  by_cases hx : |x| ≤ 1
  · have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
    have h := Complex.norm_exp_sub_one_sub_id_le (x := (x : ℂ) * Complex.I) (by rw [hn]; exact hx)
    rw [hn, sq_abs] at h
    unfold ex
    nlinarith [sq_nonneg x]
  · push Not at hx
    calc ‖ex x - 1 - x * Complex.I‖ ≤ ‖ex x - 1‖ + ‖(x : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ ≤ |x| + |x| := by
          gcongr
          · exact norm_ex_sub_one_le x
          · simp
      _ ≤ 2 * x ^ 2 := by
          rw [← sq_abs x]
          nlinarith

/-! ### Stage quantities -/

/-- `∑_{k<m} w_k N_k`. -/
def stageMean (w : ℕ → ℝ) (N : ℕ → ℕ) (m : ℕ) : ℝ := ∑ k ∈ range m, w k * N k

/-- `∑_{k<m} w_k N_k²`. -/
def stageVar (w : ℕ → ℝ) (N : ℕ → ℕ) (m : ℕ) : ℝ := ∑ k ∈ range m, w k * (N k : ℝ) ^ 2

/-- The finite part `∑_{k ≤ m} w_k (1 - exp(i N_k θ))`. -/
def partialSym (w : ℕ → ℝ) (N : ℕ → ℕ) (m : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ range (m + 1), (w k : ℂ) * (1 - ex (N k * θ))

/-- Harmonic numbers `H_R = ∑_{r<R} 1/(r+1)`. -/
def harm (R : ℕ) : ℝ := ∑ i ∈ range R, 1 / ((i : ℝ) + 1)

lemma stageMean_nonneg {w : ℕ → ℝ} (N : ℕ → ℕ) (m : ℕ) (hw : ∀ k, 0 ≤ w k) :
    0 ≤ stageMean w N m :=
  sum_nonneg fun k _ => mul_nonneg (hw k) (Nat.cast_nonneg _)

lemma stageVar_nonneg {w : ℕ → ℝ} (N : ℕ → ℕ) (m : ℕ) (hw : ∀ k, 0 ≤ w k) :
    0 ≤ stageVar w N m :=
  sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)

/-- Exact cancellation of the first order terms at a resonance point
`(N_m + μ / v) t = 2π (r + 1)`. -/
lemma norm_partialSym_center_le (w : ℕ → ℝ) (N : ℕ → ℕ) (m r : ℕ) (t : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hv : 0 < w m)
    (ht : ((N m : ℝ) + stageMean w N m / w m) * t = 2 * π * (r + 1)) :
    ‖partialSym w N m t‖ ≤
      2 * stageVar w N m * t ^ 2 + 2 * stageMean w N m ^ 2 * t ^ 2 / w m := by
  set μ := stageMean w N m with hμdef
  set v := w m with hvdef
  set α := μ * t / v with hαdef
  have hNt : (N m : ℝ) * t = 2 * π * (r + 1) - α := by
    have h1 : (N m : ℝ) * t + μ / v * t = 2 * π * (r + 1) := by rw [← add_mul]; exact ht
    have h2 : α = μ / v * t := by rw [hαdef]; ring
    linarith
  have hex : ex ((N m : ℝ) * t) = ex (-α) := by
    unfold ex
    rw [hNt]
    have : ((2 * π * (r + 1) - α : ℝ) : ℂ) * Complex.I
        = ((-α : ℝ) : ℂ) * Complex.I + ((r + 1 : ℕ) : ℂ) * (2 * π * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  set E : ℝ → ℂ := fun x => ex x - 1 - x * Complex.I with hE
  have hterm : ∀ k, (w k : ℂ) * (1 - ex (N k * t)) =
      -((w k : ℂ) * E (N k * t)) - Complex.I * ((w k * (N k * t) : ℝ) : ℂ) := by
    intro k; simp only [hE]; push_cast; ring
  have hlast : (v : ℂ) * (1 - ex (-α)) = -((v : ℂ) * E (-α)) + Complex.I * ((v * α : ℝ) : ℂ) := by
    simp only [hE]; push_cast; ring
  have hsumreal : ∑ k ∈ range m, w k * (N k * t) = v * α := by
    have : ∑ k ∈ range m, w k * (N k * t) = μ * t := by
      rw [hμdef, stageMean, sum_mul]; exact sum_congr rfl fun k _ => by ring
    rw [this, hαdef]; field_simp
  have hS : partialSym w N m t = -(∑ k ∈ range m, (w k : ℂ) * E (N k * t) + (v : ℂ) * E (-α)) := by
    unfold partialSym
    rw [sum_range_succ, hex, hlast, sum_congr rfl fun k _ => hterm k, sum_sub_distrib,
      sum_neg_distrib, ← mul_sum, ← Complex.ofReal_sum, hsumreal]
    ring
  rw [hS, norm_neg]
  calc ‖∑ k ∈ range m, (w k : ℂ) * E (N k * t) + (v : ℂ) * E (-α)‖
      ≤ ∑ k ∈ range m, ‖(w k : ℂ) * E (N k * t)‖ + ‖(v : ℂ) * E (-α)‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ ∑ k ∈ range m, w k * (2 * ((N k : ℝ) * t) ^ 2) + v * (2 * (-α) ^ 2) := by
        gcongr with k hk
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw k)]
          exact mul_le_mul_of_nonneg_left (norm_ex_sub_one_sub_le _) (hw k)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.le]
          exact mul_le_mul_of_nonneg_left (norm_ex_sub_one_sub_le _) hv.le
    _ = 2 * stageVar w N m * t ^ 2 + 2 * μ ^ 2 * t ^ 2 / v := by
        rw [stageVar, mul_sum, sum_mul, hαdef]
        congr 1
        · exact sum_congr rfl fun k _ => by ring
        · field_simp

/-- Lipschitz bound for the finite part. -/
lemma norm_partialSym_sub_le (w : ℕ → ℝ) (N : ℕ → ℕ) (m : ℕ) (θ t : ℝ) (hw : ∀ k, 0 ≤ w k) :
    ‖partialSym w N m θ - partialSym w N m t‖ ≤
      (stageMean w N m + w m * N m) * |θ - t| := by
  unfold partialSym
  rw [← sum_sub_distrib]
  calc ‖∑ k ∈ range (m + 1), ((w k : ℂ) * (1 - ex (N k * θ)) - (w k : ℂ) * (1 - ex (N k * t)))‖
      ≤ ∑ k ∈ range (m + 1), ‖(w k : ℂ) * (1 - ex (N k * θ)) - (w k : ℂ) * (1 - ex (N k * t))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ range (m + 1), w k * N k * |θ - t| := by
        gcongr with k hk
        rw [← mul_sub, show (1 - ex (N k * θ)) - (1 - ex (N k * t)) = ex (N k * t) - ex (N k * θ)
          by ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw k), mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_ex_sub_ex_le _ _).trans (le_of_eq ?_)) (hw k)
        rw [← mul_sub, abs_mul, Nat.abs_cast, abs_sub_comm]
    _ = (stageMean w N m + w m * N m) * |θ - t| := by
        rw [← sum_mul, sum_range_succ, stageMean]

/-- Pointwise bound on a resonance interval. -/
lemma norm_le_on_resonance (w : ℕ → ℝ) (N : ℕ → ℕ) (m r : ℕ) (F : ℝ → ℂ) (T K : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hv : 0 < w m) (hv1 : w m ≤ 1) (hM : 0 < N m)
    (hμ : stageMean w N m ≤ w m * N m)
    (hK : 2 * stageVar w N m + 2 * stageMean w N m ^ 2 / w m + 3 ≤ K)
    (hT : 2 * T ≤ (2 * π / (N m + stageMean w N m / w m)) ^ 2)
    (hF : ∀ θ, ‖F θ - partialSym w N m θ‖ ≤ 2 * T) (θ : ℝ)
    (hθ : |θ - (r + 1) * (2 * π / (N m + stageMean w N m / w m))| ≤
      ((r + 1) * (2 * π / (N m + stageMean w N m / w m))) ^ 2 / N m) :
    ‖F θ‖ ≤ K * ((r + 1) * (2 * π / (N m + stageMean w N m / w m))) ^ 2 := by
  set μ := stageMean w N m with hμdef
  set σ := stageVar w N m with hσdef
  set v := w m with hvdef
  set M : ℝ := (N m : ℝ) with hMdef
  have hM' : (0 : ℝ) < M := by rw [hMdef]; exact_mod_cast hM
  have hμ0 : 0 ≤ μ := stageMean_nonneg N m hw
  have hden : 0 < M + μ / v := by positivity
  set h := 2 * π / (M + μ / v) with hhdef
  have hh : 0 < h := by positivity
  set t := ((r : ℝ) + 1) * h with htdef
  have hht : h ≤ t := by
    rw [htdef]; nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have ht : ((N m : ℝ) + μ / v) * t = 2 * π * (r + 1) := by
    rw [htdef, hhdef]; field_simp; rw [hMdef]; ring
  have hc := norm_partialSym_center_le w N m r t hw hv ht
  have hl := norm_partialSym_sub_le w N m θ t hw
  have h2T : 2 * T ≤ t ^ 2 := hT.trans (pow_le_pow_left₀ hh.le hht 2)
  have hlip : (μ + v * M) * |θ - t| ≤ 2 * t ^ 2 := by
    have h1 : μ + v * M ≤ 2 * v * M := by linarith
    calc (μ + v * M) * |θ - t| ≤ (2 * v * M) * (t ^ 2 / M) :=
          mul_le_mul h1 hθ (abs_nonneg _) (by positivity)
      _ = 2 * v * t ^ 2 := by field_simp
      _ ≤ 2 * t ^ 2 := by nlinarith [sq_nonneg t]
  have hσ0 : 0 ≤ σ := stageVar_nonneg N m hw
  calc ‖F θ‖ = ‖(F θ - partialSym w N m θ) + (partialSym w N m θ - partialSym w N m t)
        + partialSym w N m t‖ := by ring_nf
    _ ≤ ‖F θ - partialSym w N m θ‖ + ‖partialSym w N m θ - partialSym w N m t‖
        + ‖partialSym w N m t‖ := norm_add₃_le
    _ ≤ t ^ 2 + 2 * t ^ 2 + (2 * σ * t ^ 2 + 2 * μ ^ 2 * t ^ 2 / v) := by
        gcongr
        · exact (hF θ).trans h2T
        · exact hl.trans hlip
    _ = (2 * σ + 2 * μ ^ 2 / v + 3) * t ^ 2 := by field_simp; ring
    _ ≤ K * t ^ 2 := by gcongr


/-- One stage of the construction: the resonance intervals of stage `m` contribute at least
`(π⁴ K³)⁻¹ H_{⌊N_m / 13⌋}` to `∫_0^π ‖(1 - e^{iθ}) / F(θ)‖³`. Here `F` is any function within
`2T` of the finite part `∑_{k ≤ m} w_k (1 - e^{i N_k θ})` and nonvanishing on `(0, π)`. -/
theorem stage_lintegral_lower_bound (w : ℕ → ℝ) (N : ℕ → ℕ) (m : ℕ) (F : ℝ → ℂ) (T K : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hv : 0 < w m) (hv1 : w m ≤ 1) (hM : 0 < N m)
    (hμ : stageMean w N m ≤ w m * N m)
    (hK : 2 * stageVar w N m + 2 * stageMean w N m ^ 2 / w m + 3 ≤ K)
    (hT : 2 * T ≤ (2 * π / (N m + stageMean w N m / w m)) ^ 2)
    (hF : ∀ θ, ‖F θ - partialSym w N m θ‖ ≤ 2 * T)
    (hF0 : ∀ θ, 0 < θ → θ < π → F θ ≠ 0) :
    ENNReal.ofReal (1 / (π ^ 4 * K ^ 3) * harm (N m / 13)) ≤
      ∫⁻ θ in Set.Ioo 0 π, ENNReal.ofReal ((‖1 - ex θ‖ / ‖F θ‖) ^ 3) := by
  set μ := stageMean w N m with hμdef
  set v := w m with hvdef
  set M : ℝ := (N m : ℝ) with hMdef
  have hM' : (0 : ℝ) < M := by rw [hMdef]; exact_mod_cast hM
  have hμ0 : 0 ≤ μ := stageMean_nonneg N m hw
  have hσ0 : 0 ≤ stageVar w N m := stageVar_nonneg N m hw
  have hK3 : 3 ≤ K := by
    have : 0 ≤ 2 * μ ^ 2 / v := by positivity
    linarith
  have hK0 : 0 < K := by linarith
  have hden : 0 < M + μ / v := by positivity
  set h := 2 * π / (M + μ / v) with hhdef
  have hh : 0 < h := by positivity
  have hh_up : h ≤ 2 * π / M := by
    rw [hhdef]
    apply div_le_div_of_nonneg_left (by positivity) hM'
    linarith [div_nonneg hμ0 hv.le]
  have hh_lo : π / M ≤ h := by
    rw [hhdef, div_le_div_iff₀ hM' hden]
    have : μ / v ≤ M := by rw [div_le_iff₀ hv]; linarith
    nlinarith [Real.pi_pos]
  set R := N m / 13 with hRdef
  set tt : ℕ → ℝ := fun r => ((r : ℝ) + 1) * h with htt
  set η : ℕ → ℝ := fun r => tt r ^ 2 / M with hη
  have htt_pos : ∀ r, 0 < tt r := fun r => by simp only [htt]; positivity
  have htt_le : ∀ r ∈ range R, tt r ≤ 1 / 2 := by
    intro r hr
    have hr' : ((r : ℝ) + 1) * 13 ≤ M := by
      have : (r + 1) * 13 ≤ N m := (Nat.le_div_iff_mul_le (by norm_num)).1 (mem_range.1 hr)
      rw [hMdef]; exact_mod_cast this
    have hpi := Real.pi_lt_d2
    calc tt r = ((r : ℝ) + 1) * h := rfl
      _ ≤ ((r : ℝ) + 1) * (2 * π / M) := by gcongr
      _ = 2 * π * (((r : ℝ) + 1) / M) := by ring
      _ ≤ 2 * π * (1 / 13) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_div_iff₀ hM' (by norm_num)]
          linarith
      _ ≤ 1 / 2 := by nlinarith
  have hη_le : ∀ r ∈ range R, η r ≤ tt r / 2 := by
    intro r hr
    have h1 := htt_le r hr
    have h0 := htt_pos r
    have hM1 : (1 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hM
    simp only [hη]
    rw [div_le_iff₀ hM']
    nlinarith
  have hη_le' : ∀ r ∈ range R, η r ≤ 1 / (4 * M) := by
    intro r hr
    have h1 := htt_le r hr
    have h0 := htt_pos r
    simp only [hη]
    rw [div_le_div_iff₀ hM' (by positivity)]
    have h2 : tt r ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 4 * M)]
  -- pointwise lower bound on each resonance interval
  have hpt : ∀ r ∈ range R, ∀ θ ∈ Set.Icc (tt r - η r) (tt r + η r),
      ENNReal.ofReal (1 / (π ^ 3 * K ^ 3 * tt r ^ 3)) ≤
        ENNReal.ofReal ((‖1 - ex θ‖ / ‖F θ‖) ^ 3) := by
    intro r hr θ hθ
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hθ1, hθ2⟩ := hθ
    have ht0 := htt_pos r
    have ht1 := htt_le r hr
    have he := hη_le r hr
    have hθpos : tt r / 2 ≤ θ := by linarith
    have hθ0 : 0 < θ := by linarith
    have hθpi : θ ≤ π / 2 := by linarith [Real.pi_gt_three]
    have habs : |θ - ((r : ℝ) + 1) * (2 * π / (N m + stageMean w N m / w m))| ≤
        (((r : ℝ) + 1) * (2 * π / (N m + stageMean w N m / w m))) ^ 2 / N m := by
      rw [abs_le]
      change -(tt r ^ 2 / M) ≤ θ - tt r ∧ θ - tt r ≤ tt r ^ 2 / M
      constructor <;> linarith
    have hFle := norm_le_on_resonance w N m r F T K hw hv hv1 hM hμ hK hT hF θ habs
    change ‖F θ‖ ≤ K * tt r ^ 2 at hFle
    have hFpos : 0 < ‖F θ‖ := norm_pos_iff.2 (hF0 θ hθ0 (by linarith [Real.pi_gt_three]))
    have hsin : tt r / π ≤ ‖1 - ex θ‖ := by
      have h1 : |(1 - ex θ).im| ≤ ‖1 - ex θ‖ := Complex.abs_im_le_norm _
      have h2 : (1 - ex θ).im = -Real.sin θ := by
        simp [ex, Complex.exp_ofReal_mul_I_im]
      have h3 := Real.mul_le_sin hθ0.le hθpi
      rw [h2, abs_neg] at h1
      have h4 : 0 ≤ Real.sin θ := by
        have : 0 ≤ 2 / π * θ := by positivity
        linarith
      rw [abs_of_nonneg h4] at h1
      have : tt r / π ≤ 2 / π * θ := by
        rw [div_le_iff₀ Real.pi_pos]
        field_simp
        linarith
      linarith
    have hratio : 1 / (π * K * tt r) ≤ ‖1 - ex θ‖ / ‖F θ‖ := by
      rw [div_le_div_iff₀ (by positivity) hFpos]
      calc 1 * ‖F θ‖ ≤ K * tt r ^ 2 := by rw [one_mul]; exact hFle
        _ = tt r / π * (π * K * tt r) := by field_simp
        _ ≤ ‖1 - ex θ‖ * (π * K * tt r) := by gcongr
    calc 1 / (π ^ 3 * K ^ 3 * tt r ^ 3) = (1 / (π * K * tt r)) ^ 3 := by field_simp
      _ ≤ (‖1 - ex θ‖ / ‖F θ‖) ^ 3 := by gcongr
  -- integral over each resonance interval
  have hint : ∀ r ∈ range R, ENNReal.ofReal (1 / (π ^ 4 * K ^ 3) * (1 / ((r : ℝ) + 1))) ≤
      ∫⁻ θ in Set.Icc (tt r - η r) (tt r + η r), ENNReal.ofReal ((‖1 - ex θ‖ / ‖F θ‖) ^ 3) := by
    intro r hr
    have ht0 := htt_pos r
    have hlen : 1 / (π ^ 4 * K ^ 3) * (1 / ((r : ℝ) + 1)) ≤
        1 / (π ^ 3 * K ^ 3 * tt r ^ 3) * ((tt r + η r) - (tt r - η r)) := by
      have htM : tt r * M ≤ 2 * π * ((r : ℝ) + 1) := by
        calc tt r * M = ((r : ℝ) + 1) * h * M := rfl
          _ ≤ ((r : ℝ) + 1) * (2 * π / M) * M := by gcongr
          _ = 2 * π * ((r : ℝ) + 1) := by field_simp
      have e1 : (tt r + η r) - (tt r - η r) = 2 * tt r ^ 2 / M := by simp only [hη]; ring
      rw [e1, show 1 / (π ^ 3 * K ^ 3 * tt r ^ 3) * (2 * tt r ^ 2 / M)
          = 2 / (π ^ 3 * K ^ 3 * (tt r * M)) by field_simp,
        show 1 / (π ^ 4 * K ^ 3) * (1 / ((r : ℝ) + 1))
          = 2 / (π ^ 3 * K ^ 3 * (2 * π * ((r : ℝ) + 1))) by field_simp]
      gcongr
    calc ENNReal.ofReal (1 / (π ^ 4 * K ^ 3) * (1 / ((r : ℝ) + 1)))
        ≤ ENNReal.ofReal (1 / (π ^ 3 * K ^ 3 * tt r ^ 3) * ((tt r + η r) - (tt r - η r))) :=
          ENNReal.ofReal_le_ofReal hlen
      _ = ENNReal.ofReal (1 / (π ^ 3 * K ^ 3 * tt r ^ 3)) *
            volume (Set.Icc (tt r - η r) (tt r + η r)) := by
          rw [Real.volume_Icc, ENNReal.ofReal_mul (by positivity)]
      _ = ∫⁻ _ in Set.Icc (tt r - η r) (tt r + η r),
            ENNReal.ofReal (1 / (π ^ 3 * K ^ 3 * tt r ^ 3)) := (setLIntegral_const _ _).symm
      _ ≤ _ := lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2
            (Eventually.of_forall fun θ hθ => hpt r hr θ hθ))
  -- disjointness
  have key : ∀ a b, a ∈ range R → b ∈ range R → a < b → tt a + η a < tt b - η b := by
    intro a b ha hb hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h1 : h ≤ tt b - tt a := by simp only [htt]; nlinarith
    have ha2 := hη_le' a ha
    have hb2 := hη_le' b hb
    have h3 : 1 / (4 * M) + 1 / (4 * M) < π / M := by
      rw [← add_div, div_lt_div_iff₀ (by positivity) hM']
      nlinarith [Real.pi_gt_three]
    linarith
  have hdisj : (↑(range R) : Set ℕ).PairwiseDisjoint
      (fun r => Set.Icc (tt r - η r) (tt r + η r)) := by
    intro r hr s hs hrs
    have hr' := Finset.mem_coe.1 hr
    have hs' := Finset.mem_coe.1 hs
    show Disjoint _ _
    rcases lt_or_gt_of_ne hrs with hlt | hlt
    · exact Set.disjoint_left.2 fun x hx1 hx2 => by
        have := key r s hr' hs' hlt
        linarith [hx1.2, hx2.1]
    · exact Set.disjoint_left.2 fun x hx1 hx2 => by
        have := key s r hs' hr' hlt
        linarith [hx1.1, hx2.2]
  have hsub : (⋃ r ∈ range R, Set.Icc (tt r - η r) (tt r + η r)) ⊆ Set.Ioo 0 π := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨r, hr, hx1, hx2⟩ := hx
    have := htt_pos r
    have := htt_le r hr
    have := hη_le r hr
    constructor
    · linarith
    · linarith [Real.pi_gt_three]
  calc ENNReal.ofReal (1 / (π ^ 4 * K ^ 3) * harm R)
      = ∑ r ∈ range R, ENNReal.ofReal (1 / (π ^ 4 * K ^ 3) * (1 / ((r : ℝ) + 1))) := by
        rw [harm, mul_sum, ENNReal.ofReal_sum_of_nonneg (fun r _ => by positivity)]
    _ ≤ ∑ r ∈ range R, ∫⁻ θ in Set.Icc (tt r - η r) (tt r + η r),
          ENNReal.ofReal ((‖1 - ex θ‖ / ‖F θ‖) ^ 3) := sum_le_sum hint
    _ = ∫⁻ θ in ⋃ r ∈ range R, Set.Icc (tt r - η r) (tt r + η r),
          ENNReal.ofReal ((‖1 - ex θ‖ / ‖F θ‖) ^ 3) :=
        (lintegral_biUnion_finset hdisj (fun _ _ => measurableSet_Icc) _).symm
    _ ≤ _ := lintegral_mono_set hsub


/-! ### Lacunary series -/

/-- The lacunary power series `F(z) = ∑_k w_k z^{N_k}`. -/
def lacunary (w : ℕ → ℝ) (N : ℕ → ℕ) (z : ℂ) : ℂ := ∑' k, (w k : ℂ) * z ^ N k

lemma summable_lacunary {w : ℕ → ℝ} (N : ℕ → ℕ) (hw : ∀ k, 0 ≤ w k) (hs : Summable w)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : Summable fun k => (w k : ℂ) * z ^ N k :=
  Summable.of_norm_bounded hs fun k => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw k), norm_pow]
    exact mul_le_of_le_one_right (hw k) (pow_le_one₀ (norm_nonneg _) hz)

lemma hasSum_one_sub_lacunary {w : ℕ → ℝ} (N : ℕ → ℕ) (hw : ∀ k, 0 ≤ w k) (hs : HasSum w 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k => (w k : ℂ) * (1 - z ^ N k)) (1 - lacunary w N z) := by
  have h1 : HasSum (fun k => (w k : ℂ)) 1 := by
    have := Complex.hasSum_ofReal.2 hs
    simpa using this
  have := h1.sub (summable_lacunary N hw hs.summable hz).hasSum
  simpa [mul_sub, lacunary] using this

lemma norm_one_sub_lacunary_sub_partialSym_le {w : ℕ → ℝ} (N : ℕ → ℕ) (hw : ∀ k, 0 ≤ w k)
    (hs : HasSum w 1) (m : ℕ) (θ : ℝ) :
    ‖(1 - lacunary w N (ex θ)) - partialSym w N m θ‖ ≤
      2 * (1 - ∑ k ∈ range (m + 1), w k) := by
  have hz : ‖ex θ‖ ≤ 1 := (norm_ex θ).le
  have H := hasSum_one_sub_lacunary N hw hs hz
  have hpart : partialSym w N m θ = ∑ k ∈ range (m + 1), (w k : ℂ) * (1 - ex θ ^ N k) := by
    unfold partialSym
    exact sum_congr rfl fun k _ => by rw [ex_pow]
  have Htail := (hasSum_nat_add_iff' (m + 1)).2 H
  rw [hpart, ← Htail.tsum_eq]
  have hg : HasSum (fun i => 2 * w (i + (m + 1))) (2 * (1 - ∑ k ∈ range (m + 1), w k)) :=
    ((hasSum_nat_add_iff' (m + 1)).2 hs).mul_left 2
  refine tsum_of_norm_bounded hg fun i => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hw _)
  calc ‖1 - ex θ ^ N (i + (m + 1))‖ ≤ ‖(1 : ℂ)‖ + ‖ex θ ^ N (i + (m + 1))‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, norm_ex]; norm_num

/-- Aperiodicity on the closed unit disc: if `N_0 = 1` carries positive mass, then
`F(z) = 1` with `‖z‖ ≤ 1` forces `z = 1`. -/
lemma eq_one_of_lacunary_eq_one {w : ℕ → ℝ} {N : ℕ → ℕ} (hw : ∀ k, 0 ≤ w k)
    (hs : HasSum w 1) (h0 : N 0 = 1) (hw0 : 0 < w 0) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hF : lacunary w N z = 1) : z = 1 := by
  have H := Complex.hasSum_re (hasSum_one_sub_lacunary N hw hs hz)
  rw [hF, sub_self, Complex.zero_re] at H
  have hre : ∀ k, 0 ≤ ((w k : ℂ) * (1 - z ^ N k)).re := by
    intro k
    rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
    apply mul_nonneg (hw k)
    have h1 := Complex.re_le_norm (z ^ N k)
    rw [norm_pow] at h1
    have h2 := pow_le_one₀ (n := N k) (norm_nonneg z) hz
    linarith
  have h := le_hasSum H 0 (fun j _ => hre j)
  rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, h0, pow_one] at h
  have hz1 : 1 ≤ z.re := by nlinarith
  have hre1 : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  have hnorm : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h2 := Complex.sq_norm z
    rw [Complex.normSq_apply] at h2
    nlinarith [norm_nonneg z]
  apply Complex.ext
  · simp; linarith
  · simp; nlinarith

/-! ### The recursive construction -/

lemma exists_next_freq (N : ℕ) (a c : ℝ) :
    ∃ M : ℕ, N < M ∧ a ≤ M ∧ (0 < c → (N : ℝ) ≤ c * harm (M / 13)) := by
  by_cases hc : 0 < c
  · obtain ⟨R0, hR0⟩ := eventually_atTop.1
      ((tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop) (N / c))
    refine ⟨max (max (N + 1) ⌈a⌉₊) (13 * R0), ?_, ?_, fun _ => ?_⟩
    · exact lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_of_le_left (le_max_left _ _))
    · exact (Nat.le_ceil a).trans (by exact_mod_cast le_max_of_le_left (le_max_right _ _))
    · have hR : R0 ≤ max (max (N + 1) ⌈a⌉₊) (13 * R0) / 13 :=
        (Nat.le_div_iff_mul_le (by norm_num)).2 (by rw [mul_comm]; exact le_max_right _ _)
      have := (div_le_iff₀ hc).1 (hR0 _ hR)
      unfold harm
      linarith
  · exact ⟨max (N + 1) ⌈a⌉₊, lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _),
      (Nat.le_ceil a).trans (by exact_mod_cast le_max_right _ _), fun h => absurd h hc⟩

/-- The constant `(π⁴ K³)⁻¹` with `K = 2σ + 4μ²/T + 3`. -/
def stepConst (T μ σ : ℝ) : ℝ := 1 / (π ^ 4 * (2 * σ + 4 * μ ^ 2 / T + 3) ^ 3)

/-- Next frequency of the construction. -/
def nextFreq (N : ℕ) (T μ σ : ℝ) : ℕ :=
  Classical.choose (exists_next_freq N (2 * μ / T) (stepConst T μ σ))

lemma nextFreq_spec (N : ℕ) (T μ σ : ℝ) :
    N < nextFreq N T μ σ ∧ 2 * μ / T ≤ nextFreq N T μ σ ∧
      (0 < stepConst T μ σ → (N : ℝ) ≤ stepConst T μ σ * harm (nextFreq N T μ σ / 13)) :=
  Classical.choose_spec (exists_next_freq N (2 * μ / T) (stepConst T μ σ))

/-- Next tail mass of the construction. -/
def nextTail (T μ : ℝ) (M : ℕ) : ℝ := min (T / 2) ((2 * π / (M + 2 * |μ| / T)) ^ 2 / 2)

/-- One step on the state `(N, T, μ, σ)`: frequency, tail mass, first and second moments. -/
def step (s : ℕ × ℝ × ℝ × ℝ) : ℕ × ℝ × ℝ × ℝ :=
  (nextFreq s.1 s.2.1 s.2.2.1 s.2.2.2,
    nextTail s.2.1 s.2.2.1 (nextFreq s.1 s.2.1 s.2.2.1 s.2.2.2),
    s.2.2.1 + (s.2.1 - nextTail s.2.1 s.2.2.1 (nextFreq s.1 s.2.1 s.2.2.1 s.2.2.2)) *
      (nextFreq s.1 s.2.1 s.2.2.1 s.2.2.2 : ℝ),
    s.2.2.2 + (s.2.1 - nextTail s.2.1 s.2.2.1 (nextFreq s.1 s.2.1 s.2.2.1 s.2.2.2)) *
      (nextFreq s.1 s.2.1 s.2.2.1 s.2.2.2 : ℝ) ^ 2)

/-- The states of the construction. -/
def state : ℕ → ℕ × ℝ × ℝ × ℝ
  | 0 => (1, 1 / 2, 1 / 2, 1 / 2)
  | n + 1 => step (state n)

/-- Frequencies `N_n`. -/
def freq (n : ℕ) : ℕ := (state n).1

/-- Tail masses `T_n = ∑_{k > n} w_k`. -/
def tailMass (n : ℕ) : ℝ := (state n).2.1

/-- Weights `w_0 = 1/2`, `w_{n+1} = T_n - T_{n+1}`. -/
def weight : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => tailMass n - tailMass (n + 1)

lemma freq_zero : freq 0 = 1 := rfl

lemma tailMass_zero : tailMass 0 = 1 / 2 := rfl

lemma freq_succ (n : ℕ) :
    freq (n + 1) = nextFreq (freq n) (tailMass n) (state n).2.2.1 (state n).2.2.2 := rfl

lemma tailMass_succ (n : ℕ) :
    tailMass (n + 1) = nextTail (tailMass n) (state n).2.2.1 (freq (n + 1)) := rfl

lemma tailMass_pos (n : ℕ) : 0 < tailMass n := by
  induction n with
  | zero => rw [tailMass_zero]; norm_num
  | succ n ih =>
    rw [tailMass_succ, nextTail]
    have hden : 0 < (freq (n + 1) : ℝ) + 2 * |(state n).2.2.1| / tailMass n := by
      have : 0 < freq (n + 1) := lt_of_le_of_lt (Nat.zero_le _) (by
        rw [freq_succ]; exact (nextFreq_spec _ _ _ _).1)
      have h1 : (0 : ℝ) < freq (n + 1) := by exact_mod_cast this
      positivity
    exact lt_min (by linarith) (by positivity)

lemma tailMass_succ_le (n : ℕ) : tailMass (n + 1) ≤ tailMass n / 2 := by
  rw [tailMass_succ, nextTail]; exact min_le_left _ _

lemma tailMass_le (n : ℕ) : tailMass n ≤ (1 / 2) ^ (n + 1) := by
  induction n with
  | zero => rw [tailMass_zero]; norm_num
  | succ n ih =>
    calc tailMass (n + 1) ≤ tailMass n / 2 := tailMass_succ_le n
      _ ≤ (1 / 2) ^ (n + 1) / 2 := by gcongr
      _ = (1 / 2) ^ (n + 1 + 1) := by ring

lemma weight_succ_ge (n : ℕ) : tailMass n / 2 ≤ weight (n + 1) := by
  have := tailMass_succ_le n
  simp only [weight]; linarith

lemma weight_succ_le (n : ℕ) : weight (n + 1) ≤ tailMass n := by
  have := tailMass_pos (n + 1)
  simp only [weight]; linarith

lemma weight_pos (n : ℕ) : 0 < weight n := by
  cases n with
  | zero => simp only [weight]; norm_num
  | succ n => exact lt_of_lt_of_le (by linarith [tailMass_pos n]) (weight_succ_ge n)

lemma sum_weight (n : ℕ) : ∑ k ∈ range (n + 1), weight k = 1 - tailMass n := by
  induction n with
  | zero => simp [weight, tailMass_zero]; norm_num
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [weight]
    ring

lemma hasSum_weight : HasSum weight 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => (weight_pos k).le)]
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [sum_weight]
  have h : Tendsto tailMass atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (tailMass_pos n).le) tailMass_le ?_
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    exact (tendsto_add_atTop_iff_nat 1).2 this
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

lemma freq_strictMono : StrictMono freq :=
  strictMono_nat_of_lt_succ fun n => by rw [freq_succ]; exact (nextFreq_spec _ _ _ _).1

lemma mean_eq (n : ℕ) : (state n).2.2.1 = stageMean weight freq (n + 1) := by
  induction n with
  | zero => simp [stageMean, state, weight, freq]
  | succ n ih =>
    rw [stageMean, sum_range_succ, ← stageMean, ← ih]
    simp only [weight]
    rw [tailMass_succ, freq_succ]
    rfl

lemma var_eq (n : ℕ) : (state n).2.2.2 = stageVar weight freq (n + 1) := by
  induction n with
  | zero => simp [stageVar, state, weight, freq]
  | succ n ih =>
    rw [stageVar, sum_range_succ, ← stageVar, ← ih]
    simp only [weight]
    rw [tailMass_succ, freq_succ]
    rfl


lemma weight_nonneg (k : ℕ) : 0 ≤ weight k := (weight_pos k).le

/-! ### Main results -/

/-- For the constructed lacunary `F`, `∫_0^π ‖(1 - e^{iθ}) / (1 - F(e^{iθ}))‖³ dθ = ∞`. -/
theorem lintegral_cube_eq_top :
    ∫⁻ θ in Set.Ioo 0 π,
      ENNReal.ofReal ((‖1 - ex θ‖ / ‖1 - lacunary weight freq (ex θ)‖) ^ 3) = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨n, hn⟩ := exists_nat_ge (r : ℝ)
  set T := tailMass n with hTdef
  set μ := (state n).2.2.1 with hμdef
  set σ := (state n).2.2.2 with hσdef
  set M := freq (n + 1) with hMdef
  set v := weight (n + 1) with hvdef
  have hT0 : 0 < T := tailMass_pos n
  have hT12 : T ≤ 1 / 2 := (tailMass_le n).trans (pow_le_of_le_one (by norm_num) (by norm_num)
    (Nat.succ_ne_zero n))
  have hμ0 : 0 ≤ μ := by rw [hμdef, mean_eq]; exact stageMean_nonneg _ _ weight_nonneg
  have hσ0 : 0 ≤ σ := by rw [hσdef, var_eq]; exact stageVar_nonneg _ _ weight_nonneg
  have hspec := nextFreq_spec (freq n) T μ σ
  have hM_eq : nextFreq (freq n) T μ σ = M := rfl
  rw [hM_eq] at hspec
  have hv := weight_succ_ge n
  have hv' := weight_succ_le n
  have hvpos : 0 < v := by linarith
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (freq_strictMono (Nat.lt_succ_self n))
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hmean : stageMean weight freq (n + 1) = μ := (mean_eq n).symm
  have hvar : stageVar weight freq (n + 1) = σ := (var_eq n).symm
  set K := 2 * σ + 4 * μ ^ 2 / T + 3 with hKdef
  have hK0 : 0 < K := by
    have : 0 ≤ 4 * μ ^ 2 / T := by positivity
    linarith
  have hK : 2 * stageVar weight freq (n + 1) +
      2 * stageMean weight freq (n + 1) ^ 2 / weight (n + 1) + 3 ≤ K := by
    rw [hmean, hvar]
    have h1 : μ ^ 2 / v ≤ μ ^ 2 / (T / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hv
    have e : μ ^ 2 / (T / 2) = 2 * μ ^ 2 / T := by field_simp
    have e2 : 2 * μ ^ 2 / v = 2 * (μ ^ 2 / v) := by ring
    have e3 : 4 * μ ^ 2 / T = 2 * (2 * μ ^ 2 / T) := by ring
    linarith
  have hμv : stageMean weight freq (n + 1) ≤ weight (n + 1) * freq (n + 1) := by
    rw [hmean]
    have h1 : 2 * μ / T ≤ M := hspec.2.1
    calc μ = T / 2 * (2 * μ / T) := by field_simp
      _ ≤ T / 2 * M := by gcongr
      _ ≤ v * M := by gcongr
  have hT : 2 * tailMass (n + 1) ≤
      (2 * π / (freq (n + 1) + stageMean weight freq (n + 1) / weight (n + 1))) ^ 2 := by
    rw [hmean]
    have h1 : tailMass (n + 1) ≤ (2 * π / (M + 2 * |μ| / T)) ^ 2 / 2 := by
      rw [tailMass_succ, nextTail]; exact min_le_right _ _
    rw [abs_of_nonneg hμ0] at h1
    have hd1 : 0 < (M : ℝ) + μ / v := by
      have := div_nonneg hμ0 hvpos.le
      linarith
    have hle : (M : ℝ) + μ / v ≤ M + 2 * μ / T := by
      have h2 : μ / v ≤ μ / (T / 2) := div_le_div_of_nonneg_left hμ0 (by positivity) hv
      have e : μ / (T / 2) = 2 * μ / T := by field_simp
      linarith
    have h3 : 2 * π / (M + 2 * μ / T) ≤ 2 * π / (M + μ / v) :=
      div_le_div_of_nonneg_left (by positivity) hd1 hle
    have h0 : 0 ≤ 2 * π / (M + 2 * μ / T) :=
      div_nonneg (by positivity) (by have := div_nonneg hμ0 hT0.le; linarith)
    nlinarith [pow_le_pow_left₀ h0 h3 2]
  have hF : ∀ θ, ‖(1 - lacunary weight freq (ex θ)) - partialSym weight freq (n + 1) θ‖ ≤
      2 * tailMass (n + 1) := by
    intro θ
    have := norm_one_sub_lacunary_sub_partialSym_le freq weight_nonneg hasSum_weight (n + 1) θ
    rw [sum_weight] at this
    simpa using this
  have hF0 : ∀ θ, 0 < θ → θ < π → (1 - lacunary weight freq (ex θ)) ≠ 0 := by
    intro θ h1 h2 h
    have hz : ex θ = 1 := eq_one_of_lacunary_eq_one weight_nonneg hasSum_weight freq_zero
      (weight_pos 0) (norm_ex θ).le (sub_eq_zero.1 h).symm
    have hs := Real.sin_pos_of_pos_of_lt_pi h1 h2
    have him : (ex θ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
    rw [hz, Complex.one_im] at him
    linarith
  have hstage := stage_lintegral_lower_bound weight freq (n + 1)
    (fun θ => 1 - lacunary weight freq (ex θ)) (tailMass (n + 1)) K weight_nonneg hvpos
    (by linarith) hM hμv hK hT hF hF0
  have hc : 0 < stepConst T μ σ := by
    show 0 < 1 / (π ^ 4 * K ^ 3)
    exact div_pos one_pos (mul_pos (by positivity) (pow_pos hK0 3))
  have hharm := hspec.2.2 hc
  have hfn : (n : ℝ) ≤ freq n := by exact_mod_cast freq_strictMono.id_le n
  calc (r : ENNReal) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (1 / (π ^ 4 * K ^ 3) * harm (freq (n + 1) / 13)) :=
        ENNReal.ofReal_le_ofReal (by
          have : stepConst T μ σ = 1 / (π ^ 4 * K ^ 3) := rfl
          rw [← this]
          linarith)
    _ ≤ _ := hstage

/-- The coefficient sequence `a_k` of the constructed `F(z) = ∑ a_k z^k`. -/
def coeff : ℕ → ℝ := Function.extend freq weight 0

lemma tsum_coeff_eq_lacunary (z : ℂ) :
    ∑' k, (coeff k : ℂ) * z ^ k = lacunary weight freq z := by
  have hinj := freq_strictMono.injective
  have : (fun k => (coeff k : ℂ) * z ^ k) =
      Function.extend freq (fun m => (weight m : ℂ) * z ^ freq m) 0 := by
    funext k
    by_cases hk : ∃ m, freq m = k
    · obtain ⟨m, rfl⟩ := hk
      rw [coeff, hinj.extend_apply, hinj.extend_apply]
    · rw [coeff, Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
      simp
  rw [this, tsum_extend_zero hinj]
  rfl

/-- **The endpoint `p = 3`.** There is a power series `F(z) = ∑_{k ≥ 1} a_k z^k` with
`a_k ≥ 0`, `∑ a_k = 1`, aperiodic in the sense of Gomilko–Tomilov (`F(z) = 1`, `‖z‖ ≤ 1`
implies `z = 1`), such that `θ ↦ (1 - e^{iθ}) / (1 - F(e^{iθ}))` is not in `L³(-π, π]`.
This answers the case `p = 3` of the question of Gomilko and Tomilov (arXiv:1701.04357)
on `(1 - z)(1 - F)⁻¹ ∈ L^p(𝕋)`; the cases `p ∈ (2, 3)` are treated in `RenewalCriticalWindow`. -/
theorem exists_aperiodic_not_memLp_three :
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ a 0 = 0 ∧ HasSum a 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1) ∧
      ¬ MemLp (fun θ : ℝ => (1 - Complex.exp (θ * Complex.I)) /
          (1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k)) 3
        (volume.restrict (Set.Ioc (-π) π)) := by
  have hinj := freq_strictMono.injective
  refine ⟨coeff, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : ∃ m, freq m = k
    · obtain ⟨m, rfl⟩ := hk
      rw [coeff, hinj.extend_apply]; exact weight_nonneg m
    · rw [coeff, Function.extend_apply' _ _ _ hk]; simp
  · have hk : ¬ ∃ m, freq m = 0 := by
      rintro ⟨m, hm⟩
      have := freq_strictMono.monotone (Nat.zero_le m)
      rw [freq_zero, hm] at this
      omega
    rw [coeff, Function.extend_apply' _ _ _ hk]; simp
  · exact (hasSum_extend_zero hinj).2 hasSum_weight
  · intro z hz h
    rw [tsum_coeff_eq_lacunary] at h
    exact eq_one_of_lacunary_eq_one weight_nonneg hasSum_weight freq_zero (weight_pos 0) hz h
  · intro hmem
    set g : ℝ → ℂ := fun θ => (1 - Complex.exp (θ * Complex.I)) /
          (1 - ∑' k, (coeff k : ℂ) * Complex.exp (θ * Complex.I) ^ k) with hg
    have hpt : ∀ θ, ‖g θ‖ₑ ^ ((3 : ENNReal).toReal) =
        ENNReal.ofReal ((‖1 - ex θ‖ / ‖1 - lacunary weight freq (ex θ)‖) ^ 3) := by
      intro θ
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      congr 1
      have e3 : ((3 : ENNReal).toReal) = ((3 : ℕ) : ℝ) := by norm_num
      rw [e3, Real.rpow_natCast, hg]
      simp only
      rw [tsum_coeff_eq_lacunary, norm_div]
      rfl
    have htop : ∫⁻ θ, ‖g θ‖ₑ ^ ((3 : ENNReal).toReal) ∂(volume.restrict (Set.Ioc (-π) π)) = ⊤ := by
      simp_rw [hpt]
      apply eq_top_iff.2
      rw [← lintegral_cube_eq_top]
      exact lintegral_mono_set (fun x hx => ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩)
    have hnorm := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 3) (by norm_num) (by norm_num)
      hmem.aestronglyMeasurable
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hnorm
    have hlt := hmem.eLpNorm_lt_top
    rw [hnorm] at hlt
    exact lt_irrefl _ hlt

end

end OperatorTheoryNotes.RenewalCriticalExponentThree
