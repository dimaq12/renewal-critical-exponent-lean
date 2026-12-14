import Mathlib
import OperatorTheoryNotes.HerglotzCalderonRenewal
import OperatorTheoryNotes.RenewalCriticalExponentThree

/-!
# The window `p ∈ (2, 3)` for `(1 - z)(1 - F(z))⁻¹`

Let `F(z) = ∑ aₖ zᵏ` with `aₖ ≥ 0`, `∑ aₖ = 1`, aperiodic (`F(z) = 1`, `‖z‖ ≤ 1` forces
`z = 1`), and `R(θ) = (1 - e^{iθ}) / (1 - F(e^{iθ}))`. Gomilko and Tomilov
(Rev. Mat. Iberoam. 37(3) (2021) 1045–1081; arXiv:1701.04357) proved `R ∈ L²(𝕋)`, showed that `R ∉ L^p` in general for `p > 3`, and left
`p ∈ (2, 3]` open. `RenewalCriticalExponentThree` gives an aperiodic `F` with `R ∉ L³`.
This file proves `R ∈ L^p(𝕋)` for every aperiodic `F` and every `p < 3`
(`memLp_of_lt_three`), so the critical exponent is exactly `3`
(`memLp_lt_three_and_exists_not_memLp_three`).

Proof. Write `g(θ) = 1 - f(θ)` and fix a dyadic band `h ≤ |θ| ≤ 2h`.

* Local Herglotz mass (`lintegral_band_re_inv_le`): `Re (1 - F)⁻¹` is a positive harmonic
  function on the disc, so by the Poisson formula (`integral_poisson_mul_re`) and Fatou's lemma
  (`lintegral_poisson_re_inv_le`), with `r = 1 - h` and `P_r ≥ 1/(5h)` on the band,
  `∫_{band} Re g⁻¹ ≤ 10 π h / (1 - F(1 - h)) ≤ 30 π h / T_h`, where `T_h = ∑_{k h > π/4} aₖ`.
* Resonance dichotomy (`norm_rpow_le_of_mem_band`): split `Im g` into frequencies `k h ≤ π/4`
  (all of one sign, of size `≥ (2/π) c h`, `c = k₀ a_{k₀}`) and `k h > π/4`. Either `‖g‖ ≥ c h/π`
  and `‖R‖ ≤ 2π/c`, or the high-frequency sine sum has size `≥ c h/π`; then the bound
  `λ |∑ aₖ sin kθ| ≤ λ²/2 · T_h + ∑ aₖ (1 - cos kθ)` (`mul_abs_hiSin_le`) forces
  `Re g ≥ (c h/π)²/(2 T_h)`, whence `‖R‖² ≤ 8π² T_h Re g⁻¹ / c²`, while always
  `‖R‖ ≤ π²/(c h)`.
* Combining, `∫_{band} ‖R‖^p ≤ C (h + h^{3-p})` (`lintegral_band_rpow_le`): the tail mass `T_h`
  cancels. Summing over `h = h₀ 2^{-j-1}` gives `∫ ‖R‖^p < ∞` for `2 ≤ p < 3`
  (`lintegral_rpow_resolv_lt_top`).

The same two estimates give the distributional bound `|{‖R‖ > s}| = O(s⁻³)` (weak `L³`);
that refinement is proved in `RenewalWeakLThreeAndContinuousTime` (`exists_volume_lt_norm_le`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace OperatorTheoryNotes.RenewalCriticalWindow

open OperatorTheoryNotes.HerglotzCalderonRenewal

noncomputable section

/-! ## The Poisson formula on the unit circle -/

/-- The Poisson kernel `P_r(φ) = (1 - r²) / (1 - 2 r cos φ + r²)`. -/
def poisson (r φ : ℝ) : ℝ := (1 - r ^ 2) / (1 - 2 * r * Real.cos φ + r ^ 2)

lemma poisson_denom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    0 < 1 - 2 * r * Real.cos φ + r ^ 2 := by
  nlinarith [Real.cos_le_one φ]

lemma poisson_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) : 0 ≤ poisson r φ :=
  div_nonneg (by nlinarith) (poisson_denom_pos hr0 hr1 φ).le

lemma continuous_poisson {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : Continuous (poisson r) := by
  unfold poisson
  exact continuous_const.div
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const)
    (fun φ => (poisson_denom_pos hr0 hr1 φ).ne')

/-- On the unit circle, `P_r(φ) = z / (z - r) + r z / (1 - r z)` with `z = e^{iφ}`. -/
lemma poisson_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    ((poisson r φ : ℝ) : ℂ) = circleMap 0 1 φ / (circleMap 0 1 φ - r)
      + r * circleMap 0 1 φ / (1 - r * circleMap 0 1 φ) := by
  set z := circleMap 0 1 φ with hz
  have hz1 : ‖z‖ = 1 := by rw [hz]; simp
  have hzr : z - r ≠ 0 := by
    intro h
    have : ‖z‖ = r := by rw [sub_eq_zero.mp h]; simp [abs_of_nonneg hr0]
    linarith
  have hrz : 1 - r * z ≠ 0 := by
    intro h
    have h' : r * z = 1 := (sub_eq_zero.mp h).symm
    have : ‖(r : ℂ) * z‖ = r := by rw [norm_mul, hz1]; simp [abs_of_nonneg hr0]
    rw [h'] at this; simp at this; linarith
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz1; simp at hz1
  have hzexp : z = Complex.exp (φ * Complex.I) := by rw [hz]; simp [circleMap]
  have hzinv : z⁻¹ = Complex.exp (-φ * Complex.I) := by
    rw [hzexp, ← Complex.exp_neg]; ring_nf
  have hcos : 2 * (Real.cos φ : ℂ) = z + z⁻¹ := by
    rw [Complex.ofReal_cos, Complex.two_cos, hzinv, hzexp]
  set c : ℂ := (Real.cos φ : ℂ) with hc
  have hden : (1 - 2 * (r : ℂ) * c + (r : ℂ) ^ 2) ≠ 0 := by
    have := (poisson_denom_pos hr0 hr1 φ).ne'
    rw [hc]; exact_mod_cast this
  have key : (z - r) * (1 - r * z) = z * (1 - 2 * (r : ℂ) * c + (r : ℂ) ^ 2) := by
    have : z * (2 * c) = z * z + 1 := by
      rw [hcos, mul_add, mul_inv_cancel₀ hz0]
    linear_combination (r : ℂ) * this
  have hP : ((poisson r φ : ℝ) : ℂ) = (1 - (r : ℂ) ^ 2) / (1 - 2 * (r : ℂ) * c + (r : ℂ) ^ 2) := by
    unfold poisson; rw [hc]; push_cast; ring
  rw [hP, div_add_div _ _ hzr hrz, key]
  field_simp
  ring


lemma circleMap_sub_ne {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    circleMap 0 1 φ - r ≠ 0 := by
  intro h
  have : ‖circleMap 0 1 φ‖ = r := by rw [sub_eq_zero.mp h]; simp [abs_of_nonneg hr0]
  simp at this; linarith

lemma one_sub_mul_ne {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - r * z ≠ 0 := by
  intro h
  have h' : (r : ℂ) * z = 1 := (sub_eq_zero.mp h).symm
  have : ‖(r : ℂ) * z‖ ≤ r := by
    rw [norm_mul]; simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    nlinarith
  rw [h'] at this; simp at this; linarith

/-- Poisson formula for a function holomorphic on a disc of radius `> 1`. -/
theorem integral_poisson_mul {G : ℂ → ℂ} {R' : ℝ} (hR' : 1 < R')
    (hG : DifferentiableOn ℂ G (ball 0 R')) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ φ in (0 : ℝ)..2 * π, ((poisson r φ : ℝ) : ℂ) * G (circleMap 0 1 φ) = 2 * π * G r := by
  have hG1 : DifferentiableOn ℂ G (closedBall 0 1) := hG.mono (closedBall_subset_ball hR')
  have hrb : (r : ℂ) ∈ ball (0 : ℂ) 1 := by simp [abs_of_nonneg hr0, hr1]
  have h1 := hG1.circleIntegral_sub_inv_smul hrb
  have hK : DifferentiableOn ℂ (fun z => (r : ℂ) / (1 - r * z) * G z) (closedBall 0 1) := by
    have hd : DifferentiableOn ℂ (fun z : ℂ => 1 - (r : ℂ) * z) (closedBall 0 1) :=
      (differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)
    have hq : DifferentiableOn ℂ (fun z : ℂ => (r : ℂ) / (1 - (r : ℂ) * z)) (closedBall 0 1) :=
      (differentiableOn_const (r : ℂ)).div hd
        (fun z hz => one_sub_mul_ne hr0 hr1 (by simpa using hz))
    exact hq.mul hG1
  have h2 : (∮ z in C(0, 1), (r : ℂ) / (1 - r * z) * G z) = 0 :=
    (hK.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero zero_le_one
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul] at h1 h2
  have hcG : Continuous fun φ => G (circleMap 0 1 φ) :=
    hG1.continuousOn.comp_continuous (continuous_circleMap 0 1)
      (fun θ => circleMap_mem_closedBall 0 zero_le_one θ)
  have hc1 : Continuous fun φ => (circleMap 0 1 φ - r)⁻¹ :=
    ((continuous_circleMap 0 1).sub continuous_const).inv₀ (circleMap_sub_ne hr0 hr1)
  have hc2 : Continuous fun φ => (1 - r * circleMap 0 1 φ)⁻¹ :=
    (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 1))).inv₀
      (fun φ => one_sub_mul_ne hr0 hr1 (by simp))
  have e : ∀ φ, Complex.I * (((poisson r φ : ℝ) : ℂ) * G (circleMap 0 1 φ)) =
      circleMap 0 1 φ * Complex.I * ((circleMap 0 1 φ - r)⁻¹ * G (circleMap 0 1 φ)) +
      circleMap 0 1 φ * Complex.I * ((r : ℂ) / (1 - r * circleMap 0 1 φ) * G (circleMap 0 1 φ)) := by
    intro φ
    rw [poisson_eq hr0 hr1 φ]
    have := circleMap_sub_ne hr0 hr1 φ
    have := one_sub_mul_ne hr0 hr1 (z := circleMap 0 1 φ) (by simp)
    field_simp
  have hsum : ∫ φ in (0 : ℝ)..2 * π, Complex.I * (((poisson r φ : ℝ) : ℂ) * G (circleMap 0 1 φ)) =
      (2 * π * Complex.I) * G r := by
    simp_rw [e]
    rw [intervalIntegral.integral_add, h1, h2, add_zero]
    · apply Continuous.intervalIntegrable
      exact ((continuous_circleMap 0 1).mul continuous_const).mul (hc1.mul hcG)
    · apply Continuous.intervalIntegrable
      refine ((continuous_circleMap 0 1).mul continuous_const).mul (Continuous.mul ?_ hcG)
      simp_rw [div_eq_mul_inv]
      exact continuous_const.mul hc2
  rw [intervalIntegral.integral_const_mul] at hsum
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have : Complex.I * ((2 * π : ℂ) * G r) = (2 * π * Complex.I) * G r := by ring
  rw [← this] at hsum
  exact mul_left_cancel₀ hI hsum

/-- Real form of the Poisson formula on `(-π, π)`. -/
theorem integral_poisson_mul_re {G : ℂ → ℂ} {R' : ℝ} (hR' : 1 < R')
    (hG : DifferentiableOn ℂ G (ball 0 R')) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ φ in (-π)..π, poisson r φ * (G (circleMap 0 1 φ)).re = 2 * π * (G r).re := by
  have hG1 : DifferentiableOn ℂ G (closedBall 0 1) := hG.mono (closedBall_subset_ball hR')
  have hcG : Continuous fun φ => G (circleMap 0 1 φ) :=
    hG1.continuousOn.comp_continuous (continuous_circleMap 0 1)
      (fun θ => circleMap_mem_closedBall 0 zero_le_one θ)
  have hper : Function.Periodic (fun φ => poisson r φ * (G (circleMap 0 1 φ)).re) (2 * π) := by
    intro φ
    simp only [poisson, Real.cos_periodic φ, periodic_circleMap 0 1 φ]
  have h := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h
  rw [h]
  have hint : IntervalIntegrable (fun φ => ((poisson r φ : ℝ) : ℂ) * G (circleMap 0 1 φ))
      volume 0 (2 * π) :=
    ((Complex.continuous_ofReal.comp (continuous_poisson hr0 hr1)).mul hcG).intervalIntegrable _ _
  have := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply, Complex.re_ofReal_mul] at this
  rw [this, integral_poisson_mul hR' hG hr0 hr1]
  have : (2 * (π : ℂ) * G r) = ((2 * π : ℝ) : ℂ) * G r := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]


/-! ## The generating function and a Fatou bound for the Herglotz density -/

variable {a : ℕ → ℝ}

/-- `F(z) = ∑ aₖ zᵏ`. -/
def genFun (a : ℕ → ℝ) (z : ℂ) : ℂ := ∑' k, (a k : ℂ) * z ^ k

lemma boundary_eq_genFun (a : ℕ → ℝ) (θ : ℝ) :
    boundary a θ = genFun a (circleMap 0 1 θ) := by
  simp [boundary, genFun, circleMap]

lemma norm_term_le (ha : ∀ k, 0 ≤ a k) {z : ℂ} (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ‖(a k : ℂ) * z ^ k‖ ≤ a k := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha k)]
  exact mul_le_of_le_one_right (ha k) (pow_le_one₀ (norm_nonneg _) hz)

lemma continuousOn_genFun (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) :
    ContinuousOn (genFun a) (closedBall 0 1) :=
  continuousOn_tsum (fun k => by fun_prop) hs.summable
    (fun k z hz => norm_term_le ha (by simpa using hz) k)

lemma differentiableOn_genFun (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) :
    DifferentiableOn ℂ (genFun a) (ball 0 1) :=
  Complex.differentiableOn_tsum_of_summable_norm hs.summable (fun k => by fun_prop) isOpen_ball
    (fun k z hz => norm_term_le ha (by simpa using (le_of_lt (mem_ball_zero_iff.mp hz))) k)

lemma genFun_ne_one
    (haper : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) : 1 - genFun a z ≠ 0 := by
  intro h
  exact hz1 (haper z hz (sub_eq_zero.mp h).symm)

lemma circleMap_ne_one {φ : ℝ} (h1 : -π < φ) (h2 : φ ≤ π) (h0 : φ ≠ 0) :
    circleMap 0 1 φ ≠ 1 := by
  intro h
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hφ : φ = n * (2 * π) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
    nlinarith [Real.pi_pos]
  · rw [hn0] at hφ; simp at hφ; exact h0 hφ
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith [Real.pi_pos]

/-- **Fatou bound for the Herglotz density.** For an aperiodic `F` and `0 ≤ r < 1`,
`∫_{-π}^{π} P_r(φ) Re (1 - f(φ))⁻¹ dφ ≤ 2π Re (1 - F(r))⁻¹`. -/
theorem lintegral_poisson_re_inv_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (haper : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ φ in Ioc (-π) π, ENNReal.ofReal (poisson r φ * ((1 - boundary a φ)⁻¹).re) ≤
      ENNReal.ofReal (2 * π * ((1 - genFun a r)⁻¹).re) := by
  set ρ : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2) with hρ
  have hρ0 : ∀ n, 0 < ρ n := fun n => by
    simp only [hρ]; rw [sub_pos, div_lt_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have hρ1 : ∀ n, ρ n < 1 := by
    intro n
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [hρ]; linarith
  have hρlim : Tendsto ρ atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
        (fun n => by simp; ring_nf)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub this
    rw [sub_zero] at h2
    exact h2
  set G : ℕ → ℂ → ℂ := fun n z => (1 - genFun a ((ρ n : ℂ) * z))⁻¹ with hG
  have hGd : ∀ n, DifferentiableOn ℂ (G n) (ball 0 (1 / ρ n)) := by
    intro n
    have hmap : MapsTo (fun z : ℂ => (ρ n : ℂ) * z) (ball 0 (1 / ρ n)) (ball 0 1) := by
      intro z hz
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ0 n)]
      rw [lt_div_iff₀ (hρ0 n)] at hz; linarith
    have hd : DifferentiableOn ℂ (fun z => genFun a ((ρ n : ℂ) * z)) (ball 0 (1 / ρ n)) :=
      (differentiableOn_genFun ha hs).comp ((differentiableOn_const _).mul differentiableOn_id) hmap
    refine ((differentiableOn_const 1).sub hd).inv ?_
    intro z hz
    have hz' : ‖(ρ n : ℂ) * z‖ < 1 := mem_ball_zero_iff.mp (hmap hz)
    refine genFun_ne_one haper hz'.le ?_
    intro h1; rw [h1] at hz'; simp at hz'
  have hR' : ∀ n, 1 < 1 / ρ n := fun n => by rw [lt_div_iff₀ (hρ0 n)]; linarith [hρ1 n]
  have hGc : ∀ n, Continuous fun φ => G n (circleMap 0 1 φ) := fun n =>
    ((hGd n).mono (closedBall_subset_ball (hR' n))).continuousOn.comp_continuous
      (continuous_circleMap 0 1) (fun θ => circleMap_mem_closedBall 0 zero_le_one θ)
  have hGre : ∀ n φ, 0 ≤ (G n (circleMap 0 1 φ)).re := by
    intro n φ
    have hw : ‖(ρ n : ℂ) * circleMap 0 1 φ‖ < 1 := by
      rw [norm_mul]; simp [abs_of_pos (hρ0 n), hρ1 n]
    have hF1 : ‖genFun a ((ρ n : ℂ) * circleMap 0 1 φ)‖ ≤ 1 := by
      unfold genFun
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) (norm_term_le ha hw.le) hs.summable
      · refine (Summable.tsum_le_tsum (norm_term_le ha hw.le) ?_ hs.summable).trans hs.tsum_eq.le
        exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) (norm_term_le ha hw.le) hs.summable
    have hne : genFun a ((ρ n : ℂ) * circleMap 0 1 φ) ≠ 1 := by
      intro h
      have := genFun_ne_one haper hw.le (by intro h'; rw [h'] at hw; simp at hw)
      exact this (by rw [h]; ring)
    have := half_le_re_inv_one_sub hF1 hne
    simp only [hG]; linarith
  -- integrals of the approximants
  have hint : ∀ n, ∫⁻ φ in Ioc (-π) π,
      ENNReal.ofReal (poisson r φ * (G n (circleMap 0 1 φ)).re) =
      ENNReal.ofReal (2 * π * ((1 - genFun a ((ρ n : ℂ) * r))⁻¹).re) := by
    intro n
    have hc : Continuous fun φ => poisson r φ * (G n (circleMap 0 1 φ)).re :=
      (continuous_poisson hr0 hr1).mul (Complex.continuous_re.comp (hGc n))
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_poisson_mul_re (hR' n) (hGd n) hr0 hr1]
    · exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · exact Eventually.of_forall fun φ => mul_nonneg (poisson_nonneg hr0 hr1 φ) (hGre n φ)
  -- pointwise convergence
  have hptw : ∀ᵐ φ ∂(volume.restrict (Ioc (-π) π)),
      Tendsto (fun n => ENNReal.ofReal (poisson r φ * (G n (circleMap 0 1 φ)).re)) atTop
        (𝓝 (ENNReal.ofReal (poisson r φ * ((1 - boundary a φ)⁻¹).re))) := by
    have h0 : ∀ᵐ φ ∂(volume : Measure ℝ), φ ≠ 0 := by
      rw [ae_iff]; simp
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h0] with φ hφ0 hφ
    set z := circleMap 0 1 φ
    have hz : ‖z‖ ≤ 1 := by simp [z]
    have hz1 : z ≠ 1 := circleMap_ne_one hφ.1 hφ.2 hφ0
    have ht : Tendsto (fun n => (ρ n : ℂ) * z) atTop (𝓝 z) := by
      have := (Complex.continuous_ofReal.tendsto 1).comp hρlim
      simpa using this.mul_const z
    have ht' : Tendsto (fun n => (ρ n : ℂ) * z) atTop (𝓝[closedBall 0 1] z) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => ?_⟩
      rw [mem_closedBall_zero_iff, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ0 n)]
      nlinarith [hρ1 n, norm_nonneg z, hρ0 n]
    have hF := ((continuousOn_genFun ha hs) z (by simpa using hz)).tendsto.comp ht'
    have hinv := (tendsto_const_nhds (x := (1 : ℂ))).sub hF |>.inv₀ (genFun_ne_one haper hz hz1)
    rw [boundary_eq_genFun]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp hinv)))
  have hlim : Tendsto (fun n => ENNReal.ofReal (2 * π * ((1 - genFun a ((ρ n : ℂ) * r))⁻¹).re))
      atTop (𝓝 (ENNReal.ofReal (2 * π * ((1 - genFun a r)⁻¹).re))) := by
    have hrb : ‖(r : ℂ)‖ ≤ 1 := by simp [abs_of_nonneg hr0, hr1.le]
    have hr1' : (r : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have ht : Tendsto (fun n => (ρ n : ℂ) * r) atTop (𝓝[closedBall 0 1] (r : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 1).comp hρlim
        simpa using this.mul_const (r : ℂ)
      · rw [mem_closedBall_zero_iff, norm_mul]
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ0 n), abs_of_nonneg hr0]
        nlinarith [hρ1 n, hρ0 n]
    have hF := ((continuousOn_genFun ha hs) r (by simpa using hrb)).tendsto.comp ht
    have hinv := (tendsto_const_nhds (x := (1 : ℂ))).sub hF |>.inv₀ (genFun_ne_one haper hrb hr1')
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp hinv)))
  calc ∫⁻ φ in Ioc (-π) π, ENNReal.ofReal (poisson r φ * ((1 - boundary a φ)⁻¹).re)
      = ∫⁻ φ in Ioc (-π) π, liminf (fun n => ENNReal.ofReal
          (poisson r φ * (G n (circleMap 0 1 φ)).re)) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hptw] with φ hφ
        exact hφ.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ φ in Ioc (-π) π, ENNReal.ofReal
          (poisson r φ * (G n (circleMap 0 1 φ)).re)) atTop := by
        refine lintegral_liminf_le fun n => ?_
        exact ENNReal.measurable_ofReal.comp
          ((continuous_poisson hr0 hr1).mul (Complex.continuous_re.comp (hGc n))).measurable
    _ = ENNReal.ofReal (2 * π * ((1 - genFun a r)⁻¹).re) := by
        simp_rw [hint]
        exact hlim.liminf_eq


/-! ## Local Herglotz mass on a dyadic band -/

/-- `P_{1-h}(φ) ≥ 1/(5h)` for `|φ| ≤ 2h`. -/
lemma poisson_ge {h φ : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hφ : |φ| ≤ 2 * h) :
    1 / (5 * h) ≤ poisson (1 - h) φ := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := φ)
  have hc1 := Real.cos_le_one φ
  have hφ2 : φ ^ 2 ≤ 4 * h ^ 2 := by
    have := sq_abs φ
    nlinarith [abs_nonneg φ]
  have hD : 0 < 1 - 2 * (1 - h) * Real.cos φ + (1 - h) ^ 2 :=
    poisson_denom_pos (by linarith) (by linarith) φ
  unfold poisson
  rw [div_le_div_iff₀ (by positivity) hD]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - h) (by linarith : (0:ℝ) ≤ 1 - Real.cos φ)]

/-- Real generating function `∑ aₖ rᵏ`. -/
def genFunR (a : ℕ → ℝ) (r : ℝ) : ℝ := ∑' k, a k * r ^ k

lemma summable_genFunR (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : Summable fun k => a k * r ^ k :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (ha k) (pow_nonneg hr0 k))
    (fun k => mul_le_of_le_one_right (ha k) (pow_le_one₀ hr0 hr1)) hs.summable

lemma genFun_ofReal (a : ℕ → ℝ) (r : ℝ) : genFun a r = (genFunR a r : ℂ) := by
  simp [genFun, genFunR, Complex.ofReal_tsum]

/-- The tail mass `T_h = ∑_{k h > π/4} aₖ`. -/
def tailMass (a : ℕ → ℝ) (h : ℝ) : ℝ := ∑' k : ℕ, if π / 4 < (k : ℝ) * h then a k else 0

lemma summable_tail (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (h : ℝ) :
    Summable fun k : ℕ => if π / 4 < k * h then a k else 0 :=
  Summable.of_nonneg_of_le (fun k => by split_ifs <;> simp [ha k])
    (fun k => by split_ifs <;> simp [ha k]) hs.summable

lemma tailMass_nonneg (ha : ∀ k, 0 ≤ a k) (h : ℝ) : 0 ≤ tailMass a h :=
  tsum_nonneg fun (k : ℕ) => by split_ifs <;> simp [ha k]

lemma pow_le_two_thirds {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) {k : ℕ} (hk : π / 4 < k * h) :
    (1 - h) ^ k ≤ 2 / 3 := by
  have h1 : 1 + k * h ≤ (1 + h) ^ k := one_add_mul_le_pow (by linarith) k
  have h2 : (1 - h) ^ k * (1 + h) ^ k ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1 - h) ^ k := pow_nonneg (by linarith) k
  have hpi : 3 < π := Real.pi_gt_three
  nlinarith

/-- `T_h ≤ 3 (1 - F(1 - h))`. -/
lemma tailMass_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    tailMass a h ≤ 3 * (1 - genFunR a (1 - h)) := by
  have hS := summable_genFunR ha hs (r := 1 - h) (by linarith) (by linarith)
  have hdiff : HasSum (fun k => 3 * (a k - a k * (1 - h) ^ k)) (3 * (1 - genFunR a (1 - h))) :=
    (hs.sub hS.hasSum).mul_left 3
  refine hasSum_le (fun k => ?_) (summable_tail ha hs h).hasSum hdiff
  split_ifs with hk
  · have := pow_le_two_thirds hh0 hh1 hk
    nlinarith [ha k]
  · have : (1 - h) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith [ha k]

/-- The dyadic band `{h ≤ |φ| ≤ 2h}`. -/
def band (h : ℝ) : Set ℝ := {φ | h ≤ |φ| ∧ |φ| ≤ 2 * h}

lemma measurableSet_band (h : ℝ) : MeasurableSet (band h) :=
  (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

lemma band_subset {h : ℝ} (hh1 : h ≤ 1 / 2) : band h ⊆ Ioc (-π) π := by
  intro φ hφ
  have := hφ.2
  have hpi : 3 < π := Real.pi_gt_three
  constructor
  · linarith [neg_abs_le φ]
  · linarith [le_abs_self φ]

/-- **Local Herglotz mass.** `∫_{h ≤ |φ| ≤ 2h} Re (1 - f(φ))⁻¹ dφ ≤ 10 π h (1 - F(1-h))⁻¹`. -/
theorem lintegral_band_re_inv_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (haper : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    ∫⁻ φ in band h, ENNReal.ofReal (((1 - boundary a φ)⁻¹).re) ≤
      ENNReal.ofReal (10 * π * h * (1 - genFunR a (1 - h))⁻¹) := by
  have hr0 : (0 : ℝ) ≤ 1 - h := by linarith
  have hr1 : 1 - h < 1 := by linarith
  have hF := lintegral_poisson_re_inv_le ha hs haper hr0 hr1
  have e : ((1 - genFun a ((1 - h : ℝ) : ℂ))⁻¹).re = (1 - genFunR a (1 - h))⁻¹ := by
    rw [genFun_ofReal]
    rw [show (1 : ℂ) - (genFunR a (1 - h) : ℂ) = ((1 - genFunR a (1 - h) : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [e] at hF
  calc ∫⁻ φ in band h, ENNReal.ofReal (((1 - boundary a φ)⁻¹).re)
      ≤ ∫⁻ φ in band h, ENNReal.ofReal (5 * h) *
          ENNReal.ofReal (poisson (1 - h) φ * ((1 - boundary a φ)⁻¹).re) := by
        refine setLIntegral_mono' (measurableSet_band h) fun φ hφ => ?_
        rw [← ENNReal.ofReal_mul (by linarith)]
        by_cases hx : 0 ≤ ((1 - boundary a φ)⁻¹).re
        · refine ENNReal.ofReal_le_ofReal ?_
          have hP := poisson_ge hh0 (by linarith) hφ.2
          have : 1 ≤ 5 * h * poisson (1 - h) φ := by
            rw [div_le_iff₀ (by linarith)] at hP; linarith
          nlinarith
        · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact bot_le
    _ = ENNReal.ofReal (5 * h) * ∫⁻ φ in band h,
          ENNReal.ofReal (poisson (1 - h) φ * ((1 - boundary a φ)⁻¹).re) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (5 * h) * ∫⁻ φ in Ioc (-π) π,
          ENNReal.ofReal (poisson (1 - h) φ * ((1 - boundary a φ)⁻¹).re) := by
        gcongr
        exact band_subset hh1
    _ ≤ ENNReal.ofReal (5 * h) * ENNReal.ofReal (2 * π * (1 - genFunR a (1 - h))⁻¹) := by
        gcongr
    _ = ENNReal.ofReal (10 * π * h * (1 - genFunR a (1 - h))⁻¹) := by
        rw [← ENNReal.ofReal_mul (by linarith)]; ring_nf


/-! ## The resonance dichotomy on a dyadic band -/

lemma im_term (a : ℕ → ℝ) (θ : ℝ) (k : ℕ) :
    ((a k : ℂ) * Complex.exp (θ * Complex.I) ^ k).im = a k * Real.sin (k * θ) := by
  rw [← Complex.exp_nat_mul]
  have : (k : ℂ) * (θ * Complex.I) = ((k * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

lemma hasSum_im_boundary (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (θ : ℝ) :
    HasSum (fun k => a k * Real.sin (k * θ)) (boundary a θ).im := by
  have h1 := Complex.hasSum_im (hasSum_boundary ha hs θ)
  simp_rw [im_term] at h1
  exact h1

lemma summable_sin (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (θ : ℝ) :
    Summable fun k => a k * Real.sin (k * θ) := (hasSum_im_boundary ha hs θ).summable

/-- High-frequency sine sum `∑_{k h > π/4} aₖ sin kθ`. -/
def hiSin (a : ℕ → ℝ) (h θ : ℝ) : ℝ :=
  ∑' k : ℕ, if π / 4 < (k : ℝ) * h then a k * Real.sin (k * θ) else 0

/-- Low-frequency sine sum `∑_{k h ≤ π/4} aₖ sin kθ`. -/
def loSin (a : ℕ → ℝ) (h θ : ℝ) : ℝ :=
  ∑' k : ℕ, if π / 4 < (k : ℝ) * h then 0 else a k * Real.sin (k * θ)

/-- High-frequency part of `Re (1 - f)`. -/
def hiCos (a : ℕ → ℝ) (h θ : ℝ) : ℝ :=
  ∑' k : ℕ, if π / 4 < (k : ℝ) * h then a k * (1 - Real.cos (k * θ)) else 0

lemma abs_ite_le {P : Prop} [Decidable P] {x y : ℝ} (hxy : |x| ≤ y) :
    |(if P then x else 0)| ≤ (if P then y else 0) := by
  split_ifs <;> simp [hxy]

lemma summable_hiSin (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (h θ : ℝ) :
    Summable fun k : ℕ => if π / 4 < (k : ℝ) * h then a k * Real.sin (k * θ) else 0 := by
  refine Summable.of_norm_bounded hs.summable fun k => ?_
  rw [Real.norm_eq_abs]
  refine (abs_ite_le (y := a k) ?_).trans (by split_ifs <;> simp [ha k])
  rw [abs_mul, abs_of_nonneg (ha k)]
  exact mul_le_of_le_one_right (ha k) (Real.abs_sin_le_one _)

lemma summable_loSin (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (h θ : ℝ) :
    Summable fun k : ℕ => if π / 4 < (k : ℝ) * h then 0 else a k * Real.sin (k * θ) := by
  refine Summable.of_norm_bounded hs.summable fun k => ?_
  rw [Real.norm_eq_abs]
  split_ifs
  · simp [ha k]
  · rw [abs_mul, abs_of_nonneg (ha k)]
    exact mul_le_of_le_one_right (ha k) (Real.abs_sin_le_one _)

lemma summable_hiCos (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (h θ : ℝ) :
    Summable fun k : ℕ => if π / 4 < (k : ℝ) * h then a k * (1 - Real.cos (k * θ)) else 0 := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hs.summable.mul_left 2)
  · split_ifs
    · exact mul_nonneg (ha k) (by linarith [Real.cos_le_one (k * θ)])
    · exact le_rfl
  · split_ifs
    · nlinarith [ha k, Real.neg_one_le_cos (k * θ)]
    · nlinarith [ha k]

/-- `Im (1 - f(θ)) = -(lo + hi)`. -/
lemma im_one_sub_boundary (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (h θ : ℝ) :
    (1 - boundary a θ).im = -(loSin a h θ + hiSin a h θ) := by
  rw [Complex.sub_im, Complex.one_im, zero_sub, (hasSum_im_boundary ha hs θ).tsum_eq.symm,
    loSin, hiSin, ← (summable_loSin ha hs h θ).tsum_add (summable_hiSin ha hs h θ)]
  congr 2
  funext k
  split_ifs <;> simp

/-- `hi_cos ≤ Re (1 - f)`. -/
lemma hiCos_le_re (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (h θ : ℝ) :
    hiCos a h θ ≤ (1 - boundary a θ).re := by
  refine hasSum_le (fun k => ?_) (summable_hiCos ha hs h θ).hasSum
    (hasSum_re_one_sub_boundary ha hs θ)
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (ha k) (by linarith [Real.cos_le_one (k * θ)])

/-- Pointwise `λ |a sin x| ≤ a (λ²/2 + (1 - cos x))`. -/
lemma mul_abs_sin_le {t x w : ℝ} (hw : 0 ≤ w) :
    t * |w * Real.sin x| ≤ w * (t ^ 2 / 2 + (1 - Real.cos x)) := by
  rw [abs_mul, abs_of_nonneg hw]
  have h1 : Real.sin x ^ 2 ≤ 2 * (1 - Real.cos x) := by
    nlinarith [Real.sin_sq_add_cos_sq x, Real.cos_le_one x, Real.neg_one_le_cos x]
  have h2 : t * |Real.sin x| ≤ t ^ 2 / 2 + Real.sin x ^ 2 / 2 := by
    nlinarith [sq_nonneg (t - |Real.sin x|), sq_abs (Real.sin x)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

/-- **Arithmetic-geometric bound for the high-frequency sine sum.**
`λ |hi_sin| ≤ λ²/2 · T_h + hi_cos` for every `λ`. -/
lemma mul_abs_hiSin_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (h θ t : ℝ) (ht : 0 ≤ t) :
    t * |hiSin a h θ| ≤ t ^ 2 / 2 * tailMass a h + hiCos a h θ := by
  have hT := (summable_tail ha hs h).hasSum
  have hC := (summable_hiCos ha hs h θ).hasSum
  have hR : HasSum (fun k : ℕ => t ^ 2 / 2 * (if π / 4 < (k : ℝ) * h then a k else 0) +
      (if π / 4 < (k : ℝ) * h then a k * (1 - Real.cos (k * θ)) else 0))
      (t ^ 2 / 2 * tailMass a h + hiCos a h θ) := (hT.mul_left _).add hC
  have hS := (summable_hiSin ha hs h θ).hasSum
  have hS' := hS.mul_left t
  have bound : ∀ k : ℕ, |t * (if π / 4 < (k : ℝ) * h then a k * Real.sin (k * θ) else 0)| ≤
      t ^ 2 / 2 * (if π / 4 < (k : ℝ) * h then a k else 0) +
      (if π / 4 < (k : ℝ) * h then a k * (1 - Real.cos (k * θ)) else 0) := by
    intro k
    split_ifs
    · rw [abs_mul, abs_of_nonneg ht]
      have := mul_abs_sin_le (t := t) (x := k * θ) (ha k)
      nlinarith
    · simp
  have e : t * |hiSin a h θ| = |t * hiSin a h θ| := by rw [abs_mul, abs_of_nonneg ht]
  rw [e, abs_le]
  constructor
  · have := hasSum_le (fun k => neg_le_of_abs_le (bound k)) hR.neg hS'
    unfold hiSin
    linarith
  · exact hasSum_le (fun k => le_of_abs_le (bound k)) hS' hR

/-- Lower bound for the low-frequency sine sum on `[h, 2h]`. -/
lemma loSin_ge (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) {k₀ : ℕ} {h θ : ℝ}
    (hk₀ : (k₀ : ℝ) * h ≤ π / 4) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * h) :
    2 / π * (k₀ * a k₀) * θ ≤ loSin a h θ := by
  have hk₀' : ¬ π / 4 < (k₀ : ℝ) * h := not_lt.mpr hk₀
  have hh : 0 ≤ h := by linarith
  have hnn : ∀ k : ℕ, 0 ≤ (if π / 4 < (k : ℝ) * h then 0 else a k * Real.sin (k * θ)) := by
    intro k
    split_ifs with hk
    · exact le_rfl
    · push Not at hk
      refine mul_nonneg (ha k) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
      have : (k : ℝ) * θ ≤ 2 * ((k : ℝ) * h) := by
        nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      linarith [Real.pi_pos]
  have h1 := le_hasSum (summable_loSin ha hs h θ).hasSum k₀ (fun j _ => hnn j)
  simp only [hk₀', ite_false] at h1
  have hx : (k₀ : ℝ) * θ ≤ π / 2 := by
    have : (k₀ : ℝ) * θ ≤ 2 * ((k₀ : ℝ) * h) := by
      nlinarith [(k₀.cast_nonneg : (0 : ℝ) ≤ k₀)]
    linarith
  have h2 := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ k₀ * θ) hx
  have h3 := mul_le_mul_of_nonneg_left h2 (ha k₀)
  calc 2 / π * (k₀ * a k₀) * θ = a k₀ * (2 / π * (k₀ * θ)) := by ring
    _ ≤ a k₀ * Real.sin (k₀ * θ) := h3
    _ ≤ loSin a h θ := h1


/-- **Resonance dichotomy on `[h, 2h]`.** With `c = k₀ a_{k₀}` and `k₀ h ≤ π/4`, for
`θ ∈ [h, 2h]` and `p ≥ 2`,
`‖R(θ)‖^p ≤ (2π/c)^p + (π²/(c h))^{p-2} (8π²/c²) T_h Re (1 - f(θ))⁻¹`. -/
theorem norm_rpow_le_of_mem_Icc (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) {k₀ : ℕ}
    (hk₁ : 1 ≤ k₀) (hak : 0 < a k₀) {h θ p : ℝ} (hh0 : 0 < h) (hk₀h : (k₀ : ℝ) * h ≤ π / 4)
    (hθ1 : h ≤ θ) (hθ2 : θ ≤ 2 * h) (hp : 2 ≤ p) :
    ‖(1 - Complex.exp (θ * Complex.I)) / (1 - boundary a θ)‖ ^ p ≤
      (2 * π / (k₀ * a k₀)) ^ p + (π ^ 2 / ((k₀ * a k₀) * h)) ^ (p - 2) *
        (8 * π ^ 2 / (k₀ * a k₀) ^ 2) * tailMass a h * ((1 - boundary a θ)⁻¹).re := by
  set g := 1 - boundary a θ with hg
  set c : ℝ := (k₀ : ℝ) * a k₀ with hcdef
  have hk1 : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₁
  have hc : 0 < c := by positivity
  have hθ0 : 0 < θ := by linarith
  have hpi := Real.pi_pos
  have hnum : ‖1 - Complex.exp (θ * Complex.I)‖ ≤ 2 * h := by
    have := norm_one_sub_exp_le θ
    rw [abs_of_pos hθ0] at this; linarith
  have hk₀θ : (k₀ : ℝ) * θ ≤ π / 2 := by nlinarith
  have hre : 2 / π ^ 2 * c * h ^ 2 ≤ g.re := by
    have h1 := re_one_sub_boundary_ge ha hs k₀ (θ := θ)
      (by rw [abs_of_nonneg (by positivity)]; linarith)
    have h2 : c * h ^ 2 ≤ (k₀ : ℝ) ^ 2 * a k₀ * θ ^ 2 := by
      rw [hcdef]
      have : (k₀ : ℝ) * a k₀ ≤ (k₀ : ℝ) ^ 2 * a k₀ := by nlinarith
      have : h ^ 2 ≤ θ ^ 2 := by nlinarith
      nlinarith [mul_le_mul this ‹(k₀ : ℝ) * a k₀ ≤ (k₀ : ℝ) ^ 2 * a k₀› (by positivity)
        (by positivity)]
    have : 2 / π ^ 2 * c * h ^ 2 ≤ 2 / π ^ 2 * (k₀ : ℝ) ^ 2 * a k₀ * θ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / π ^ 2)
      linarith
    linarith
  have hrepos : 0 < g.re := lt_of_lt_of_le (by positivity) hre
  have hgn : g.re ≤ ‖g‖ := Complex.re_le_norm g
  have hgpos : 0 < ‖g‖ := lt_of_lt_of_le hrepos hgn
  set X := ‖(1 - Complex.exp (θ * Complex.I)) / g‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  have hXg : X * ‖g‖ ≤ 2 * h := by
    rw [hX, norm_div, div_mul_cancel₀ _ hgpos.ne']; exact hnum
  have hXmax : X ≤ π ^ 2 / (c * h) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : X * (2 / π ^ 2 * c * h ^ 2) ≤ 2 * h :=
      le_trans (mul_le_mul_of_nonneg_left (hre.trans hgn) hX0) hXg
    have h2 : X * (c * h) * (2 * h) ≤ π ^ 2 * (2 * h) := by
      have : X * (2 / π ^ 2 * c * h ^ 2) * π ^ 2 = X * (c * h) * (2 * h) := by
        field_simp
      nlinarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hreinv : (g⁻¹).re = g.re / ‖g‖ ^ 2 := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  have hreinv0 : 0 ≤ (g⁻¹).re := by rw [hreinv]; positivity
  have hT0 := tailMass_nonneg ha h
  have hsecond : 0 ≤ (π ^ 2 / (c * h)) ^ (p - 2) * (8 * π ^ 2 / c ^ 2) * tailMass a h * (g⁻¹).re := by
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ π ^ 2 / (c * h)) (p - 2)
    positivity
  by_cases hcase : c * h / π ≤ ‖g‖
  · -- non-resonant point
    have hXb : X ≤ 2 * π / c := by
      rw [le_div_iff₀ hc]
      have h1 : X * (c * h / π) ≤ 2 * h := le_trans (mul_le_mul_of_nonneg_left hcase hX0) hXg
      have : X * (c * h / π) * π = X * c * h := by field_simp
      nlinarith
    have := Real.rpow_le_rpow hX0 hXb (by linarith : (0 : ℝ) ≤ p)
    linarith
  · -- resonant point
    push Not at hcase
    set m := c * h / π with hm
    have hm0 : 0 < m := by positivity
    have him := im_one_sub_boundary ha hs h θ
    have himle : |g.im| ≤ ‖g‖ := Complex.abs_im_le_norm g
    have hlo := loSin_ge ha hs hk₀h hθ0.le hθ2
    have hlo' : 2 * m ≤ loSin a h θ := by
      have : 2 / π * c * h ≤ 2 / π * c * θ := by
        have := mul_le_mul_of_nonneg_left hθ1 (by positivity : (0 : ℝ) ≤ 2 / π * c)
        linarith
      have e : 2 * m = 2 / π * c * h := by rw [hm]; ring
      linarith
    have hhi : m ≤ |hiSin a h θ| := by
      rw [← hg] at him
      rw [him, abs_neg] at himle
      have := (abs_lt.mp (lt_of_le_of_lt himle hcase)).2
      rw [abs_of_neg (by linarith)]
      linarith
    have hV := hiCos_le_re ha hs h θ
    have hm2 : m ^ 2 ≤ 2 * tailMass a h * g.re := by
      rcases lt_or_eq_of_le hT0 with hT | hT
      · have hamgm := mul_abs_hiSin_le ha hs h θ (m / tailMass a h) (by positivity)
        have h1 : m / tailMass a h * m ≤ m / tailMass a h * |hiSin a h θ| :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
        have h2 : m / tailMass a h * m ≤ (m / tailMass a h) ^ 2 / 2 * tailMass a h + g.re := by
          linarith
        have e1 : m / tailMass a h * m = m ^ 2 / tailMass a h := by ring
        have e2 : (m / tailMass a h) ^ 2 / 2 * tailMass a h = m ^ 2 / tailMass a h / 2 := by
          field_simp
        rw [e1, e2] at h2
        have h3 : m ^ 2 / tailMass a h / 2 ≤ g.re := by linarith
        rw [div_div, div_le_iff₀ (by positivity)] at h3
        linarith
      · exfalso
        have hamgm := mul_abs_hiSin_le ha hs h θ ((g.re + 1) / m) (by positivity)
        rw [← hT] at hamgm
        have h1 : (g.re + 1) / m * m ≤ (g.re + 1) / m * |hiSin a h θ| :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
        have e : (g.re + 1) / m * m = g.re + 1 := by field_simp
        rw [e] at h1
        linarith
    -- the resonant estimate `X² ≤ 8π² T Re(g⁻¹)/c²`
    have hX2 : X ^ 2 ≤ 8 * π ^ 2 / c ^ 2 * tailMass a h * (g⁻¹).re := by
      have hXn : X = ‖1 - Complex.exp (θ * Complex.I)‖ / ‖g‖ := by rw [hX, norm_div]
      have key : X ^ 2 * m ^ 2 ≤ 8 * h ^ 2 * tailMass a h * (g⁻¹).re := by
        have hA : X ^ 2 * m ^ 2 ≤ X ^ 2 * (2 * tailMass a h * g.re) :=
          mul_le_mul_of_nonneg_left hm2 (by positivity)
        have hB : X ^ 2 * (2 * tailMass a h * g.re) =
            2 * tailMass a h * ‖1 - Complex.exp (θ * Complex.I)‖ ^ 2 * (g⁻¹).re := by
          rw [hXn, hreinv]; field_simp
        have hC : ‖1 - Complex.exp (θ * Complex.I)‖ ^ 2 ≤ 4 * h ^ 2 := by
          have := norm_nonneg (1 - Complex.exp (θ * Complex.I))
          nlinarith
        have hD : 2 * tailMass a h * ‖1 - Complex.exp (θ * Complex.I)‖ ^ 2 * (g⁻¹).re ≤
            2 * tailMass a h * (4 * h ^ 2) * (g⁻¹).re := by
          have := mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℝ) ≤ 2 * tailMass a h)
          exact mul_le_mul_of_nonneg_right this hreinv0
        have e3 : 2 * tailMass a h * (4 * h ^ 2) * (g⁻¹).re = 8 * h ^ 2 * tailMass a h * (g⁻¹).re := by
          ring
        linarith
      have e : m ^ 2 = c ^ 2 * h ^ 2 / π ^ 2 := by rw [hm]; ring
      have key' : X ^ 2 * (c ^ 2 * h ^ 2 / π ^ 2) ≤ 8 * h ^ 2 * tailMass a h * (g⁻¹).re := by
        rw [← e]; exact key
      have e2 : 8 * π ^ 2 / c ^ 2 * tailMass a h * (g⁻¹).re =
          (8 * h ^ 2 * tailMass a h * (g⁻¹).re) / (c ^ 2 * h ^ 2 / π ^ 2) := by
        field_simp
      rw [e2, le_div_iff₀ (by positivity)]
      exact key'
    rcases eq_or_lt_of_le hX0 with hXz | hXpos
    · have hz : X ^ p = 0 := by rw [← hXz]; exact Real.zero_rpow (by linarith)
      have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * π / c) p
      linarith
    · have hsplit : X ^ p = X ^ (p - 2) * X ^ 2 := by
        rw [← Real.rpow_natCast X 2, ← Real.rpow_add hXpos]; norm_num
      have h1 : X ^ (p - 2) ≤ (π ^ 2 / (c * h)) ^ (p - 2) :=
        Real.rpow_le_rpow hX0 hXmax (by linarith)
      have h2 : X ^ p ≤ (π ^ 2 / (c * h)) ^ (p - 2) * (8 * π ^ 2 / c ^ 2 * tailMass a h * (g⁻¹).re) := by
        rw [hsplit]
        exact mul_le_mul h1 hX2 (by positivity) (Real.rpow_nonneg (by positivity) _)
      have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * π / c) p
      have e : (π ^ 2 / (c * h)) ^ (p - 2) * (8 * π ^ 2 / c ^ 2 * tailMass a h * (g⁻¹).re) =
          (π ^ 2 / (c * h)) ^ (p - 2) * (8 * π ^ 2 / c ^ 2) * tailMass a h * (g⁻¹).re := by ring
      linarith


/-! ## Symmetry and the band integral -/

/-- `R(θ) = (1 - e^{iθ}) / (1 - f(θ))`. -/
def resolv (a : ℕ → ℝ) (θ : ℝ) : ℂ := (1 - Complex.exp (θ * Complex.I)) / (1 - boundary a θ)

lemma exp_neg_conj (θ : ℝ) :
    Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) := by
  rw [← Complex.exp_conj]; congr 1; simp

lemma boundary_neg (a : ℕ → ℝ) (θ : ℝ) :
    boundary a (-θ) = (starRingEnd ℂ) (boundary a θ) := by
  unfold boundary
  rw [Complex.conj_tsum]
  congr 1
  funext k
  rw [map_mul, map_pow, Complex.conj_ofReal, exp_neg_conj]

lemma norm_resolv_neg (a : ℕ → ℝ) (θ : ℝ) : ‖resolv a (-θ)‖ = ‖resolv a θ‖ := by
  unfold resolv
  rw [boundary_neg, exp_neg_conj, ← map_one (starRingEnd ℂ), ← map_sub, ← map_sub, ← map_div₀,
    Complex.norm_conj, map_one]

lemma re_inv_neg (a : ℕ → ℝ) (θ : ℝ) :
    ((1 - boundary a (-θ))⁻¹).re = ((1 - boundary a θ)⁻¹).re := by
  rw [boundary_neg, ← map_one (starRingEnd ℂ), ← map_sub, ← map_inv₀, Complex.conj_re, map_one]

/-- The resonance dichotomy on the full band `h ≤ |θ| ≤ 2h`. -/
theorem norm_rpow_le_of_mem_band (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) {k₀ : ℕ}
    (hk₁ : 1 ≤ k₀) (hak : 0 < a k₀) {h θ p : ℝ} (hh0 : 0 < h) (hk₀h : (k₀ : ℝ) * h ≤ π / 4)
    (hθ : θ ∈ band h) (hp : 2 ≤ p) :
    ‖resolv a θ‖ ^ p ≤
      (2 * π / (k₀ * a k₀)) ^ p + (π ^ 2 / ((k₀ * a k₀) * h)) ^ (p - 2) *
        (8 * π ^ 2 / (k₀ * a k₀) ^ 2) * tailMass a h * ((1 - boundary a θ)⁻¹).re := by
  rcases le_or_gt 0 θ with h0 | h0
  · rw [band, mem_ofPred_eq, abs_of_nonneg h0] at hθ
    exact norm_rpow_le_of_mem_Icc ha hs hk₁ hak hh0 hk₀h hθ.1 hθ.2 hp
  · rw [band, mem_ofPred_eq, abs_of_neg h0] at hθ
    have := norm_rpow_le_of_mem_Icc ha hs hk₁ hak hh0 hk₀h hθ.1 hθ.2 hp (a := a)
    have e1 := norm_resolv_neg a (-θ)
    have e2 := re_inv_neg a (-θ)
    rw [neg_neg] at e1 e2
    rw [e1, e2]
    exact this

lemma volume_band_le (h : ℝ) : volume (band h) ≤ ENNReal.ofReal (2 * h) := by
  rcases le_or_gt 0 h with hh | hh
  · have hsub : band h ⊆ Icc (-(2 * h)) (-h) ∪ Icc h (2 * h) := by
      intro φ hφ
      rcases le_or_gt 0 φ with h0 | h0
      · right; rw [band, mem_ofPred_eq, abs_of_nonneg h0] at hφ; exact hφ
      · left; rw [band, mem_ofPred_eq, abs_of_neg h0] at hφ; constructor <;> linarith [hφ.1, hφ.2]
    calc volume (band h) ≤ volume (Icc (-(2 * h)) (-h) ∪ Icc h (2 * h)) := measure_mono hsub
      _ ≤ volume (Icc (-(2 * h)) (-h)) + volume (Icc h (2 * h)) := measure_union_le _ _
      _ = ENNReal.ofReal (2 * h) := by
        rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
  · have : band h = ∅ := by
      ext φ; simp only [band, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith [abs_nonneg φ]
    rw [this]; simp

lemma one_sub_genFunR_pos (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) {k₀ : ℕ} (hk₁ : 1 ≤ k₀)
    (hak : 0 < a k₀) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < 1 - genFunR a r := by
  have hS := summable_genFunR ha hs hr0 hr1.le
  have hd : HasSum (fun k => a k - a k * r ^ k) (1 - genFunR a r) := hs.sub hS.hasSum
  have hnn : ∀ k, 0 ≤ a k - a k * r ^ k := fun k => by
    have : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1.le
    nlinarith [ha k]
  have h1 := le_hasSum hd k₀ (fun j _ => hnn j)
  have h2 : r ^ k₀ < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  nlinarith

/-- **Band estimate.** `∫_{h ≤ |θ| ≤ 2h} ‖R‖^p ≤ 2h (2π/c)^p + 30π h (π²/(ch))^{p-2} (8π²/c²)`. -/
theorem lintegral_band_rpow_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (haper : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1) {k₀ : ℕ}
    (hk₁ : 1 ≤ k₀) (hak : 0 < a k₀) {h p : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hk₀h : (k₀ : ℝ) * h ≤ π / 4) (hp : 2 ≤ p) :
    ∫⁻ θ in band h, ENNReal.ofReal (‖resolv a θ‖ ^ p) ≤
      ENNReal.ofReal (2 * h * (2 * π / (k₀ * a k₀)) ^ p + 30 * π * h *
        ((π ^ 2 / ((k₀ * a k₀) * h)) ^ (p - 2) * (8 * π ^ 2 / (k₀ * a k₀) ^ 2))) := by
  set A := (2 * π / (k₀ * a k₀)) ^ p with hA
  set B := (π ^ 2 / ((k₀ * a k₀) * h)) ^ (p - 2) * (8 * π ^ 2 / (k₀ * a k₀) ^ 2) with hB
  have hk1 : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₁
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
  have hT0 := tailMass_nonneg ha h
  have hFpos := one_sub_genFunR_pos ha hs hk₁ hak (r := 1 - h) (by linarith) (by linarith)
  have hTle := tailMass_le ha hs hh0 (by linarith)
  calc ∫⁻ θ in band h, ENNReal.ofReal (‖resolv a θ‖ ^ p)
      ≤ ∫⁻ θ in band h, (ENNReal.ofReal A +
          ENNReal.ofReal (B * tailMass a h) * ENNReal.ofReal (((1 - boundary a θ)⁻¹).re)) := by
        refine setLIntegral_mono' (measurableSet_band h) fun θ hθ => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hA0]
        · refine ENNReal.ofReal_le_ofReal ?_
          have := norm_rpow_le_of_mem_band ha hs hk₁ hak hh0 hk₀h hθ hp
          rw [hA, hB]; linarith
        · have : 0 ≤ ((1 - boundary a θ)⁻¹).re := by
            rw [Complex.inv_re]
            have hg : 0 ≤ (1 - boundary a θ).re := by
              exact HasSum.nonneg (fun k => mul_nonneg (ha k)
                (by linarith [Real.cos_le_one (k * θ)])) (hasSum_re_one_sub_boundary ha hs θ)
            exact div_nonneg hg (Complex.normSq_nonneg _)
          exact mul_nonneg (mul_nonneg hB0 hT0) this
    _ = ENNReal.ofReal A * volume (band h) + ENNReal.ofReal (B * tailMass a h) *
          ∫⁻ θ in band h, ENNReal.ofReal (((1 - boundary a θ)⁻¹).re) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (2 * h) + ENNReal.ofReal (B * tailMass a h) *
          ENNReal.ofReal (10 * π * h * (1 - genFunR a (1 - h))⁻¹) := by
        gcongr
        · exact volume_band_le h
        · exact lintegral_band_re_inv_le ha hs haper hh0 hh1
    _ = ENNReal.ofReal (2 * h * A + B * tailMass a h * (10 * π * h * (1 - genFunR a (1 - h))⁻¹)) := by
        rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    _ ≤ ENNReal.ofReal (2 * h * A + 30 * π * h * B) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : tailMass a h * (1 - genFunR a (1 - h))⁻¹ ≤ 3 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hFpos]; linarith
        have e : B * tailMass a h * (10 * π * h * (1 - genFunR a (1 - h))⁻¹) =
            (10 * π * h * B) * (tailMass a h * (1 - genFunR a (1 - h))⁻¹) := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 10 * π * h * B)
        nlinarith


/-! ## Dyadic summation and the main theorem -/

lemma exists_pos_coeff (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (haper : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1) :
    ∃ k₀, 1 ≤ k₀ ∧ 0 < a k₀ := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ k, k ≠ 0 → a k = 0 := fun k hk =>
    le_antisymm (hcon k (Nat.one_le_iff_ne_zero.mpr hk)) (ha k)
  have ha0 : a 0 = 1 := (hasSum_single 0 (fun k hk => hz k hk)).unique hs
  have h1 : ∑' k, (a k : ℂ) * (-1 : ℂ) ^ k = 1 := by
    rw [tsum_eq_single 0 (fun k hk => by simp [hz k hk])]
    simp [ha0]
  have := haper (-1) (by simp) h1
  norm_num at this

lemma norm_resolv_le_outer (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (haper : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1) {k₀ : ℕ}
    (hk₁ : 1 ≤ k₀) (hak : 0 < a k₀) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ M, 0 ≤ M ∧ ∀ θ ∈ Ioc (-π) π, h₀ ≤ |θ| → ‖resolv a θ‖ ≤ M := by
  obtain ⟨c, hc, hcb⟩ := exists_re_one_sub_boundary_ge ha hs haper (by omega) hak
  refine ⟨1 / (c * h₀), by positivity, fun θ hθ hθ0 => ?_⟩
  have hθpos : 0 < |θ| := lt_of_lt_of_le hh₀ hθ0
  have hre := hcb θ (Ioc_subset_Icc_self hθ)
  have hg : c * |θ| ^ 2 ≤ ‖1 - boundary a θ‖ := by
    rw [sq_abs]; exact hre.trans (Complex.re_le_norm _)
  have hnum := norm_one_sub_exp_le θ
  unfold resolv
  rw [norm_div]
  calc ‖1 - Complex.exp (θ * Complex.I)‖ / ‖1 - boundary a θ‖ ≤ |θ| / (c * |θ| ^ 2) :=
        div_le_div₀ (abs_nonneg _) hnum (by positivity) hg
    _ = 1 / (c * |θ|) := by field_simp
    _ ≤ 1 / (c * h₀) := one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma mul_div_rpow_eq {h C p : ℝ} (hh : 0 < h) (hC : 0 ≤ C) :
    h * (C / h) ^ (p - 2) = C ^ (p - 2) * h ^ (3 - p) := by
  rw [Real.div_rpow hC hh.le]
  have : h ^ (3 - p) = h / h ^ (p - 2) := by
    rw [show 3 - p = 1 - (p - 2) by ring, Real.rpow_sub hh, Real.rpow_one]
  rw [this]
  have : 0 < h ^ (p - 2) := Real.rpow_pos_of_pos hh _
  field_simp

lemma dyadic_rpow_eq {h₀ q : ℝ} (hh₀ : 0 ≤ h₀) (j : ℕ) :
    (h₀ / 2 ^ (j + 1)) ^ q = (h₀ / 2) ^ q * ((1 / 2 : ℝ) ^ q) ^ j := by
  have e : h₀ / 2 ^ (j + 1) = (h₀ / 2) * (1 / 2 : ℝ) ^ j := by
    rw [pow_succ, one_div_pow]; field_simp
  rw [e, Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

lemma lintegral_lt_top_of_cover {f : ℝ → ENNReal} {S O : Set ℝ} {B : ℕ → Set ℝ} {β : ℕ → ℝ}
    (hcover : S ⊆ O ∪ ({0} ∪ ⋃ j, B j)) (hO : ∫⁻ θ in O, f θ < ⊤)
    (hB : ∀ j, ∫⁻ θ in B j, f θ ≤ ENNReal.ofReal (β j)) (hβ0 : ∀ j, 0 ≤ β j)
    (hβs : Summable β) : ∫⁻ θ in S, f θ < ⊤ := by
  have h1 : ∫⁻ θ in S, f θ ≤ (∫⁻ θ in O, f θ) + ((∫⁻ θ in ({0} : Set ℝ), f θ) +
      ∫⁻ θ in ⋃ j, B j, f θ) :=
    (lintegral_mono_set hcover).trans ((lintegral_union_le f _ _).trans
      (add_le_add le_rfl (lintegral_union_le f _ _)))
  have h2 : ∫⁻ θ in ({0} : Set ℝ), f θ = 0 := setLIntegral_measure_zero _ _ (measure_singleton 0)
  have h3 : ∫⁻ θ in ⋃ j, B j, f θ ≤ ENNReal.ofReal (∑' j, β j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hβ0 hβs]
    exact (lintegral_iUnion_le _ _).trans (tsum_le_tsum hB)
  rw [h2, zero_add] at h1
  exact lt_of_le_of_lt (h1.trans (add_le_add le_rfl h3))
    (ENNReal.add_lt_top.mpr ⟨hO, ENNReal.ofReal_lt_top⟩)

/-- `∫_{-π}^{π} ‖R(θ)‖^p dθ < ∞` for `2 ≤ p < 3`. -/
theorem lintegral_rpow_resolv_lt_top (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (haper : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1)
    {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p < 3) :
    ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal (‖resolv a θ‖ ^ p) < ⊤ := by
  obtain ⟨k₀, hk₁, hak⟩ := exists_pos_coeff ha hs haper
  have hk1 : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₁
  have hpi := Real.pi_pos
  set h₀ := min (π / (4 * k₀)) (1 / 2) with hh₀def
  have hh₀ : 0 < h₀ := lt_min (by positivity) (by norm_num)
  have hh₀1 : h₀ ≤ 1 / 2 := min_le_right _ _
  have hh₀k : (k₀ : ℝ) * h₀ ≤ π / 4 := by
    have := min_le_left (π / (4 * k₀)) (1 / 2)
    calc (k₀ : ℝ) * h₀ ≤ k₀ * (π / (4 * k₀)) := by gcongr
      _ = π / 4 := by field_simp
  set hj : ℕ → ℝ := fun j => h₀ / 2 ^ (j + 1) with hhj
  have hj_pos : ∀ j, 0 < hj j := fun j => by positivity
  have hj_le : ∀ j, hj j ≤ h₀ := fun j => by
    simp only [hhj]
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hj_k : ∀ j, (k₀ : ℝ) * hj j ≤ π / 4 := fun j =>
    le_trans (mul_le_mul_of_nonneg_left (hj_le j) (by positivity)) hh₀k
  obtain ⟨M, hM0, hM⟩ := norm_resolv_le_outer ha hs haper hk₁ hak hh₀
  set c : ℝ := (k₀ : ℝ) * a k₀ with hcdef
  have hc : 0 < c := by positivity
  set A := (2 * π / c) ^ p with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  set K := (π ^ 2 / c) ^ (p - 2) * (8 * π ^ 2 / c ^ 2) with hK
  have hK0 : 0 ≤ K := mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
  set β : ℕ → ℝ := fun j => 2 * A * (h₀ / 2) * (1 / 2 : ℝ) ^ j +
    30 * π * K * (h₀ / 2) ^ (3 - p) * ((1 / 2 : ℝ) ^ (3 - p)) ^ j with hβ
  have hβ0 : ∀ j, 0 ≤ β j := fun j => by
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ h₀ / 2) (3 - p)
    have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (3 - p)
    positivity
  have hβs : Summable β := by
    have hq : (1 / 2 : ℝ) ^ (3 - p) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    have hq0 : 0 ≤ (1 / 2 : ℝ) ^ (3 - p) := Real.rpow_nonneg (by norm_num) _
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).add
      ((summable_geometric_of_lt_one hq0 hq).mul_left _)
  have hband : ∀ j, ∫⁻ θ in band (hj j), ENNReal.ofReal (‖resolv a θ‖ ^ p) ≤
      ENNReal.ofReal (β j) := by
    intro j
    refine (lintegral_band_rpow_le ha hs haper hk₁ hak (hj_pos j) ((hj_le j).trans hh₀1)
      (hj_k j) hp2).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have e1 := mul_div_rpow_eq (p := p) (hj_pos j) (by positivity : (0 : ℝ) ≤ π ^ 2 / c)
    have e2 := dyadic_rpow_eq (q := 3 - p) hh₀.le j
    have e3 : π ^ 2 / c / hj j = π ^ 2 / (c * hj j) := by rw [div_div]
    rw [e3] at e1
    have e4 : hj j = h₀ / 2 * (1 / 2 : ℝ) ^ j := by
      simp only [hhj]; rw [pow_succ, one_div_pow]; field_simp
    simp only [hβ, hA, hK]
    rw [← hcdef]
    have e5 : 30 * π * hj j * ((π ^ 2 / (c * hj j)) ^ (p - 2) * (8 * π ^ 2 / c ^ 2)) =
        30 * π * (8 * π ^ 2 / c ^ 2) * (hj j * (π ^ 2 / (c * hj j)) ^ (p - 2)) := by ring
    rw [e5, e1]
    simp only [hhj] at e2 ⊢
    rw [e2]
    have e6 : h₀ / 2 ^ (j + 1) = h₀ / 2 * (1 / 2 : ℝ) ^ j := by
      rw [pow_succ, one_div_pow]; field_simp
    rw [e6]
    ring
  -- covering
  have hcover : Ioc (-π) π ⊆ ({θ | h₀ ≤ |θ|} ∩ Ioc (-π) π) ∪ ({0} ∪ ⋃ j, band (hj j)) := by
    intro θ hθ
    by_cases h1 : h₀ ≤ |θ|
    · exact Or.inl ⟨h1, hθ⟩
    by_cases h2 : θ = 0
    · exact Or.inr (Or.inl h2)
    push Not at h1
    have hθpos : 0 < |θ| := abs_pos.mpr h2
    have hex : ∃ n : ℕ, h₀ / 2 ^ n ≤ |θ| := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hθpos hh₀) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨n, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      rw [lt_div_iff₀ hh₀] at hn
      have : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
    classical
    have hn0 : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0, pow_zero, div_one] at this
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hspec := Nat.find_spec hex
    rw [hm] at hspec
    have hmin := Nat.find_min hex (show m < Nat.find hex by omega)
    push Not at hmin
    refine Or.inr (Or.inr (mem_iUnion.mpr ⟨m, ?_, ?_⟩))
    · exact hspec
    · simp only [hhj]
      rw [pow_succ]
      have : 2 * (h₀ / (2 ^ m * 2)) = h₀ / 2 ^ m := by field_simp
      rw [this]; exact hmin.le
  have hO : ∫⁻ θ in {θ | h₀ ≤ |θ|} ∩ Ioc (-π) π, ENNReal.ofReal (‖resolv a θ‖ ^ p) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' ((measurableSet_le measurable_const
      continuous_abs.measurable).inter measurableSet_Ioc) (g := fun _ => ENNReal.ofReal (M ^ p))
      fun θ hθ => ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg _) (hM θ hθ.2 hθ.1) (by linarith))) ?_
    rw [setLIntegral_const]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (measure_mono inter_subset_right) ?_)
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  exact lintegral_lt_top_of_cover hcover hO hband hβ0 hβs


/-- **The critical window `p ∈ (2, 3)`.** For every aperiodic `F(z) = ∑ aₖ zᵏ` (`aₖ ≥ 0`,
`∑ aₖ = 1`; `F(z) = 1`, `‖z‖ ≤ 1` forces `z = 1`), the function
`θ ↦ (1 - e^{iθ}) / (1 - F(e^{iθ}))` lies in `L^p(-π, π]` for every `p < 3`.
Together with the existence of an aperiodic `F` for which it is not in `L³`, this settles the
range `p ∈ (2, 3]` of the question of Gomilko and Tomilov (arXiv:1701.04357). -/
theorem memLp_of_lt_three (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (haper : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1)
    {p : ENNReal} (hp : p < 3) :
    MemLp (fun θ : ℝ => (1 - Complex.exp (θ * Complex.I)) /
        (1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k)) p
      (volume.restrict (Ioc (-π) π)) := by
  have hfeq : (fun θ : ℝ => (1 - Complex.exp (θ * Complex.I)) /
      (1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k)) = resolv a := rfl
  rw [hfeq]
  have hmeas : AEStronglyMeasurable (resolv a) (volume.restrict (Ioc (-π) π)) := by
    have hnum : Continuous fun θ : ℝ => 1 - Complex.exp (θ * Complex.I) := by fun_prop
    have hden : Continuous fun θ : ℝ => 1 - boundary a θ :=
      continuous_const.sub (continuous_boundary ha hs)
    exact (hnum.measurable.div hden.measurable).aestronglyMeasurable
  have hp_top : p ≠ ⊤ := ne_top_of_lt hp
  have hp3 : p.toReal < 3 := by
    have := (ENNReal.toReal_lt_toReal hp_top (by simp)).mpr hp
    simpa using this
  set q : ℝ := (max 2 p.toReal + 3) / 2 with hq
  have hq2 : 2 ≤ q := by have := le_max_left 2 p.toReal; rw [hq]; linarith [max_lt (by norm_num : (2:ℝ) < 3) hp3]
  have hq3 : q < 3 := by rw [hq]; linarith [max_lt (by norm_num : (2:ℝ) < 3) hp3]
  have hpq : p.toReal ≤ q := by have := le_max_right 2 p.toReal; rw [hq]; linarith
  have hmem : MemLp (resolv a) (ENNReal.ofReal q) (volume.restrict (Ioc (-π) π)) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp; linarith) ENNReal.ofReal_ne_top
      hmeas, ENNReal.toReal_ofReal (by linarith)]
    have e : ∀ θ, ‖resolv a θ‖ₑ ^ q = ENNReal.ofReal (‖resolv a θ‖ ^ q) := fun θ => by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
    simp_rw [e]
    exact lintegral_rpow_resolv_lt_top ha hs haper hq2 hq3
  refine hmem.mono_exponent ?_
  rw [← ENNReal.ofReal_toReal hp_top]
  exact ENNReal.ofReal_le_ofReal hpq


/-- **Critical exponent.** For every aperiodic `F` the function `(1 - e^{iθ})/(1 - F(e^{iθ}))`
is in `L^p(-π, π]` for all `p < 3`, and there is an aperiodic `F` for which it is not in `L³`. -/
theorem memLp_lt_three_and_exists_not_memLp_three :
    (∀ a : ℕ → ℝ, (∀ k, 0 ≤ a k) → HasSum a 1 →
      (∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1) → ∀ p : ENNReal, p < 3 →
      MemLp (fun θ : ℝ => (1 - Complex.exp (θ * Complex.I)) /
          (1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k)) p
        (volume.restrict (Ioc (-π) π))) ∧
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ a 0 = 0 ∧ HasSum a 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1) ∧
      ¬ MemLp (fun θ : ℝ => (1 - Complex.exp (θ * Complex.I)) /
          (1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k)) 3
        (volume.restrict (Ioc (-π) π)) :=
  ⟨fun _ ha hs haper _ hp => memLp_of_lt_three ha hs haper hp,
    OperatorTheoryNotes.RenewalCriticalExponentThree.exists_aperiodic_not_memLp_three⟩

end

end OperatorTheoryNotes.RenewalCriticalWindow
