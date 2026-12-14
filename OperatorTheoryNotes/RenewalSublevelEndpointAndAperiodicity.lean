import Mathlib
import OperatorTheoryNotes.RenewalWeakLThreeAndContinuousTime

/-!
# Sublevel sets of `1 - F` on the circle and the arithmetic form of aperiodicity

Let `F(z) = ∑_{k ≥ 1} aₖ zᵏ` with `aₖ ≥ 0` and `∑ aₖ = 1` (so `a₀ = 0`), and
`E_ε = {θ ∈ (-π, π] : |1 - F(e^{iθ})| ≤ ε}`. Gomilko and Tomilov (Rev. Mat. Iberoam. 37(3) (2021)
1045–1081, arXiv:1701.04357, remark after the corollary on `L²`) note that for aperiodic `F` and
`α ∈ (0, 1)` one has `|E_ε| ≤ c_α(f) ε^α`, and ask whether `c_α(f)` can be taken independent of
`f`. `RenewalWeakLThreeAndContinuousTime.volume_norm_one_sub_le_le` gives the constant
`10 π² / cos(απ/2)`, which degenerates as `α → 1`. Here the endpoint `α = 1` is proved with an
absolute constant, and aperiodicity is not needed:

* `volume_norm_one_sub_le_eight_arctan`: `|E_ε| ≤ 8 arctan(ε / (2 - ε))` for `0 < ε < 2`;
* `volume_norm_one_sub_le_eight_mul`: `|E_ε| ≤ 8 ε` for every `ε > 0`;
* `volume_norm_one_sub_le_eight_rpow`: `|E_ε| ≤ 8 ε^α` for every `α ∈ [0, 1]`, `ε > 0`.

The exponent `1` cannot be raised: for `F(z) = z`, `|E_ε| ≥ 2 ε` for `ε ∈ (0, 2]`
(`volume_norm_one_sub_exp_ge_two_eps`, `single_one_aperiodic`), so no bound `C ε^α` with `α > 1`
holds uniformly (`not_forall_volume_le_rpow_of_one_lt`).

Proof of the bound (a harmonic majorant in the spirit of Kolmogorov's weak type `(1, 1)` argument).
On the disc, `‖F(z)‖ ≤ ‖z‖ < 1`, so `H = 2 (1 - F)⁻¹ - 1 = (1 + F)/(1 - F)` has `Re H > 0`,
`H(0) = 1`. For `λ > 0` let `q_λ(w) = (w + iλ)/(w - iλ)` and
`h_λ(w) = 2 - (2/π) arg q_λ(w)` (`majorant`), which is `2 ω(w)` for the harmonic measure `ω` of
`{iy : |y| > λ}` in the right half-plane. Then `Re q_λ(w) = (‖w‖² - λ²)/‖w - iλ‖²` (`re_cay`),
so `0 ≤ h_λ ≤ 2` and `h_λ ≥ 1` on `‖w‖ ≥ λ` (`one_le_majorant`); `h_λ ∘ H` is the real part of
a holomorphic function on the disc, so its circle means equal `h_λ(1) = 2 - (4/π) arctan λ`
(`integral_majorant_herg`, `majorant_one`). If `|1 - F(e^{iθ})| ≤ ε < ε'`, continuity of `F` on the
closed disc gives `‖H(ρ e^{iθ})‖ > 2/ε' - 1` for `ρ` close to `1`, and Fatou's lemma yields
`|E_ε| ≤ 2π h_λ(1) = 8 arctan(1/λ)` with `λ = 2/ε' - 1`; finally `ε' ↓ ε`.

Aperiodicity (`aperiodic_iff_no_common_period`): for `aₖ ≥ 0`, `∑ aₖ = 1`, `F(z) = 1` with
`‖z‖ ≤ 1` forces `z = 1` if and only if no `d ≥ 2` divides every `k ≥ 1` with `aₖ ≠ 0`.

Not formalized (proved on paper in the accompanying article): for each fixed `F`,
`ε⁻¹ |E_ε| → 2 ℓ / μ` as `ε ↓ 0`, where `ℓ = gcd {k : aₖ > 0}` and `μ = ∑ k aₖ ∈ [1, ∞]`;
and the lower bound `lim sup_{ε ↓ 0} sup_F ε⁻¹ |E_ε| > 2.52` for the uniform constant.
-/

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace OperatorTheoryNotes.RenewalSublevelEndpointAndAperiodicity

open OperatorTheoryNotes.HerglotzCalderonRenewal OperatorTheoryNotes.RenewalCriticalWindow

noncomputable section

/-! ## The harmonic majorant in the right half-plane -/

/-- `q_λ(w) = (w + iλ) / (w - iλ)`. -/
def cay (l : ℝ) (w : ℂ) : ℂ := (w + l * Complex.I) / (w - l * Complex.I)

/-- `h_λ(w) = 2 - (2/π) arg q_λ(w)`: twice the harmonic measure of `{iy : |y| > λ}` seen from
`w` in the right half-plane. -/
def majorant (l : ℝ) (w : ℂ) : ℝ := 2 - 2 / π * (cay l w).arg

lemma re_cay (l : ℝ) (w : ℂ) :
    (cay l w).re = (‖w‖ ^ 2 - l ^ 2) / Complex.normSq (w - l * Complex.I) := by
  unfold cay
  rw [Complex.div_re, ← add_div, Complex.sq_norm]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.normSq_apply]
  ring

lemma im_cay (l : ℝ) (w : ℂ) :
    (cay l w).im = 2 * l * w.re / Complex.normSq (w - l * Complex.I) := by
  unfold cay
  rw [Complex.div_im, ← sub_div]
  congr 1
  simp
  ring

lemma normSq_sub_pos {l : ℝ} {w : ℂ} (hw : 0 < w.re) :
    0 < Complex.normSq (w - l * Complex.I) := by
  refine Complex.normSq_pos.mpr fun h => ?_
  have := congrArg Complex.re h
  simp at this
  linarith

lemma sub_ne_zero_of_re_pos {l : ℝ} {w : ℂ} (hw : 0 < w.re) : w - l * Complex.I ≠ 0 :=
  fun h => (normSq_sub_pos (l := l) hw).ne' (by rw [h, map_zero])

lemma cay_mem_slitPlane {l : ℝ} (hl : 0 < l) {w : ℂ} (hw : 0 < w.re) :
    cay l w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  rw [im_cay]
  exact (div_pos (by positivity) (normSq_sub_pos hw)).ne'

lemma majorant_nonneg (l : ℝ) (w : ℂ) : 0 ≤ majorant l w := by
  unfold majorant
  have h1 := Complex.arg_le_pi (cay l w)
  have hpi := Real.pi_pos
  have : 2 / π * (cay l w).arg ≤ 2 / π * π := mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [div_mul_cancel₀ _ hpi.ne'] at this
  linarith

/-- `h_λ ≥ 1` on `{‖w‖ ≥ λ}` (Thales: the segment `[-iλ, iλ]` is seen at an angle `≤ π/2`). -/
lemma one_le_majorant {l : ℝ} (hl : 0 ≤ l) {w : ℂ} (h : l ≤ ‖w‖) : 1 ≤ majorant l w := by
  have hre : 0 ≤ (cay l w).re := by
    rw [re_cay]
    exact div_nonneg (by nlinarith) (Complex.normSq_nonneg _)
  have harg : |(cay l w).arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre
  have h2 : (cay l w).arg ≤ π / 2 := (le_abs_self _).trans harg
  have hpi := Real.pi_pos
  unfold majorant
  have : 2 / π * (cay l w).arg ≤ 2 / π * (π / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [show 2 / π * (π / 2) = 1 by field_simp] at this
  linarith

/-- `h_λ(1) = 2 - (4/π) arctan λ`. -/
lemma majorant_one (l : ℝ) : majorant l 1 = 2 - 4 / π * Real.arctan l := by
  set t := Real.arctan l with ht
  have hs : 0 < 1 + l ^ 2 := by positivity
  have hsq : Real.sqrt (1 + l ^ 2) ^ 2 = 1 + l ^ 2 := Real.sq_sqrt hs.le
  have hsq0 : 0 < Real.sqrt (1 + l ^ 2) := Real.sqrt_pos.mpr hs
  have hc : Real.cos (2 * t) = (1 - l ^ 2) / (1 + l ^ 2) := by
    rw [Real.cos_two_mul, ht, Real.cos_arctan, div_pow, hsq]
    field_simp
    ring
  have hsn : Real.sin (2 * t) = 2 * l / (1 + l ^ 2) := by
    rw [Real.sin_two_mul, ht, Real.sin_arctan, Real.cos_arctan]
    field_simp
    rw [hsq]
  have hq : cay l 1 = Complex.cos ((2 * t : ℝ) : ℂ) + Complex.sin ((2 * t : ℝ) : ℂ) * Complex.I := by
    have hne : (1 : ℂ) - l * Complex.I ≠ 0 := sub_ne_zero_of_re_pos (by simp)
    unfold cay
    rw [div_eq_iff hne, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hsn]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im] <;>
      field_simp <;> ring
  have hmem : 2 * t ∈ Ioc (-π) π := by
    have h1 := Real.neg_pi_div_two_lt_arctan l
    have h2 := Real.arctan_lt_pi_div_two l
    constructor <;> [linarith; linarith]
  unfold majorant
  rw [hq, Complex.arg_cos_add_sin_mul_I hmem]
  ring

/-! ## The generating function on the disc -/

variable {a : ℕ → ℝ}

lemma genFun_zero (ha0 : a 0 = 0) : genFun a 0 = 0 := by
  unfold genFun
  rw [tsum_eq_single 0]
  · simp [ha0]
  · intro k hk
    simp [zero_pow hk]

/-- `‖F(z)‖ ≤ ‖z‖` on the closed disc when `a₀ = 0`. -/
lemma norm_genFun_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (ha0 : a 0 = 0) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : ‖genFun a z‖ ≤ ‖z‖ := by
  have hsn : Summable fun k => ‖(a k : ℂ) * z ^ k‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (norm_term_le ha hz) hs.summable
  have hle : ∀ k, ‖(a k : ℂ) * z ^ k‖ ≤ a k * ‖z‖ := by
    intro k
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha k)]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [ha0]
    · exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hz hk.ne') (ha k)
  calc ‖genFun a z‖ ≤ ∑' k, ‖(a k : ℂ) * z ^ k‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ‖z‖ := by
      have := hasSum_le hle hsn.hasSum (hs.mul_right ‖z‖)
      rwa [one_mul] at this

lemma genFun_ne_one_of_mem_ball (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (ha0 : a 0 = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : genFun a z ≠ 1 := by
  rw [mem_ball_zero_iff] at hz
  intro h
  have := norm_genFun_le ha hs ha0 hz.le
  rw [h, norm_one] at this
  linarith

/-- `H = 2 (1 - F)⁻¹ - 1 = (1 + F)/(1 - F)`. -/
def herg (a : ℕ → ℝ) (z : ℂ) : ℂ := 2 * (1 - genFun a z)⁻¹ - 1

lemma herg_zero (ha0 : a 0 = 0) : herg a 0 = 1 := by
  unfold herg
  rw [genFun_zero ha0]
  norm_num

lemma re_herg_pos (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (ha0 : a 0 = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (herg a z).re := by
  have hne := genFun_ne_one_of_mem_ball ha hs ha0 hz
  have hlt : ‖genFun a z‖ < 1 :=
    (norm_genFun_le ha hs ha0 (mem_ball_zero_iff.mp hz).le).trans_lt (mem_ball_zero_iff.mp hz)
  have h0 : 1 - genFun a z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hn : 0 < ‖1 - genFun a z‖ ^ 2 := by have := norm_pos_iff.mpr h0; positivity
  have hre : (herg a z).re = 2 * ((1 - genFun a z)⁻¹).re - 1 := by
    simp [herg]
  rw [hre, re_inv_one_sub_eq hne]
  have : 2 * ((1 - ‖genFun a z‖ ^ 2 + ‖1 - genFun a z‖ ^ 2) / (2 * ‖1 - genFun a z‖ ^ 2)) - 1 =
      (1 - ‖genFun a z‖ ^ 2) / ‖1 - genFun a z‖ ^ 2 := by
    field_simp
    ring
  rw [this]
  exact div_pos (by nlinarith [norm_nonneg (genFun a z)]) hn

lemma norm_herg_ge (a : ℕ → ℝ) (z : ℂ) :
    2 / ‖1 - genFun a z‖ - 1 ≤ ‖herg a z‖ := by
  unfold herg
  have := norm_sub_norm_le (2 * (1 - genFun a z)⁻¹) 1
  rw [norm_mul, norm_inv, norm_one] at this
  simpa [div_eq_mul_inv] using this

lemma differentiableOn_herg (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (ha0 : a 0 = 0) :
    DifferentiableOn ℂ (herg a) (ball 0 1) := by
  unfold herg
  refine ((differentiableOn_const _).mul (((differentiableOn_const _).sub
    (differentiableOn_genFun ha hs)).inv fun z hz => ?_)).sub (differentiableOn_const _)
  exact sub_ne_zero.mpr (Ne.symm (genFun_ne_one_of_mem_ball ha hs ha0 hz))

/-- `Φ = 2 + (2i/π) log q_λ(H)`, holomorphic on the disc with `Re Φ = h_λ ∘ H`. -/
def phi (a : ℕ → ℝ) (l : ℝ) (z : ℂ) : ℂ :=
  2 + (2 / π : ℂ) * Complex.I * Complex.log (cay l (herg a z))

lemma re_phi (a : ℕ → ℝ) (l : ℝ) (z : ℂ) : (phi a l z).re = majorant l (herg a z) := by
  unfold phi majorant
  have : ((2 / π : ℂ)) = ((2 / π : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  simp [Complex.mul_re, Complex.log_im]
  ring

lemma differentiableOn_phi (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (ha0 : a 0 = 0) {l : ℝ}
    (hl : 0 < l) : DifferentiableOn ℂ (phi a l) (ball 0 1) := by
  have hH := differentiableOn_herg ha hs ha0
  have hq : DifferentiableOn ℂ (fun z => cay l (herg a z)) (ball 0 1) := by
    unfold cay
    exact (hH.add (differentiableOn_const _)).div (hH.sub (differentiableOn_const _))
      fun z hz => sub_ne_zero_of_re_pos (re_herg_pos ha hs ha0 hz)
  have hlog : DifferentiableOn ℂ (fun z => Complex.log (cay l (herg a z))) (ball 0 1) :=
    hq.clog fun z hz => cay_mem_slitPlane hl (re_herg_pos ha hs ha0 hz)
  unfold phi
  exact (differentiableOn_const _).add ((differentiableOn_const _).mul hlog)

/-- Mean value property for `h_λ ∘ H` on the circle of radius `ρ < 1`. -/
theorem integral_majorant_herg (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (ha0 : a 0 = 0) {l : ℝ}
    (hl : 0 < l) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ φ in (-π)..π, majorant l (herg a (ρ * circleMap 0 1 φ)) =
      2 * π * (2 - 4 / π * Real.arctan l) := by
  set G : ℂ → ℂ := fun ζ => phi a l (ρ * ζ) with hG
  have hR : 1 < ρ⁻¹ := one_lt_inv_iff₀.mpr ⟨hρ0, hρ1⟩
  have hmaps : MapsTo (fun ζ : ℂ => (ρ : ℂ) * ζ) (ball 0 ρ⁻¹) (ball 0 1) := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
    calc ρ * ‖ζ‖ < ρ * ρ⁻¹ := mul_lt_mul_of_pos_left hζ hρ0
      _ = 1 := mul_inv_cancel₀ hρ0.ne'
  have hGd : DifferentiableOn ℂ G (ball 0 ρ⁻¹) :=
    (differentiableOn_phi ha hs ha0 hl).comp (by fun_prop) hmaps
  have h := integral_poisson_mul_re hR hGd (le_refl 0) zero_lt_one
  have hp : ∀ φ, poisson 0 φ = 1 := fun φ => by simp [poisson]
  simp only [hp, one_mul, hG, re_phi, Complex.ofReal_zero, mul_zero] at h
  rw [h, herg_zero ha0, majorant_one]

/-! ## The endpoint `α = 1` -/

/-- Radii `ρₙ = 1 - 1/(2(n+1)) ∈ [1/2, 1)`, `ρₙ → 1`. -/
def rad (n : ℕ) : ℝ := 1 - 1 / 2 * (1 / ((n : ℝ) + 1))

lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have := n.cast_nonneg (α := ℝ); linarith
  linarith

lemma rad_lt_one (n : ℕ) : rad n < 1 := by
  unfold rad
  have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

lemma tendsto_rad : Tendsto rad atTop (𝓝 1) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)).const_sub (1 : ℝ)
  rw [mul_zero, sub_zero] at this
  exact this

/-- The sublevel bound for a fixed `λ = 2/ε' - 1`, `ε < ε' < 2`. -/
theorem volume_norm_one_sub_le_of_lt (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (ha0 : a 0 = 0)
    {ε ε' : ℝ} (hε : ε < ε') (hε'0 : 0 < ε') (hε'2 : ε' < 2) :
    volume {θ : ℝ | θ ∈ Ioc (-π) π ∧
        ‖1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ ≤ ε} ≤
      ENNReal.ofReal (2 * π * (2 - 4 / π * Real.arctan (2 / ε' - 1))) := by
  have hpi := Real.pi_pos
  set l : ℝ := 2 / ε' - 1 with hl
  have hl0 : 0 < l := by
    rw [hl, sub_pos, lt_div_iff₀ hε'0]; linarith
  set u : ℕ → ℝ → ℝ := fun n φ => majorant l (herg a (rad n * circleMap 0 1 φ)) with hu
  set c : ℝ := 2 * π * (2 - 4 / π * Real.arctan l) with hc
  -- continuity of each `u n`
  have hcont : ∀ n, Continuous (u n) := by
    intro n
    have hd := differentiableOn_phi ha hs ha0 hl0
    have hmem : ∀ φ, (rad n : ℂ) * circleMap 0 1 φ ∈ ball (0 : ℂ) 1 := by
      intro φ
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (rad_pos n)]
      simpa using rad_lt_one n
    have : Continuous fun φ => phi a l ((rad n : ℂ) * circleMap 0 1 φ) :=
      hd.continuousOn.comp_continuous (continuous_const.mul (continuous_circleMap 0 1)) hmem
    have h2 := Complex.continuous_re.comp this
    simpa [Function.comp_def, re_phi] using h2
  have hnn : ∀ n φ, 0 ≤ u n φ := fun n φ => majorant_nonneg _ _
  -- each integral equals `c`
  have hint : ∀ n, ∫⁻ φ in Ioc (-π) π, ENNReal.ofReal (u n φ) = ENNReal.ofReal c := by
    intro n
    have hI := integral_majorant_herg ha hs ha0 hl0 (rad_pos n) (rad_lt_one n)
    rw [intervalIntegral.integral_of_le (by linarith)] at hI
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [hc, ← hI]
    · exact (hcont n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall (hnn n)
  set g : ℝ → ENNReal := fun φ => liminf (fun n => ENNReal.ofReal (u n φ)) atTop with hg
  have hgm : Measurable g :=
    Measurable.liminf fun n => ENNReal.measurable_ofReal.comp (hcont n).measurable
  have hfatou : ∫⁻ φ in Ioc (-π) π, g φ ≤ ENNReal.ofReal c := by
    calc ∫⁻ φ in Ioc (-π) π, g φ
        ≤ liminf (fun n => ∫⁻ φ in Ioc (-π) π, ENNReal.ofReal (u n φ)) atTop :=
          lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp (hcont n).measurable)
      _ = ENNReal.ofReal c := by
          simp_rw [hint]
          exact liminf_const _
  -- the sublevel set lies in `{g ≥ 1}`
  have hsub : {θ : ℝ | θ ∈ Ioc (-π) π ∧
      ‖1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ ≤ ε} ⊆
      {φ | 1 ≤ g φ} ∩ Ioc (-π) π := by
    rintro θ ⟨hθ, hθε⟩
    refine ⟨?_, hθ⟩
    have hbd : ‖1 - genFun a (circleMap 0 1 θ)‖ ≤ ε := by
      rw [← boundary_eq_genFun]; exact hθε
    -- `F(ρₙ e^{iθ}) → F(e^{iθ})`
    have hpt : Tendsto (fun n => (rad n : ℂ) * circleMap 0 1 θ) atTop
        (𝓝[closedBall 0 1] (circleMap 0 1 θ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 1).comp tendsto_rad
        have h2 := this.mul_const (circleMap 0 1 θ)
        simpa using h2
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (rad_pos n)]
        simpa using (rad_lt_one n).le
    have hF := ((continuousOn_genFun ha hs) (circleMap 0 1 θ)
      (circleMap_mem_closedBall 0 zero_le_one θ)).tendsto.comp hpt
    have hN : Tendsto (fun n => ‖1 - genFun a ((rad n : ℂ) * circleMap 0 1 θ)‖) atTop
        (𝓝 ‖1 - genFun a (circleMap 0 1 θ)‖) :=
      (tendsto_const_nhds.sub hF).norm
    have hev : ∀ᶠ n in atTop, ‖1 - genFun a ((rad n : ℂ) * circleMap 0 1 θ)‖ < ε' :=
      hN.eventually (gt_mem_nhds (hbd.trans_lt hε))
    show 1 ≤ liminf (fun n => ENNReal.ofReal (u n θ)) atTop
    have hev2 : ∀ᶠ n in atTop, (1 : ENNReal) ≤ ENNReal.ofReal (u n θ) := by
      filter_upwards [hev] with n hn
      have hz : (rad n : ℂ) * circleMap 0 1 θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (rad_pos n)]
        simpa using rad_lt_one n
      have h0 : 1 - genFun a ((rad n : ℂ) * circleMap 0 1 θ) ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (genFun_ne_one_of_mem_ball ha hs ha0 hz))
      have hpos : 0 < ‖1 - genFun a ((rad n : ℂ) * circleMap 0 1 θ)‖ := norm_pos_iff.mpr h0
      have hH := norm_herg_ge a ((rad n : ℂ) * circleMap 0 1 θ)
      have hlH : l ≤ ‖herg a ((rad n : ℂ) * circleMap 0 1 θ)‖ := by
        refine le_trans ?_ hH
        rw [hl]
        have : 2 / ε' ≤ 2 / ‖1 - genFun a ((rad n : ℂ) * circleMap 0 1 θ)‖ :=
          div_le_div_of_nonneg_left (by norm_num) hpos hn.le
        linarith
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_majorant hl0.le hlH)
    exact Filter.le_liminf_of_le (by isBoundedDefault) hev2
  calc volume {θ : ℝ | θ ∈ Ioc (-π) π ∧
        ‖1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ ≤ ε}
      ≤ volume ({φ | 1 ≤ g φ} ∩ Ioc (-π) π) := measure_mono hsub
    _ = (volume.restrict (Ioc (-π) π)) {φ | 1 ≤ g φ} := by
        rw [Measure.restrict_apply' measurableSet_Ioc]
    _ ≤ ∫⁻ φ in Ioc (-π) π, g φ := by
        have := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Ioc (-π) π))
          hgm.aemeasurable 1
        rwa [one_mul] at this
    _ ≤ ENNReal.ofReal c := hfatou

/-- **Sublevel bound at the endpoint `α = 1`.** For `F(z) = ∑_{k ≥ 1} aₖ zᵏ` (`aₖ ≥ 0`,
`∑ aₖ = 1`, `a₀ = 0`; aperiodicity is not assumed) and `0 < ε < 2`,
`|{θ ∈ (-π, π] : |1 - F(e^{iθ})| ≤ ε}| ≤ 8 arctan(ε / (2 - ε))`. -/
theorem volume_norm_one_sub_le_eight_arctan (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (ha0 : a 0 = 0) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    volume {θ : ℝ | θ ∈ Ioc (-π) π ∧
        ‖1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ ≤ ε} ≤
      ENNReal.ofReal (8 * Real.arctan (ε / (2 - ε))) := by
  have hpi := Real.pi_pos
  -- rewrite the bound of `volume_norm_one_sub_le_of_lt` as `8 arctan(ε'/(2 - ε'))`
  have hval : ∀ ε' : ℝ, 0 < ε' → ε' < 2 →
      2 * π * (2 - 4 / π * Real.arctan (2 / ε' - 1)) = 8 * Real.arctan (ε' / (2 - ε')) := by
    intro ε' h0 h2
    have hl0 : 0 < 2 / ε' - 1 := by rw [sub_pos, lt_div_iff₀ h0]; linarith
    have hinv : (2 / ε' - 1)⁻¹ = ε' / (2 - ε') := by
      have : (2 : ℝ) - ε' ≠ 0 := by linarith
      field_simp
    rw [← hinv, Real.arctan_inv_of_pos hl0]
    field_simp
    ring
  set f : ℝ → ENNReal := fun x => ENNReal.ofReal (8 * Real.arctan (x / (2 - x))) with hf
  have hfc : ContinuousAt f ε := by
    have h2 : (2 : ℝ) - ε ≠ 0 := by linarith
    have : ContinuousAt (fun x : ℝ => 8 * Real.arctan (x / (2 - x))) ε :=
      (continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
        (continuousAt_id.div (continuousAt_const.sub continuousAt_id) h2)))
    exact ENNReal.continuous_ofReal.continuousAt.comp this
  have hev : ∀ᶠ ε' in 𝓝[>] ε, volume {θ : ℝ | θ ∈ Ioc (-π) π ∧
      ‖1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ ≤ ε} ≤ f ε' := by
    have h2 : Iio (2 : ℝ) ∈ 𝓝[>] ε := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε2)
    filter_upwards [self_mem_nhdsWithin, h2] with ε' (h1 : ε < ε') (h2 : ε' < 2)
    have := volume_norm_one_sub_le_of_lt ha hs ha0 h1 (hε.trans h1) h2
    rwa [hval ε' (hε.trans h1) h2] at this
  exact ge_of_tendsto (hfc.tendsto.mono_left nhdsWithin_le_nhds) hev

lemma volume_sublevel_le_two_pi (a : ℕ → ℝ) (ε : ℝ) :
    volume {θ : ℝ | θ ∈ Ioc (-π) π ∧
        ‖1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ ≤ ε} ≤
      ENNReal.ofReal (2 * π) := by
  calc volume {θ : ℝ | θ ∈ Ioc (-π) π ∧
        ‖1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ ≤ ε}
      ≤ volume (Ioc (-π) π) := measure_mono fun θ hθ => hθ.1
    _ = ENNReal.ofReal (2 * π) := by rw [Real.volume_Ioc]; ring_nf

/-- **Linear sublevel bound.** `|{θ ∈ (-π, π] : |1 - F(e^{iθ})| ≤ ε}| ≤ 8 ε` for every `ε > 0`
and every `F ∈ 𝒜⁺` (no aperiodicity). -/
theorem volume_norm_one_sub_le_eight_mul (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (ha0 : a 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    volume {θ : ℝ | θ ∈ Ioc (-π) π ∧
        ‖1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ ≤ ε} ≤
      ENNReal.ofReal (8 * ε) := by
  rcases le_or_gt ε 1 with h1 | h1
  · refine (volume_norm_one_sub_le_eight_arctan ha hs ha0 hε (by linarith)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hq : 0 ≤ ε / (2 - ε) := div_nonneg hε.le (by linarith)
    have h2 : ε / (2 - ε) ≤ ε := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h3 : Real.arctan (ε / (2 - ε)) ≤ ε / (2 - ε) := Real.arctan_le_self hq
    linarith
  · refine (volume_sublevel_le_two_pi a ε).trans (ENNReal.ofReal_le_ofReal ?_)
    have := Real.pi_lt_four
    linarith

/-- **Uniform constant for all `α ∈ [0, 1]`.** `|{θ ∈ (-π, π] : |1 - F(e^{iθ})| ≤ ε}| ≤ 8 ε^α`
for every `α ∈ [0, 1]`, `ε > 0` and `F ∈ 𝒜⁺`; the constant `8` depends neither on `F` nor on
`α`. -/
theorem volume_norm_one_sub_le_eight_rpow (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (ha0 : a 0 = 0) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    volume {θ : ℝ | θ ∈ Ioc (-π) π ∧
        ‖1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ ≤ ε} ≤
      ENNReal.ofReal (8 * ε ^ α) := by
  rcases le_or_gt ε 1 with h1 | h1
  · refine (volume_norm_one_sub_le_eight_mul ha hs ha0 hε).trans (ENNReal.ofReal_le_ofReal ?_)
    have : ε ^ (1 : ℝ) ≤ ε ^ α := Real.rpow_le_rpow_of_exponent_ge hε h1 hα1
    rw [Real.rpow_one] at this
    linarith
  · refine (volume_sublevel_le_two_pi a ε).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 1 ≤ ε ^ α := Real.one_le_rpow h1.le hα0
    have := Real.pi_lt_four
    nlinarith

/-! ## Optimality of the exponent: `F(z) = z` -/

/-- For `F(z) = z`: `|{θ ∈ (-π, π] : |1 - e^{iθ}| ≤ ε}| ≥ 2 ε` for `ε ≤ 2` (trivial for `ε ≤ 0`). -/
theorem volume_norm_one_sub_exp_ge_two_eps {ε : ℝ} (hε2 : ε ≤ 2) :
    ENNReal.ofReal (2 * ε) ≤
      volume {θ : ℝ | θ ∈ Ioc (-π) π ∧ ‖1 - Complex.exp (θ * Complex.I)‖ ≤ ε} := by
  have hpi := Real.pi_gt_three
  calc ENNReal.ofReal (2 * ε) = volume (Ioc (-ε) ε) := by rw [Real.volume_Ioc]; ring_nf
    _ ≤ _ := by
      refine measure_mono fun θ hθ => ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
      refine (norm_one_sub_exp_le θ).trans ?_
      rw [abs_le]
      exact ⟨hθ.1.le, hθ.2⟩

/-- The coefficients of `F(z) = z`. -/
def single : ℕ → ℝ := fun k => if k = 1 then 1 else 0

lemma tsum_single (z : ℂ) : ∑' k, (single k : ℂ) * z ^ k = z := by
  rw [tsum_eq_single 1]
  · simp [single]
  · intro k hk
    simp [single, hk]

/-- `F(z) = z` lies in `𝒜⁺` and is aperiodic. -/
theorem single_one_aperiodic :
    (∀ k, 0 ≤ single k) ∧ HasSum single 1 ∧ single 0 = 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (single k : ℂ) * z ^ k = 1 → z = 1) := by
  refine ⟨fun k => by unfold single; split_ifs <;> norm_num, ?_, by simp [single], ?_⟩
  · have := hasSum_ite_eq (1 : ℕ) (1 : ℝ)
    convert this using 1
    funext k
    simp [single]
  · intro z _ hz
    rwa [tsum_single] at hz

/-- No uniform bound `C ε^α` with `α > 1` holds over `𝒜⁺` (already over aperiodic `F`). -/
theorem not_forall_volume_le_rpow_of_one_lt {α : ℝ} (hα : 1 < α) (C : ℝ) :
    ¬ ∀ a : ℕ → ℝ, (∀ k, 0 ≤ a k) → HasSum a 1 → a 0 = 0 →
      (∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        volume {θ : ℝ | θ ∈ Ioc (-π) π ∧
          ‖1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ ≤ ε} ≤
          ENNReal.ofReal (C * ε ^ α) := by
  intro hall
  obtain ⟨h0, h1, h2, h3⟩ := single_one_aperiodic
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 2 * ε ≤ C * ε ^ α := by
    intro ε hε hε1
    have hb := hall single h0 h1 h2 h3 ε hε hε1
    simp only [tsum_single] at hb
    have hw := (volume_norm_one_sub_exp_ge_two_eps (by linarith)).trans hb
    have hC : 0 ≤ C * ε ^ α := by
      by_contra hneg
      push Not at hneg
      rw [ENNReal.ofReal_of_nonpos hneg.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hw
      linarith
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hw
  -- `C ε^{α - 1} → 0` as `ε → 0`
  have hlim : Tendsto (fun ε : ℝ => C * ε ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ => ε ^ (α - 1)) 0 :=
      Real.continuousAt_rpow_const 0 (α - 1) (Or.inr (by linarith))
    have := (hc.tendsto.const_mul C).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Real.zero_rpow (by linarith : α - 1 ≠ 0)] using this
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * ε ^ (α - 1) < 2 ∧ 0 < ε ∧ ε ≤ 1 := by
    have hI : Iic (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2)),
      self_mem_nhdsWithin, hI] with ε hε1 hε2 hε3
    exact ⟨hε1, hε2, hε3⟩
  obtain ⟨ε, hε1, hε2, hε3⟩ := hev.exists
  have hk := key ε hε2 hε3
  have hsplit : ε ^ α = ε * ε ^ (α - 1) := by
    rw [← Real.rpow_one_add' hε2.le (by linarith)]
    · congr 1; ring
  rw [hsplit] at hk
  nlinarith

/-! ## Aperiodicity as an arithmetic condition -/

/-- **Aperiodicity.** For `aₖ ≥ 0`, `∑ aₖ = 1`: `F(z) = 1`, `‖z‖ ≤ 1` forces `z = 1` iff there is
no `d ≥ 2` dividing every `k ≥ 1` with `aₖ ≠ 0` (i.e. `gcd {k ≥ 1 : aₖ > 0} = 1`). -/
theorem aperiodic_iff_no_common_period {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) :
    (∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1) ↔
      ¬ ∃ d : ℕ, 2 ≤ d ∧ ∀ k, 1 ≤ k → a k ≠ 0 → d ∣ k := by
  constructor
  · rintro haper ⟨d, hd, hdiv⟩
    have hd0 : d ≠ 0 := by omega
    have hprim := Complex.isPrimitiveRoot_exp d hd0
    set ζ := Complex.exp (2 * π * Complex.I / d) with hζ
    have hnorm : ‖ζ‖ = 1 := hprim.norm'_eq_one hd0
    have hsum : ∑' k, (a k : ℂ) * ζ ^ k = 1 := by
      have : ∀ k, (a k : ℂ) * ζ ^ k = (a k : ℂ) := by
        intro k
        by_cases hak : a k = 0
        · simp [hak]
        rcases Nat.eq_zero_or_pos k with hk | hk
        · simp [hk]
        · rw [(hprim.pow_eq_one_iff_dvd k).mpr (hdiv k hk hak), mul_one]
      simp_rw [this]
      rw [← Complex.ofReal_tsum, hs.tsum_eq, Complex.ofReal_one]
    exact hprim.ne_one (by omega) (haper ζ hnorm.le hsum)
  · intro hno z hz hF
    -- every `z^k` with `aₖ ≠ 0` equals `1`
    have hsn : Summable fun k => (a k : ℂ) * z ^ k :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun k => norm_nonneg _)
        (norm_term_le ha hz) hs.summable)
    have hre : HasSum (fun k => a k * (z ^ k).re) 1 := by
      have := (Complex.hasSum_re hsn.hasSum)
      rw [hF] at this
      simpa [Complex.re_ofReal_mul] using this
    have hdiff : HasSum (fun k => a k * (1 - (z ^ k).re)) 0 := by
      have := hs.sub hre
      simpa [mul_sub] using this
    have hnn : ∀ k, 0 ≤ a k * (1 - (z ^ k).re) := by
      intro k
      have h1 : (z ^ k).re ≤ ‖z ^ k‖ := Complex.re_le_norm _
      have h2 : ‖z ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
      exact mul_nonneg (ha k) (by linarith)
    have hzero := (hasSum_zero_iff_of_nonneg hnn).mp hdiff
    have hpow : ∀ k, a k ≠ 0 → z ^ k = 1 := by
      intro k hak
      have hk := congrFun hzero k
      simp only [Pi.zero_apply, mul_eq_zero, hak, false_or, sub_eq_zero] at hk
      have h2 : ‖z ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
      have hsq : (z ^ k).re ^ 2 + (z ^ k).im ^ 2 ≤ 1 := by
        have := Complex.sq_norm (z ^ k)
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg (z ^ k)]
      have him : (z ^ k).im = 0 := by
        rw [← hk] at hsq; nlinarith
      exact Complex.ext (by simp [← hk]) (by simp [him])
    -- some `k ≥ 1` carries mass (otherwise `d = 2` is a common period)
    have hex : ∃ k, 1 ≤ k ∧ a k ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hno ⟨2, le_refl 2, fun k hk hak => absurd (hnone k hk) hak⟩
    obtain ⟨k₁, hk₁, hak₁⟩ := hex
    have hfin : IsOfFinOrder z :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨k₁, hk₁, hpow k₁ hak₁⟩
    have hord : 0 < orderOf z := hfin.orderOf_pos
    have hdvd : ∀ k, 1 ≤ k → a k ≠ 0 → orderOf z ∣ k := fun k _ hak =>
      orderOf_dvd_of_pow_eq_one (hpow k hak)
    have h1 : orderOf z = 1 := by
      by_contra hne
      exact hno ⟨orderOf z, by omega, hdvd⟩
    exact orderOf_eq_one_iff.mp h1

end

end OperatorTheoryNotes.RenewalSublevelEndpointAndAperiodicity
