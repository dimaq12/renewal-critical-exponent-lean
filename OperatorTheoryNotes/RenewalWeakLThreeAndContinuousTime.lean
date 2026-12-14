import Mathlib
import OperatorTheoryNotes.RenewalCriticalWindow

/-!
# Weak `L³` for `(1 - z)(1 - F)⁻¹` and exponential series

Let `F(z) = ∑ aₖ zᵏ` with `aₖ ≥ 0`, `∑ aₖ = 1`, aperiodic. `RenewalCriticalWindow` proves
`R(θ) = (1 - e^{iθ}) / (1 - F(e^{iθ})) ∈ L^p(-π, π]` for `p < 3`, and
`RenewalCriticalExponentThree` gives an aperiodic `F` with `R ∉ L³`. Here:

* `exists_volume_lt_norm_le`: `|{θ ∈ (-π, π] : ‖R(θ)‖ > s}| ≤ C_F s⁻³` (weak `L³`), so the
  endpoint is attained in the Lorentz scale; `weakLThree_and_not_memLp_three` combines this with
  the two results above (question of Gomilko–Tomilov, Rev. Mat. Iberoam. 37(3) (2021) 1045–1081, arXiv:1701.04357, `p ∈ (2, 3]`).
* The proof runs in the right half-plane, which also covers exponential series with real
  frequencies and a drift: for `Φ(z) = d z + 1 - ∑ aₖ e^{-λₖ z}` (`λₖ ≥ 0`, `d ≥ 0`;
  `d > 0` gives the Laplace exponent of a `p`-function with discrete Lévy measure),
  `lintegral_re_le_of_halfPlane` is a local Fatou bound
  `∫_{-2h}^{2h} Re Ψ(-i t) dt ≤ 10 π h Re Ψ(h)` for holomorphic `Ψ` with `Re Ψ ≥ 0` on
  `{Re z > 0}` (Poisson formula on the disc of radius `R` tangent to `i ℝ`, `R → ∞`), giving the
  local Herglotz mass bound `lintegral_re_inv_symb_le`. With the scale-free resonance dichotomy
  `sq_div_norm_symb_le` this yields `exists_volume_lt_le_local` (weak `L³` of `t / Φ(-i t)` near
  `0`), `lintegral_rpow_div_norm_symb_lt_top` (`L^p`, `p < 3`, near `0`) and, with integer
  frequencies, `exists_lintegral_cube_eq_top` (no `L³`); see
  `exponential_series_critical_exponent`.
* `volume_norm_one_sub_le_le`: for aperiodic `F` with `a₀ = 0`, `α ∈ (0, 1)`, `ε > 0`,
  `|{θ : |1 - F(e^{iθ})| ≤ ε}| ≤ 10 π² ε^α / cos(απ/2)`, with a constant independent of `F`
  (Gomilko–Tomilov, Remark after Corollary on `L²`, ask whether `c_α(f)` can be chosen
  independent of `f`). Proof: Chebyshev for `Re ((1 - F)⁻¹)^α ≥ cos(απ/2) |1 - F|^{-α}`.

The endpoint `α = 1` of the last bound, with the explicit constant `8 arctan (ε / (2 - ε)) ≤ 8 ε`
(for `0 < ε < 2`; the linear bound `8 ε` holds for every `ε > 0`), is proved in
`RenewalSublevelEndpointAndAperiodicity`.

Not formalized: the local weak `L³` bound for `t / φ(-i t)` with
`φ(z) = d z + ∫ (1 - e^{-z u}) ν(du)`, `d ≥ 0`, for an arbitrary Lévy measure `ν ≠ 0`
(`∫ min(1, u) ν(du) < ∞`, possibly of infinite mass or not purely atomic); the accompanying
article proves it on paper by the same argument, and only the case of a finite, purely atomic
`ν` is formalised here. Also not formalized: the global `L^p(ℝ)` question for `iθ / Φ(iθ)`; and
the counterexample `t / Φ(-i t) ∉ L³` with a drift `d > 0`: the counterexample here uses `d = 0`,
and the case `d > 0` is proved on paper in the accompanying article.
-/

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace OperatorTheoryNotes.RenewalWeakLThreeAndContinuousTime

open OperatorTheoryNotes.HerglotzCalderonRenewal OperatorTheoryNotes.RenewalCriticalWindow

noncomputable section

/-! ## A local Fatou bound in the right half-plane -/

/-- Approximating points `ε + R (1 - e^{i t / R})`, which tend to `-i t`. -/
def apx (ε R t : ℝ) : ℂ := ε + R * (1 - Complex.exp (((t / R : ℝ) : ℂ) * Complex.I))

lemma re_apx_pos {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (t : ℝ) : 0 < (apx ε R t).re := by
  have h1 : (Complex.exp (((t / R : ℝ) : ℂ) * Complex.I)).re ≤ 1 := by
    rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_le_one _
  simp only [apx, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
  nlinarith

lemma continuous_apx (ε R : ℝ) : Continuous (apx ε R) := by
  unfold apx; fun_prop

/-- Finite-stage bound: the Poisson formula on the disc of radius `R` tangent to `i ℝ`. -/
theorem integral_re_apx_le {Ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ Ψ {z | 0 < z.re})
    (hre : ∀ z : ℂ, 0 < z.re → 0 ≤ (Ψ z).re) {ε R h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    (hR : 2 * h ≤ R) :
    ∫ t in (-(2 * h))..(2 * h), (Ψ (apx ε R t)).re ≤ 10 * π * h * (Ψ (ε + h)).re := by
  have hR0 : 0 < R := by linarith
  set G : ℂ → ℂ := fun ζ => Ψ (ε + R * (1 - ζ)) with hGdef
  set R' : ℝ := 1 + ε / (2 * R) with hR'
  have hR'1 : 1 < R' := by have : 0 < ε / (2 * R) := by positivity
                           linarith
  have hmap : MapsTo (fun ζ : ℂ => (ε : ℂ) + R * (1 - ζ)) (ball 0 R') {z | 0 < z.re} := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    have hre' : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
    simp only [mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
    have : R * ‖ζ‖ < R * R' := mul_lt_mul_of_pos_left hζ hR0
    have e : R * R' = R + ε / 2 := by rw [hR']; field_simp
    nlinarith
  have hG : DifferentiableOn ℂ G (ball 0 R') :=
    hd.comp (by fun_prop) hmap
  set r : ℝ := 1 - h / R with hr
  have hhR : h / R ≤ 1 / 2 := by rw [div_le_iff₀ hR0]; linarith
  have hhR0 : 0 < h / R := by positivity
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have hpois := integral_poisson_mul_re hR'1 hG hr0 hr1
  have hGr : G r = Ψ (ε + h) := by
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    simp only [hGdef, hr]; congr 1; push_cast; field_simp; ring
  rw [hGr] at hpois
  set u : ℝ → ℝ := fun φ => (G (circleMap 0 1 φ)).re with hu
  have hGc : ContinuousOn G (closedBall 0 1) := hG.continuousOn.mono (closedBall_subset_ball hR'1)
  have hucont : Continuous u :=
    Complex.continuous_re.comp (hGc.comp_continuous (continuous_circleMap 0 1)
      (fun θ => circleMap_mem_closedBall 0 zero_le_one θ))
  have hu0 : ∀ φ, 0 ≤ u φ := fun φ => hre _ (hmap (by
    rw [mem_ball_zero_iff]; simp; linarith))
  have hcomp : ∀ t, (Ψ (apx ε R t)).re = u (t / R) := by
    intro t; simp [hu, hGdef, apx, circleMap]
  simp_rw [hcomp]
  rw [intervalIntegral.integral_comp_div (f := u) hR0.ne', smul_eq_mul]
  have hab : -(2 * h) / R ≤ 2 * h / R := by
    rw [neg_div]; have : 0 ≤ 2 * h / R := by positivity
    linarith
  have hP := continuous_poisson hr0 hr1
  have hPu : Continuous fun φ => poisson r φ * u φ := hP.mul hucont
  have h1 : ∫ φ in (-(2 * h) / R)..(2 * h / R), u φ ≤
      ∫ φ in (-(2 * h) / R)..(2 * h / R), (5 * (h / R)) * (poisson r φ * u φ) := by
    refine intervalIntegral.integral_mono_on hab (hucont.intervalIntegrable _ _)
      ((continuous_const.mul hPu).intervalIntegrable _ _) fun φ hφ => ?_
    have hφ' : |φ| ≤ 2 * (h / R) := by
      rw [abs_le]; constructor
      · have := hφ.1; rw [neg_div] at this; linarith [show 2 * h / R = 2 * (h / R) by ring]
      · have := hφ.2; linarith [show 2 * h / R = 2 * (h / R) by ring]
    have hPg := poisson_ge hhR0 (by linarith) hφ'
    have : 1 ≤ 5 * (h / R) * poisson r φ := by
      rw [div_le_iff₀ (by positivity)] at hPg; linarith
    have := hu0 φ
    nlinarith
  have h2 : ∫ φ in (-(2 * h) / R)..(2 * h / R), (5 * (h / R)) * (poisson r φ * u φ) ≤
      (5 * (h / R)) * ∫ φ in (-π)..π, poisson r φ * u φ := by
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpi : 3 < π := Real.pi_gt_three
    have h2h : 2 * h / R ≤ 1 := by
      rw [div_le_iff₀ hR0]; linarith
    refine intervalIntegral.integral_mono_interval (by rw [neg_div]; linarith) hab
      (by linarith) ?_ (hPu.intervalIntegrable _ _)
    exact Eventually.of_forall fun φ => mul_nonneg (poisson_nonneg hr0 hr1 φ) (hu0 φ)
  have h3 : ∫ φ in (-π)..π, poisson r φ * u φ = 2 * π * (Ψ (ε + h)).re := hpois
  calc R * ∫ φ in (-(2 * h) / R)..(2 * h / R), u φ
      ≤ R * ((5 * (h / R)) * ∫ φ in (-π)..π, poisson r φ * u φ) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hR0.le
    _ = 10 * π * h * (Ψ (ε + h)).re := by rw [h3]; field_simp; ring

lemma tendsto_apx (t : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => apx (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1 + 2 * h) t) atTop
      (𝓝 (-((t : ℂ) * Complex.I))) := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  set R : ℕ → ℝ := fun n => (n : ℝ) + 1 + 2 * h with hR
  have hRpos : ∀ n, 0 < R n := fun n => by simp only [hR]; positivity
  have hRtop : Tendsto R atTop atTop := by
    simp only [hR]
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : Tendsto (fun n => ε n + t ^ 2 / R n) atTop (𝓝 0) := by
    have := hε0.add ((tendsto_const_nhds (x := t ^ 2)).div_atTop hRtop)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hb
  have hev : ∀ᶠ n in atTop, |t| ≤ R n := hRtop.eventually_ge_atTop |t|
  filter_upwards [hev] with n hn
  set x : ℂ := ((t / R n : ℝ) : ℂ) * Complex.I with hx
  have hxn : ‖x‖ = |t| / R n := by
    rw [hx, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos (hRpos n)]
  have hx1 : ‖x‖ ≤ 1 := by rw [hxn, div_le_one (hRpos n)]; exact hn
  have hE := Complex.norm_exp_sub_one_sub_id_le hx1
  have e : apx (ε n) (R n) t - -((t : ℂ) * Complex.I) =
      (ε n : ℂ) - (R n : ℂ) * (Complex.exp x - 1 - x) := by
    simp only [apx, hx]
    have : (R n : ℂ) ≠ 0 := by exact_mod_cast (hRpos n).ne'
    push_cast; field_simp; ring
  rw [e]
  calc ‖(ε n : ℂ) - (R n : ℂ) * (Complex.exp x - 1 - x)‖
      ≤ ‖(ε n : ℂ)‖ + ‖(R n : ℂ) * (Complex.exp x - 1 - x)‖ := norm_sub_le _ _
    _ ≤ ε n + R n * ‖x‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (hRpos n), abs_of_pos (by simp only [hε]; positivity)]
        gcongr
    _ = ε n + t ^ 2 / R n := by
        rw [hxn, div_pow, sq_abs]; field_simp

/-- **Local Fatou bound in the right half-plane.** Let `Ψ` be holomorphic on `{Re z > 0}` with
nonnegative real part, and at each boundary point `-i t` either continuous from inside or with
`Re Ψ(-i t) ≤ 0`. Then `∫_{-2h}^{2h} Re Ψ(-i t) dt ≤ 10 π h Re Ψ(h)`. -/
theorem lintegral_re_le_of_halfPlane {Ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ Ψ {z | 0 < z.re})
    (hre : ∀ z : ℂ, 0 < z.re → 0 ≤ (Ψ z).re)
    (hbd : ∀ t : ℝ, ContinuousWithinAt Ψ {z | 0 < z.re} (-((t : ℂ) * Complex.I)) ∨
      (Ψ (-((t : ℂ) * Complex.I))).re ≤ 0)
    {h : ℝ} (hh : 0 < h) :
    ∫⁻ t in Icc (-(2 * h)) (2 * h), ENNReal.ofReal (Ψ (-((t : ℂ) * Complex.I))).re ≤
      ENNReal.ofReal (10 * π * h * (Ψ h).re) := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  set R : ℕ → ℝ := fun n => (n : ℝ) + 1 + 2 * h with hR
  have hεpos : ∀ n, 0 < ε n := fun n => by simp only [hε]; positivity
  have hRge : ∀ n, 2 * h ≤ R n := fun n => by
    simp only [hR]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hRpos : ∀ n, 0 < R n := fun n => by linarith [hRge n]
  set g : ℕ → ℝ → ENNReal := fun n t => ENNReal.ofReal (Ψ (apx (ε n) (R n) t)).re with hg
  have hgc : ∀ n, Continuous fun t => (Ψ (apx (ε n) (R n) t)).re := fun n =>
    Complex.continuous_re.comp (hd.continuousOn.comp_continuous (continuous_apx _ _)
      (fun t => re_apx_pos (hεpos n) (hRpos n) t))
  have hgm : ∀ n, Measurable (g n) := fun n => ENNReal.measurable_ofReal.comp (hgc n).measurable
  -- finite stage
  have hstage : ∀ n, ∫⁻ t in Icc (-(2 * h)) (2 * h), g n t ≤
      ENNReal.ofReal (10 * π * h * (Ψ ((ε n : ℂ) + h)).re) := by
    intro n
    have hint := integral_re_apx_le hd hre (hεpos n) hh (hRge n)
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at hint
    have hl := ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Icc (-(2 * h)) (2 * h)))
      (hgc n).integrableOn_Icc
      (Eventually.of_forall fun t => hre _ (re_apx_pos (hεpos n) (hRpos n) t))
    simp only [hg]
    rw [← hl]
    exact ENNReal.ofReal_le_ofReal hint
  -- pointwise
  have hptw : ∀ t : ℝ, ENNReal.ofReal (Ψ (-((t : ℂ) * Complex.I))).re ≤
      liminf (fun n => g n t) atTop := by
    intro t
    rcases hbd t with hc | hle
    · have ht : Tendsto (fun n => apx (ε n) (R n) t) atTop
          (𝓝[{z | 0 < z.re}] (-((t : ℂ) * Complex.I))) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_apx t hh,
          Eventually.of_forall fun n => re_apx_pos (hεpos n) (hRpos n) t⟩
      have := (ENNReal.continuous_ofReal.tendsto _).comp
        ((Complex.continuous_re.tendsto _).comp (hc.tendsto.comp ht))
      exact this.liminf_eq.symm.le
    · rw [ENNReal.ofReal_of_nonpos hle]; exact bot_le
  have hlim : Tendsto (fun n => ENNReal.ofReal (10 * π * h * (Ψ ((ε n : ℂ) + h)).re)) atTop
      (𝓝 (ENNReal.ofReal (10 * π * h * (Ψ h).re))) := by
    have hhpos : (0 : ℝ) < (h : ℂ).re := by simpa using hh
    have hcont : ContinuousAt Ψ (h : ℂ) :=
      (hd.differentiableAt (IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re)
        hhpos)).continuousAt
    have hε0 : Tendsto (fun n => ((ε n : ℂ) + h)) atTop (𝓝 (h : ℂ)) := by
      have : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have := ((Complex.continuous_ofReal.tendsto 0).comp this).add_const (h : ℂ)
      simpa using this
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp (hcont.tendsto.comp hε0)))
  calc ∫⁻ t in Icc (-(2 * h)) (2 * h), ENNReal.ofReal (Ψ (-((t : ℂ) * Complex.I))).re
      ≤ ∫⁻ t in Icc (-(2 * h)) (2 * h), liminf (fun n => g n t) atTop :=
        lintegral_mono fun t => hptw t
    _ ≤ liminf (fun n => ∫⁻ t in Icc (-(2 * h)) (2 * h), g n t) atTop :=
        lintegral_liminf_le hgm
    _ ≤ liminf (fun n => ENNReal.ofReal (10 * π * h * (Ψ ((ε n : ℂ) + h)).re)) atTop :=
        liminf_le_liminf (Eventually.of_forall hstage)
    _ = ENNReal.ofReal (10 * π * h * (Ψ h).re) := hlim.liminf_eq

/-! ## Exponential series and Bernstein symbols -/

variable {a lam : ℕ → ℝ}

/-- Laplace transform `L(z) = ∑ aₖ e^{-λₖ z}` of the discrete measure `∑ aₖ δ_{λₖ}`. -/
def lap (a lam : ℕ → ℝ) (z : ℂ) : ℂ := ∑' k, (a k : ℂ) * Complex.exp (-(lam k : ℂ) * z)

/-- Its restriction to `(0, ∞)`: `∑ aₖ e^{-λₖ x}`. -/
def lapR (a lam : ℕ → ℝ) (x : ℝ) : ℝ := ∑' k, a k * Real.exp (-(lam k) * x)

/-- The Bernstein function `Φ(z) = d z + 1 - L(z)`, reciprocal `Ψ = Φ⁻¹`. -/
def psi (a lam : ℕ → ℝ) (d : ℝ) (z : ℂ) : ℂ := ((d : ℂ) * z + 1 - lap a lam z)⁻¹

/-- Boundary symbol `Φ(-i t) = 1 - ∑ aₖ e^{i λₖ t} - i d t`. -/
def symb (a lam : ℕ → ℝ) (d t : ℝ) : ℂ :=
  (d : ℂ) * (-((t : ℂ) * Complex.I)) + 1 - lap a lam (-((t : ℂ) * Complex.I))

lemma psi_neg_I (d t : ℝ) : psi a lam d (-((t : ℂ) * Complex.I)) = (symb a lam d t)⁻¹ := rfl

lemma norm_lap_term (ha : ∀ k, 0 ≤ a k) (z : ℂ) (k : ℕ) :
    ‖(a k : ℂ) * Complex.exp (-(lam k : ℂ) * z)‖ = a k * Real.exp (-(lam k) * z.re) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha k), Complex.norm_exp]
  congr 2; simp

lemma norm_lap_term_le (ha : ∀ k, 0 ≤ a k) (hl : ∀ k, 0 ≤ lam k) {z : ℂ} (hz : 0 ≤ z.re)
    (k : ℕ) : ‖(a k : ℂ) * Complex.exp (-(lam k : ℂ) * z)‖ ≤ a k := by
  rw [norm_lap_term ha]
  refine mul_le_of_le_one_right (ha k) (Real.exp_le_one_iff.mpr ?_)
  nlinarith [hl k]

lemma differentiableOn_lap (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (hl : ∀ k, 0 ≤ lam k) :
    DifferentiableOn ℂ (lap a lam) {z | 0 < z.re} :=
  Complex.differentiableOn_tsum_of_summable_norm hs.summable (fun k => by fun_prop)
    (isOpen_lt continuous_const Complex.continuous_re)
    (fun k z hz => norm_lap_term_le ha hl (le_of_lt hz) k)

lemma continuousOn_lap (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (hl : ∀ k, 0 ≤ lam k) :
    ContinuousOn (lap a lam) {z | 0 ≤ z.re} :=
  continuousOn_tsum (fun k => by fun_prop) hs.summable
    (fun k z hz => norm_lap_term_le ha hl hz k)

lemma re_one_sub_lap_pos (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (hl : ∀ k, 0 ≤ lam k)
    {k₀ : ℕ} (hak : 0 < a k₀) (hlk : 0 < lam k₀) {z : ℂ} (hz : 0 < z.re) :
    0 < (1 - lap a lam z).re := by
  have hsum : Summable fun k => a k * Real.exp (-(lam k) * z.re) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (ha k) (Real.exp_pos _).le)
      (fun k => by rw [← norm_lap_term ha z k]; exact norm_lap_term_le ha hl hz.le k)
      hs.summable
  have h1 : ‖lap a lam z‖ ≤ ∑' k, a k * Real.exp (-(lam k) * z.re) := by
    unfold lap
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
    · simp_rw [norm_lap_term ha z]; exact hsum
    · simp_rw [norm_lap_term ha z]
  have h2 : ∑' k, a k * Real.exp (-(lam k) * z.re) < 1 := by
    refine hasSum_lt (f := fun k => a k * Real.exp (-(lam k) * z.re)) (i := k₀)
      (fun k => mul_le_of_le_one_right (ha k) (Real.exp_le_one_iff.mpr (by nlinarith [hl k])))
      ?_ hsum.hasSum hs
    have : Real.exp (-(lam k₀) * z.re) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    nlinarith
  have h3 := Complex.re_le_norm (lap a lam z)
  rw [Complex.sub_re, Complex.one_re]
  linarith

lemma re_den_pos (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (hl : ∀ k, 0 ≤ lam k)
    {k₀ : ℕ} (hak : 0 < a k₀) (hlk : 0 < lam k₀) {d : ℝ} (hd : 0 ≤ d) {z : ℂ} (hz : 0 < z.re) :
    0 < ((d : ℂ) * z + 1 - lap a lam z).re := by
  have := re_one_sub_lap_pos ha hs hl hak hlk hz
  have e : ((d : ℂ) * z + 1 - lap a lam z).re = d * z.re + (1 - lap a lam z).re := by
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re]; ring
  rw [e]; nlinarith

lemma re_inv_nonneg_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) : 0 ≤ (w⁻¹).re := by
  rw [Complex.inv_re]; exact div_nonneg hw (Complex.normSq_nonneg _)

lemma differentiableOn_psi (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (hl : ∀ k, 0 ≤ lam k)
    {k₀ : ℕ} (hak : 0 < a k₀) (hlk : 0 < lam k₀) {d : ℝ} (hd : 0 ≤ d) :
    DifferentiableOn ℂ (psi a lam d) {z | 0 < z.re} := by
  unfold psi
  refine (((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const 1)
    |>.sub (differentiableOn_lap ha hs hl)).inv fun z hz => ?_
  intro h0
  have := re_den_pos ha hs hl hak hlk hd (z := z) hz
  have h0' : (d : ℂ) * z + 1 - lap a lam z = 0 := h0
  rw [h0'] at this; simp at this

lemma continuousWithinAt_psi (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (hl : ∀ k, 0 ≤ lam k)
    (d t : ℝ) (h0 : symb a lam d t ≠ 0) :
    ContinuousWithinAt (psi a lam d) {z | 0 < z.re} (-((t : ℂ) * Complex.I)) := by
  have hmem : -((t : ℂ) * Complex.I) ∈ {z : ℂ | 0 ≤ z.re} := by simp
  have hL : ContinuousWithinAt (lap a lam) {z | 0 < z.re} (-((t : ℂ) * Complex.I)) :=
    ((continuousOn_lap ha hs hl) _ hmem).mono fun z (hz : 0 < z.re) => (le_of_lt hz : 0 ≤ z.re)
  unfold psi
  exact ((continuousWithinAt_const.mul continuousWithinAt_id).add continuousWithinAt_const
    |>.sub hL).inv₀ h0

lemma lap_ofReal (a lam : ℕ → ℝ) (x : ℝ) : lap a lam (x : ℂ) = (lapR a lam x : ℂ) := by
  unfold lap lapR
  rw [Complex.ofReal_tsum]
  congr 1; funext k
  push_cast; ring_nf

/-- **Local Herglotz mass in the half-plane.** For a probability `(aₖ)`, frequencies `λₖ ≥ 0`
(some `aₖ λₖ > 0`) and drift `d ≥ 0`, with `Φ(z) = d z + 1 - ∑ aₖ e^{-λₖ z}`,
`∫_{-2h}^{2h} Re Φ(-i t)⁻¹ dt ≤ 10 π h / Φ(h)`. -/
theorem lintegral_re_inv_symb_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (hl : ∀ k, 0 ≤ lam k)
    {k₀ : ℕ} (hak : 0 < a k₀) (hlk : 0 < lam k₀) {d : ℝ} (hd : 0 ≤ d) {h : ℝ} (hh : 0 < h) :
    ∫⁻ t in Icc (-(2 * h)) (2 * h), ENNReal.ofReal ((symb a lam d t)⁻¹).re ≤
      ENNReal.ofReal (10 * π * h / (d * h + 1 - lapR a lam h)) := by
  have hre : ∀ z : ℂ, 0 < z.re → 0 ≤ (psi a lam d z).re := fun z hz =>
    re_inv_nonneg_of_re_nonneg (re_den_pos ha hs hl hak hlk hd hz).le
  have hbd : ∀ t : ℝ, ContinuousWithinAt (psi a lam d) {z | 0 < z.re} (-((t : ℂ) * Complex.I)) ∨
      (psi a lam d (-((t : ℂ) * Complex.I))).re ≤ 0 := by
    intro t
    by_cases h0 : symb a lam d t = 0
    · right; rw [psi_neg_I, h0]; simp
    · left; exact continuousWithinAt_psi ha hs hl d t h0
  have := lintegral_re_le_of_halfPlane (differentiableOn_psi ha hs hl hak hlk hd) hre hbd hh
  simp_rw [psi_neg_I] at this
  have e : (psi a lam d (h : ℂ)).re = (d * h + 1 - lapR a lam h)⁻¹ := by
    unfold psi
    rw [lap_ofReal]
    rw [show (d : ℂ) * h + 1 - (lapR a lam h : ℂ) = ((d * h + 1 - lapR a lam h : ℝ) : ℂ) by
      push_cast; ring]
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [e, ← div_eq_mul_inv] at this
  exact this

/-! ## Real and imaginary parts of the boundary symbol -/

lemma norm_bterm (ha : ∀ k, 0 ≤ a k) (t : ℝ) (k : ℕ) :
    ‖(a k : ℂ) * Complex.exp (((lam k * t : ℝ) : ℂ) * Complex.I)‖ = a k := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (ha k)]

lemma hasSum_lap_boundary (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (t : ℝ) :
    HasSum (fun k => (a k : ℂ) * Complex.exp (((lam k * t : ℝ) : ℂ) * Complex.I))
      (lap a lam (-((t : ℂ) * Complex.I))) := by
  have e : ∀ k, (a k : ℂ) * Complex.exp (-(lam k : ℂ) * (-((t : ℂ) * Complex.I))) =
      (a k : ℂ) * Complex.exp (((lam k * t : ℝ) : ℂ) * Complex.I) := fun k => by
    congr 2; push_cast; ring
  unfold lap
  simp_rw [e]
  exact (Summable.of_norm (by simp_rw [norm_bterm ha t]; exact hs.summable)).hasSum

lemma hasSum_re_symb (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (d t : ℝ) :
    HasSum (fun k => a k * (1 - Real.cos (lam k * t))) (symb a lam d t).re := by
  have h1 := Complex.hasSum_re (hasSum_lap_boundary (lam := lam) ha hs t)
  simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h1
  have h2 := hs.sub h1
  have e : (symb a lam d t).re = 1 - (lap a lam (-((t : ℂ) * Complex.I))).re := by
    simp [symb, Complex.sub_re, Complex.add_re, Complex.mul_re]
  rw [e]
  convert h2 using 1
  funext k; ring

lemma summable_sinq (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (t : ℝ) :
    Summable fun k => a k * Real.sin (lam k * t) := by
  have h1 := Complex.hasSum_im (hasSum_lap_boundary (lam := lam) ha hs t)
  simp only [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h1
  exact h1.summable

lemma im_symb (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (d t : ℝ) :
    (symb a lam d t).im = -(d * t) - ∑' k, a k * Real.sin (lam k * t) := by
  have h1 := Complex.hasSum_im (hasSum_lap_boundary (lam := lam) ha hs t)
  simp only [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h1
  rw [h1.tsum_eq]
  simp [symb, Complex.sub_im, Complex.add_im, Complex.mul_im]

lemma re_symb_nonneg (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (d t : ℝ) :
    0 ≤ (symb a lam d t).re :=
  HasSum.nonneg (fun k => mul_nonneg (ha k) (by linarith [Real.cos_le_one (lam k * t)]))
    (hasSum_re_symb ha hs d t)

lemma symb_neg (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (d t : ℝ) :
    symb a lam d (-t) = (starRingEnd ℂ) (symb a lam d t) := by
  apply Complex.ext
  · rw [Complex.conj_re]
    refine (hasSum_re_symb ha hs d (-t)).unique ?_
    convert hasSum_re_symb (lam := lam) ha hs d t using 2 with k
    rw [mul_neg, Real.cos_neg]
  · rw [Complex.conj_im, im_symb ha hs, im_symb ha hs]
    have : ∑' k, a k * Real.sin (lam k * -t) = -∑' k, a k * Real.sin (lam k * t) := by
      rw [← tsum_neg]; congr 1; funext k; rw [mul_neg, Real.sin_neg]; ring
    rw [this]; ring

lemma norm_symb_neg (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (d t : ℝ) :
    ‖symb a lam d (-t)‖ = ‖symb a lam d t‖ := by
  rw [symb_neg ha hs, Complex.norm_conj]

lemma re_inv_symb_neg (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (d t : ℝ) :
    ((symb a lam d (-t))⁻¹).re = ((symb a lam d t)⁻¹).re := by
  rw [symb_neg ha hs, ← map_inv₀, Complex.conj_re]

/-! ## Low and high frequencies at scale `H` -/

/-- High-frequency sine sum `∑_{λₖ H > π/4} aₖ sin λₖ t`. -/
def qhiSin (a lam : ℕ → ℝ) (H t : ℝ) : ℝ :=
  ∑' k : ℕ, if π / 4 < lam k * H then a k * Real.sin (lam k * t) else 0

/-- Low-frequency sine sum `∑_{λₖ H ≤ π/4} aₖ sin λₖ t`. -/
def qloSin (a lam : ℕ → ℝ) (H t : ℝ) : ℝ :=
  ∑' k : ℕ, if π / 4 < lam k * H then 0 else a k * Real.sin (lam k * t)

/-- High-frequency part `∑_{λₖ H > π/4} aₖ (1 - cos λₖ t)` of `Re Φ(-i t)`. -/
def qhiCos (a lam : ℕ → ℝ) (H t : ℝ) : ℝ :=
  ∑' k : ℕ, if π / 4 < lam k * H then a k * (1 - Real.cos (lam k * t)) else 0

/-- Tail mass `T_H = ∑_{λₖ H > π/4} aₖ`. -/
def qtail (a lam : ℕ → ℝ) (H : ℝ) : ℝ := ∑' k : ℕ, if π / 4 < lam k * H then a k else 0

lemma summable_qhiSin (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (H t : ℝ) :
    Summable fun k : ℕ => if π / 4 < lam k * H then a k * Real.sin (lam k * t) else 0 := by
  refine Summable.of_norm_bounded hs.summable fun k => ?_
  rw [Real.norm_eq_abs]
  refine (abs_ite_le (y := a k) ?_).trans (by split_ifs <;> simp [ha k])
  rw [abs_mul, abs_of_nonneg (ha k)]
  exact mul_le_of_le_one_right (ha k) (Real.abs_sin_le_one _)

lemma summable_qloSin (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (H t : ℝ) :
    Summable fun k : ℕ => if π / 4 < lam k * H then 0 else a k * Real.sin (lam k * t) := by
  refine Summable.of_norm_bounded hs.summable fun k => ?_
  rw [Real.norm_eq_abs]
  split_ifs
  · simp [ha k]
  · rw [abs_mul, abs_of_nonneg (ha k)]
    exact mul_le_of_le_one_right (ha k) (Real.abs_sin_le_one _)

lemma summable_qhiCos (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (H t : ℝ) :
    Summable fun k : ℕ => if π / 4 < lam k * H then a k * (1 - Real.cos (lam k * t)) else 0 := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hs.summable.mul_left 2)
  · split_ifs
    · exact mul_nonneg (ha k) (by linarith [Real.cos_le_one (lam k * t)])
    · exact le_rfl
  · split_ifs
    · nlinarith [ha k, Real.neg_one_le_cos (lam k * t)]
    · nlinarith [ha k]

lemma summable_qtail (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (H : ℝ) :
    Summable fun k : ℕ => if π / 4 < lam k * H then a k else 0 :=
  Summable.of_nonneg_of_le (fun k => by split_ifs <;> simp [ha k])
    (fun k => by split_ifs <;> simp [ha k]) hs.summable

lemma qtail_nonneg (ha : ∀ k, 0 ≤ a k) (H : ℝ) : 0 ≤ qtail a lam H :=
  tsum_nonneg fun (k : ℕ) => by split_ifs <;> simp [ha k]

lemma im_symb_split (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (d H t : ℝ) :
    (symb a lam d t).im = -(d * t) - (qloSin a lam H t + qhiSin a lam H t) := by
  rw [im_symb ha hs, qloSin, qhiSin,
    ← (summable_qloSin ha hs H t).tsum_add (summable_qhiSin ha hs H t)]
  congr 2
  funext k
  split_ifs <;> simp

lemma qhiCos_le_re (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (d H t : ℝ) :
    qhiCos a lam H t ≤ (symb a lam d t).re := by
  refine hasSum_le (fun k => ?_) (summable_qhiCos ha hs H t).hasSum (hasSum_re_symb ha hs d t)
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (ha k) (by linarith [Real.cos_le_one (lam k * t)])

/-- `τ |hi| ≤ τ²/2 · T_H + hi_cos`. -/
lemma mul_abs_qhiSin_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (H t τ : ℝ) (hτ : 0 ≤ τ) :
    τ * |qhiSin a lam H t| ≤ τ ^ 2 / 2 * qtail a lam H + qhiCos a lam H t := by
  have hT := (summable_qtail (lam := lam) ha hs H).hasSum
  have hC := (summable_qhiCos (lam := lam) ha hs H t).hasSum
  have hR : HasSum (fun k : ℕ => τ ^ 2 / 2 * (if π / 4 < lam k * H then a k else 0) +
      (if π / 4 < lam k * H then a k * (1 - Real.cos (lam k * t)) else 0))
      (τ ^ 2 / 2 * qtail a lam H + qhiCos a lam H t) := (hT.mul_left _).add hC
  have hS' := (summable_qhiSin (lam := lam) ha hs H t).hasSum.mul_left τ
  have bound : ∀ k : ℕ, |τ * (if π / 4 < lam k * H then a k * Real.sin (lam k * t) else 0)| ≤
      τ ^ 2 / 2 * (if π / 4 < lam k * H then a k else 0) +
      (if π / 4 < lam k * H then a k * (1 - Real.cos (lam k * t)) else 0) := by
    intro k
    split_ifs
    · rw [abs_mul, abs_of_nonneg hτ]
      have := mul_abs_sin_le (t := τ) (x := lam k * t) (ha k)
      nlinarith
    · simp
  have e : τ * |qhiSin a lam H t| = |τ * qhiSin a lam H t| := by rw [abs_mul, abs_of_nonneg hτ]
  rw [e, abs_le]
  constructor
  · have := hasSum_le (fun k => neg_le_of_abs_le (bound k)) hR.neg hS'
    unfold qhiSin
    linarith
  · exact hasSum_le (fun k => le_of_abs_le (bound k)) hS' hR

/-- Lower bound for the low-frequency sine sum on `[0, 2H]`. -/
lemma qloSin_ge (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (hl : ∀ k, 0 ≤ lam k) {k₀ : ℕ}
    {H t : ℝ} (hk₀ : lam k₀ * H ≤ π / 4) (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * H) :
    2 / π * (lam k₀ * a k₀) * t ≤ qloSin a lam H t := by
  have hk₀' : ¬ π / 4 < lam k₀ * H := not_lt.mpr hk₀
  have hnn : ∀ k : ℕ, 0 ≤ (if π / 4 < lam k * H then 0 else a k * Real.sin (lam k * t)) := by
    intro k
    split_ifs with hk
    · exact le_rfl
    · push Not at hk
      refine mul_nonneg (ha k) (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (hl k) ht0) ?_)
      have : lam k * t ≤ 2 * (lam k * H) := by nlinarith [hl k]
      linarith [Real.pi_pos]
  have h1 := le_hasSum (summable_qloSin ha hs H t).hasSum k₀ (fun j _ => hnn j)
  simp only [hk₀', ite_false] at h1
  have hx : lam k₀ * t ≤ π / 2 := by
    have : lam k₀ * t ≤ 2 * (lam k₀ * H) := by nlinarith [hl k₀]
    linarith
  have h2 := Real.mul_le_sin (mul_nonneg (hl k₀) ht0) hx
  have h3 := mul_le_mul_of_nonneg_left h2 (ha k₀)
  calc 2 / π * (lam k₀ * a k₀) * t = a k₀ * (2 / π * (lam k₀ * t)) := by ring
    _ ≤ a k₀ * Real.sin (lam k₀ * t) := h3
    _ ≤ qloSin a lam H t := h1

lemma exp_neg_le_two_thirds {x : ℝ} (hx : π / 4 < x) : Real.exp (-x) ≤ 2 / 3 := by
  have h1 := Real.add_one_le_exp x
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hpi : 3 < π := Real.pi_gt_three
  have h3 : 0 < Real.exp (-x) := Real.exp_pos _
  nlinarith

lemma summable_lapR (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (hl : ∀ k, 0 ≤ lam k) {x : ℝ}
    (hx : 0 ≤ x) : Summable fun k => a k * Real.exp (-(lam k) * x) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (ha k) (Real.exp_pos _).le)
    (fun k => mul_le_of_le_one_right (ha k) (Real.exp_le_one_iff.mpr (by nlinarith [hl k])))
    hs.summable

/-- `T_H ≤ 3 (1 - L(H))`. -/
lemma qtail_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (hl : ∀ k, 0 ≤ lam k) {H : ℝ}
    (hH : 0 < H) : qtail a lam H ≤ 3 * (1 - lapR a lam H) := by
  have hS := summable_lapR ha hs hl hH.le
  have hdiff : HasSum (fun k => 3 * (a k - a k * Real.exp (-(lam k) * H)))
      (3 * (1 - lapR a lam H)) := (hs.sub hS.hasSum).mul_left 3
  refine hasSum_le (fun k => ?_) (summable_qtail ha hs H).hasSum hdiff
  split_ifs with hk
  · have := exp_neg_le_two_thirds hk
    rw [neg_mul]
    nlinarith [ha k]
  · have : Real.exp (-(lam k) * H) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hl k])
    nlinarith [ha k]

lemma one_sub_lapR_pos (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (hl : ∀ k, 0 ≤ lam k)
    {k₀ : ℕ} (hak : 0 < a k₀) (hlk : 0 < lam k₀) {x : ℝ} (hx : 0 < x) :
    0 < 1 - lapR a lam x := by
  have := re_one_sub_lap_pos ha hs hl hak hlk (z := (x : ℂ)) (by simpa using hx)
  rwa [lap_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_re] at this

/-! ## Scale-free resonance dichotomy -/

/-- **Resonance dichotomy on `[0, 2H]`.** With `c = λ_{k₀} a_{k₀}` and `λ_{k₀} H ≤ π/4`,
`(t / ‖Φ(-i t)‖)² ≤ (π/c)² + (2π²/c²) T_H Re Φ(-i t)⁻¹` for `0 ≤ t ≤ 2H`. -/
theorem sq_div_norm_symb_le_of_nonneg (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (hl : ∀ k, 0 ≤ lam k) {k₀ : ℕ} (hak : 0 < a k₀) (hlk : 0 < lam k₀) {d : ℝ} (hd : 0 ≤ d)
    {H t : ℝ} (hkH : lam k₀ * H ≤ π / 4) (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * H) :
    (t / ‖symb a lam d t‖) ^ 2 ≤ (π / (lam k₀ * a k₀)) ^ 2 +
      2 * π ^ 2 / (lam k₀ * a k₀) ^ 2 * qtail a lam H * ((symb a lam d t)⁻¹).re := by
  set g := symb a lam d t with hg
  set c : ℝ := lam k₀ * a k₀ with hcdef
  have hc : 0 < c := by positivity
  have hpi := Real.pi_pos
  have hT0 := qtail_nonneg (lam := lam) ha H
  have hreg := re_symb_nonneg (lam := lam) ha hs d t
  have hu0 : 0 ≤ (g⁻¹).re := re_inv_nonneg_of_re_nonneg hreg
  have hrest : 0 ≤ 2 * π ^ 2 / c ^ 2 * qtail a lam H * (g⁻¹).re := by positivity
  set X := t / ‖g‖ with hX
  by_cases hg0 : ‖g‖ = 0
  · have : X = 0 := by rw [hX, hg0, div_zero]
    rw [this, zero_pow two_ne_zero]; have := sq_nonneg (π / c); linarith
  have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
  rcases ht0.eq_or_lt with ht | ht
  · have : X = 0 := by rw [hX, ← ht, zero_div]
    rw [this, zero_pow two_ne_zero]; have := sq_nonneg (π / c); linarith
  set m := c * t / π with hm
  have hm0 : 0 < m := by positivity
  have hX0 : 0 ≤ X := by positivity
  by_cases hcase : m ≤ ‖g‖
  · have hXb : X ≤ π / c := by
      rw [hX, div_le_div_iff₀ hgpos hc]
      have : t * c = m * π := by rw [hm]; field_simp
      nlinarith
    have := pow_le_pow_left₀ hX0 hXb 2
    linarith
  · push Not at hcase
    have him := im_symb_split (lam := lam) ha hs d H t
    have himle : |g.im| ≤ ‖g‖ := Complex.abs_im_le_norm g
    have hlo := qloSin_ge ha hs hl hkH ht0 ht2
    have hlo' : 2 * m ≤ qloSin a lam H t := by
      have e : 2 * m = 2 / π * c * t := by rw [hm]; ring
      linarith
    have hdt : 0 ≤ d * t := mul_nonneg hd ht0
    have hhi : m ≤ |qhiSin a lam H t| := by
      rw [← hg] at him
      rw [him] at himle
      have := (abs_lt.mp (lt_of_le_of_lt himle hcase)).1
      rw [abs_of_neg (by linarith)]
      linarith
    have hV := qhiCos_le_re (lam := lam) ha hs d H t
    have hm2 : m ^ 2 ≤ 2 * qtail a lam H * g.re := by
      rcases lt_or_eq_of_le hT0 with hT | hT
      · have hamgm := mul_abs_qhiSin_le (lam := lam) ha hs H t (m / qtail a lam H) (by positivity)
        have h1 : m / qtail a lam H * m ≤ m / qtail a lam H * |qhiSin a lam H t| :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
        have h2 : m / qtail a lam H * m ≤ (m / qtail a lam H) ^ 2 / 2 * qtail a lam H + g.re := by
          linarith
        have e1 : m / qtail a lam H * m = m ^ 2 / qtail a lam H := by ring
        have e2 : (m / qtail a lam H) ^ 2 / 2 * qtail a lam H = m ^ 2 / qtail a lam H / 2 := by
          field_simp
        rw [e1, e2] at h2
        have h3 : m ^ 2 / qtail a lam H / 2 ≤ g.re := by linarith
        rw [div_div, div_le_iff₀ (by positivity)] at h3
        linarith
      · exfalso
        have hamgm := mul_abs_qhiSin_le (lam := lam) ha hs H t ((g.re + 1) / m) (by positivity)
        rw [← hT] at hamgm
        have h1 : (g.re + 1) / m * m ≤ (g.re + 1) / m * |qhiSin a lam H t| :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
        have e : (g.re + 1) / m * m = g.re + 1 := by field_simp
        rw [e] at h1
        linarith
    have hreinv : (g⁻¹).re = g.re / ‖g‖ ^ 2 := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    have key : X ^ 2 * m ^ 2 ≤ 2 * qtail a lam H * t ^ 2 * (g⁻¹).re := by
      have hA : X ^ 2 * m ^ 2 ≤ X ^ 2 * (2 * qtail a lam H * g.re) :=
        mul_le_mul_of_nonneg_left hm2 (by positivity)
      have hB : X ^ 2 * (2 * qtail a lam H * g.re) = 2 * qtail a lam H * t ^ 2 * (g⁻¹).re := by
        rw [hX, hreinv]; field_simp
      linarith
    have e : m ^ 2 = c ^ 2 * t ^ 2 / π ^ 2 := by rw [hm]; ring
    rw [e] at key
    have e2 : 2 * π ^ 2 / c ^ 2 * qtail a lam H * (g⁻¹).re =
        (2 * qtail a lam H * t ^ 2 * (g⁻¹).re) / (c ^ 2 * t ^ 2 / π ^ 2) := by
      field_simp
    have : X ^ 2 ≤ 2 * π ^ 2 / c ^ 2 * qtail a lam H * (g⁻¹).re := by
      rw [e2, le_div_iff₀ (by positivity)]; exact key
    have : 0 ≤ (π / c) ^ 2 := by positivity
    linarith

/-- The resonance dichotomy for `|t| ≤ 2H`. -/
theorem sq_div_norm_symb_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (hl : ∀ k, 0 ≤ lam k) {k₀ : ℕ} (hak : 0 < a k₀) (hlk : 0 < lam k₀) {d : ℝ} (hd : 0 ≤ d)
    {H t : ℝ} (hkH : lam k₀ * H ≤ π / 4) (ht : |t| ≤ 2 * H) :
    (|t| / ‖symb a lam d t‖) ^ 2 ≤ (π / (lam k₀ * a k₀)) ^ 2 +
      2 * π ^ 2 / (lam k₀ * a k₀) ^ 2 * qtail a lam H * ((symb a lam d t)⁻¹).re := by
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    exact sq_div_norm_symb_le_of_nonneg ha hs hl hak hlk hd hkH h0 ht
  · rw [abs_of_neg h0] at ht ⊢
    have := sq_div_norm_symb_le_of_nonneg ha hs hl hak hlk hd hkH (by linarith) ht (d := d)
    rwa [norm_symb_neg ha hs, re_inv_symb_neg ha hs] at this

/-! ## Distribution bound near the origin -/

lemma continuous_symb (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (hl : ∀ k, 0 ≤ lam k) (d : ℝ) :
    Continuous (symb a lam d) := by
  have hL : Continuous fun t : ℝ => lap a lam (-((t : ℂ) * Complex.I)) :=
    (continuousOn_lap ha hs hl).comp_continuous (by fun_prop) (fun t => by simp)
  unfold symb; fun_prop

/-- **Local distribution bound.** If `λ_{k₀} H ≤ π/4` and `s ≥ 2π/c`, then
`|{|t| ≤ 2H : |t| / ‖Φ(-i t)‖ > s}| ≤ 120 π³ H / (c² s²)`. -/
theorem volume_lt_le_local (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (hl : ∀ k, 0 ≤ lam k) {k₀ : ℕ} (hak : 0 < a k₀) (hlk : 0 < lam k₀) {d : ℝ} (hd : 0 ≤ d)
    {H s : ℝ} (hH : 0 < H) (hkH : lam k₀ * H ≤ π / 4) (hs0 : 2 * π / (lam k₀ * a k₀) ≤ s) :
    volume {t : ℝ | |t| ≤ 2 * H ∧ s < |t| / ‖symb a lam d t‖} ≤
      ENNReal.ofReal (120 * π ^ 3 * H / ((lam k₀ * a k₀) ^ 2 * s ^ 2)) := by
  set c : ℝ := lam k₀ * a k₀ with hcdef
  have hc : 0 < c := by positivity
  have hpi := Real.pi_pos
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs0
  set T := qtail a lam H with hT
  have hT0 : 0 ≤ T := qtail_nonneg ha H
  set D := d * H + 1 - lapR a lam H with hD
  have hDpos : 0 < D := by
    have := one_sub_lapR_pos ha hs hl hak hlk hH
    have : 0 ≤ d * H := mul_nonneg hd hH.le
    rw [hD]; linarith
  have hTD : T ≤ 3 * D := by
    have := qtail_le ha hs hl (lam := lam) hH
    have : 0 ≤ d * H := mul_nonneg hd hH.le
    rw [hT, hD]; linarith
  set Q : ℝ := 4 * π ^ 2 * T / (c ^ 2 * s ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set u : ℝ → ℝ := fun t => ((symb a lam d t)⁻¹).re with hu
  have hum : Measurable u :=
    Complex.continuous_re.measurable.comp (continuous_symb ha hs hl d).measurable.inv
  set f : ℝ → ENNReal := fun t => ENNReal.ofReal (Q * u t) with hf
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp (measurable_const.mul hum)
  have hsub : {t : ℝ | |t| ≤ 2 * H ∧ s < |t| / ‖symb a lam d t‖} ⊆
      {t | 1 ≤ f t} ∩ Icc (-(2 * H)) (2 * H) := by
    rintro t ⟨ht, hst⟩
    refine ⟨?_, abs_le.mp ht⟩
    have hdich := sq_div_norm_symb_le ha hs hl hak hlk hd hkH ht
    rw [← hcdef] at hdich
    have hs2 : s ^ 2 < (|t| / ‖symb a lam d t‖) ^ 2 := by
      exact pow_lt_pow_left₀ hst hspos.le (by norm_num)
    have hpc : (π / c) ^ 2 ≤ s ^ 2 / 4 := by
      have h1 : π / c ≤ s / 2 := by
        rw [div_le_div_iff₀ hc (by norm_num)]
        rw [div_le_iff₀ hc] at hs0; linarith
      have := pow_le_pow_left₀ (by positivity) h1 2
      linarith [show (s / 2) ^ 2 = s ^ 2 / 4 by ring]
    have key : 3 / 4 * s ^ 2 ≤ 2 * π ^ 2 / c ^ 2 * T * u t := by
      simp only [hu, hT]; linarith
    show 1 ≤ ENNReal.ofReal (Q * u t)
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Q * u t = 2 * (2 * π ^ 2 / c ^ 2 * T * u t) / s ^ 2 := by
      rw [hQ]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  have hmass := lintegral_re_inv_symb_le ha hs hl hak hlk hd hH (lam := lam)
  calc volume {t : ℝ | |t| ≤ 2 * H ∧ s < |t| / ‖symb a lam d t‖}
      ≤ volume ({t | 1 ≤ f t} ∩ Icc (-(2 * H)) (2 * H)) := measure_mono hsub
    _ = (volume.restrict (Icc (-(2 * H)) (2 * H))) {t | 1 ≤ f t} :=
        (Measure.restrict_apply' measurableSet_Icc).symm
    _ ≤ ∫⁻ t in Icc (-(2 * H)) (2 * H), f t := by
        have := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Icc (-(2 * H)) (2 * H)))
          hfm.aemeasurable 1
        rwa [one_mul] at this
    _ = ENNReal.ofReal Q * ∫⁻ t in Icc (-(2 * H)) (2 * H), ENNReal.ofReal (u t) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun t => ?_
        simp only [hf]
        by_cases hut : 0 ≤ u t
        · rw [ENNReal.ofReal_mul hQ0]
        · push Not at hut
          have : u t = 0 ∨ u t < 0 := Or.inr hut
          exfalso
          exact (not_le.mpr hut) (re_inv_nonneg_of_re_nonneg (re_symb_nonneg ha hs d t))
    _ ≤ ENNReal.ofReal Q * ENNReal.ofReal (10 * π * H / D) := by
        gcongr
    _ = ENNReal.ofReal (Q * (10 * π * H / D)) := (ENNReal.ofReal_mul hQ0).symm
    _ ≤ ENNReal.ofReal (120 * π ^ 3 * H / (c ^ 2 * s ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : Q * (10 * π * H / D) = 40 * π ^ 3 * H / (c ^ 2 * s ^ 2) * (T / D) := by
          rw [hQ]; field_simp; ring
        have hTD' : T / D ≤ 3 := by rw [div_le_iff₀ hDpos]; linarith
        rw [e]
        have h0 : 0 ≤ 40 * π ^ 3 * H / (c ^ 2 * s ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_left hTD' h0
        have e2 : 40 * π ^ 3 * H / (c ^ 2 * s ^ 2) * 3 = 120 * π ^ 3 * H / (c ^ 2 * s ^ 2) := by
          ring
        linarith

/-! ## Weak `L³` near the origin -/

lemma re_symb_ge_sq (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (d : ℝ) (k₀ : ℕ) {t : ℝ}
    (ht : |lam k₀ * t| ≤ π) :
    2 / π ^ 2 * a k₀ * lam k₀ ^ 2 * t ^ 2 ≤ (symb a lam d t).re := by
  have hterm : ∀ k, 0 ≤ a k * (1 - Real.cos (lam k * t)) := fun k =>
    mul_nonneg (ha k) (by linarith [Real.cos_le_one (lam k * t)])
  refine le_trans ?_ (le_hasSum (hasSum_re_symb ha hs d t) k₀ fun j _ => hterm j)
  have hc := Real.cos_le_one_sub_mul_cos_sq ht
  have := mul_le_mul_of_nonneg_left (by linarith : 2 / π ^ 2 * (lam k₀ * t) ^ 2
    ≤ 1 - Real.cos (lam k₀ * t)) (ha k₀)
  nlinarith [this]

/-- `|t| / ‖Φ(-i t)‖ ≤ 1/(c' |t|)` near the origin, `c' = 2 a_{k₀} λ_{k₀}² / π²`. -/
lemma div_norm_symb_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) {k₀ : ℕ} (hak : 0 < a k₀)
    (hlk : 0 < lam k₀) (d : ℝ) {t : ℝ} (ht : |lam k₀ * t| ≤ π) (ht0 : t ≠ 0) :
    |t| / ‖symb a lam d t‖ ≤ 1 / (2 / π ^ 2 * a k₀ * lam k₀ ^ 2 * |t|) := by
  have hpi := Real.pi_pos
  have hta : 0 < |t| := abs_pos.mpr ht0
  have h1 := re_symb_ge_sq (lam := lam) ha hs d k₀ ht
  have h2 := (symb a lam d t).re_le_norm
  have hpos : 0 < 2 / π ^ 2 * a k₀ * lam k₀ ^ 2 * t ^ 2 := by
    have : 0 < t ^ 2 := by positivity
    positivity
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  have : |t| * (2 / π ^ 2 * a k₀ * lam k₀ ^ 2 * |t|) = 2 / π ^ 2 * a k₀ * lam k₀ ^ 2 * t ^ 2 := by
    rw [← sq_abs t]; ring
  rw [this]; linarith

/-- **Weak `L³` near the origin for exponential series.** For a probability `(aₖ)`,
frequencies `λₖ ≥ 0` with `a_{k₀} λ_{k₀} > 0`, and drift `d ≥ 0`, put
`Φ(-i t) = 1 - ∑ aₖ e^{i λₖ t} - i d t`. Then for `δ = π/(4 λ_{k₀})` there is `C` with
`|{|t| ≤ δ : |t| / ‖Φ(-i t)‖ > s}| ≤ C s⁻³` for all `s > 0`. -/
theorem exists_volume_lt_le_local (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (hl : ∀ k, 0 ≤ lam k) {k₀ : ℕ} (hak : 0 < a k₀) (hlk : 0 < lam k₀) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
      volume {t : ℝ | t ∈ Icc (-(π / (4 * lam k₀))) (π / (4 * lam k₀)) ∧
        s < |t| / ‖symb a lam d t‖} ≤ ENNReal.ofReal (C / s ^ 3) := by
  have hpi := Real.pi_pos
  set c : ℝ := lam k₀ * a k₀ with hcdef
  have hc : 0 < c := by positivity
  set c' : ℝ := 2 / π ^ 2 * a k₀ * lam k₀ ^ 2 with hc'def
  have hc' : 0 < c' := by positivity
  set h₀ : ℝ := π / (4 * lam k₀) with hh₀
  have hh₀pos : 0 < h₀ := by positivity
  have hlh₀ : lam k₀ * h₀ = π / 4 := by rw [hh₀]; field_simp
  set s₀ : ℝ := 2 * π / c + 1 / (c' * h₀) with hs₀
  have hs₀pos : 0 < s₀ := by positivity
  refine ⟨2 * h₀ * s₀ ^ 3 + 120 * π ^ 3 / (c ^ 2 * c'), by positivity, fun s hsp => ?_⟩
  rcases lt_or_ge s s₀ with hss | hss
  · calc volume {t : ℝ | t ∈ Icc (-h₀) h₀ ∧ s < |t| / ‖symb a lam d t‖}
        ≤ volume (Icc (-h₀) h₀) := measure_mono fun t ht => ht.1
      _ = ENNReal.ofReal (2 * h₀) := by rw [Real.volume_Icc]; ring_nf
      _ ≤ ENNReal.ofReal ((2 * h₀ * s₀ ^ 3 + 120 * π ^ 3 / (c ^ 2 * c')) / s ^ 3) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ (by positivity)]
          have : s ^ 3 ≤ s₀ ^ 3 := pow_le_pow_left₀ hsp.le hss.le 3
          have : 0 ≤ 120 * π ^ 3 / (c ^ 2 * c') := by positivity
          nlinarith
  · have hA : 0 < 2 * π / c := by positivity
    have hB : 0 < 1 / (c' * h₀) := by positivity
    have hs1 : 1 / (c' * h₀) ≤ s := by rw [hs₀] at hss; linarith
    have hs2 : 2 * π / c ≤ s := by rw [hs₀] at hss; linarith
    set H : ℝ := 1 / (c' * s) with hH
    have hHpos : 0 < H := by positivity
    have hHh₀ : H ≤ h₀ := by
      rw [hH, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hs1
      nlinarith
    have hkH : lam k₀ * H ≤ π / 4 := by
      rw [← hlh₀]; exact mul_le_mul_of_nonneg_left hHh₀ hlk.le
    have hsub : {t : ℝ | t ∈ Icc (-h₀) h₀ ∧ s < |t| / ‖symb a lam d t‖} ⊆
        {t : ℝ | |t| ≤ 2 * H ∧ s < |t| / ‖symb a lam d t‖} := by
      rintro t ⟨ht, hst⟩
      refine ⟨?_, hst⟩
      have ht0 : t ≠ 0 := by
        rintro rfl; simp at hst; linarith
      have htl : |lam k₀ * t| ≤ π := by
        rw [abs_mul, abs_of_pos hlk]
        have : |t| ≤ h₀ := abs_le.mpr ht
        have := mul_le_mul_of_nonneg_left this hlk.le
        linarith
      have hb := div_norm_symb_le (lam := lam) ha hs hak hlk d htl ht0
      rw [← hc'def] at hb
      have hlt : s < 1 / (c' * |t|) := lt_of_lt_of_le hst hb
      have hta : 0 < |t| := abs_pos.mpr ht0
      rw [lt_div_iff₀ (by positivity)] at hlt
      have : |t| ≤ H := by
        rw [hH, le_div_iff₀ (by positivity)]; nlinarith
      linarith
    calc volume {t : ℝ | t ∈ Icc (-h₀) h₀ ∧ s < |t| / ‖symb a lam d t‖}
        ≤ volume {t : ℝ | |t| ≤ 2 * H ∧ s < |t| / ‖symb a lam d t‖} := measure_mono hsub
      _ ≤ ENNReal.ofReal (120 * π ^ 3 * H / (c ^ 2 * s ^ 2)) :=
          volume_lt_le_local ha hs hl hak hlk hd hHpos hkH hs2
      _ ≤ ENNReal.ofReal ((2 * h₀ * s₀ ^ 3 + 120 * π ^ 3 / (c ^ 2 * c')) / s ^ 3) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : 120 * π ^ 3 * H / (c ^ 2 * s ^ 2) = 120 * π ^ 3 / (c ^ 2 * c') / s ^ 3 := by
            rw [hH]; field_simp
          rw [e]
          gcongr
          have : 0 ≤ 2 * h₀ * s₀ ^ 3 := by positivity
          linarith

/-! ## Power series: the weak-`L³` endpoint -/

lemma symb_nat (a : ℕ → ℝ) (θ : ℝ) :
    symb a (fun k => (k : ℝ)) 0 θ = 1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k := by
  unfold symb lap
  simp only [Complex.ofReal_zero, zero_mul, zero_add]
  congr 2; funext k
  rw [← Complex.exp_nat_mul]
  congr 2; push_cast; ring

/-- **Weak `L³` endpoint.** For every aperiodic `F(z) = ∑ aₖ zᵏ` (`aₖ ≥ 0`, `∑ aₖ = 1`) there
is `C` with `|{θ ∈ (-π, π] : ‖(1 - e^{iθ}) / (1 - F(e^{iθ}))‖ > s}| ≤ C s⁻³` for all `s > 0`. -/
theorem exists_volume_lt_norm_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (haper : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
      volume {θ : ℝ | θ ∈ Ioc (-π) π ∧ s < ‖(1 - Complex.exp (θ * Complex.I)) /
        (1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k)‖} ≤
        ENNReal.ofReal (C / s ^ 3) := by
  have hpi := Real.pi_pos
  obtain ⟨k₀, hk₁, hak⟩ := exists_pos_coeff ha hs haper
  have hlk : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₁
  have hl : ∀ k : ℕ, (0 : ℝ) ≤ (k : ℝ) := fun k => k.cast_nonneg
  obtain ⟨C₁, hC₁, hloc⟩ := exists_volume_lt_le_local (lam := fun k => (k : ℝ)) ha hs hl hak hlk
    (le_refl (0 : ℝ))
  obtain ⟨c, hc, hcb⟩ := exists_re_one_sub_boundary_ge ha hs haper (by omega) hak
  set δ : ℝ := π / (4 * (k₀ : ℝ)) with hδ
  have hδpos : 0 < δ := by positivity
  have hδπ : δ ≤ π := by
    rw [hδ, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₁
    nlinarith
  set M : ℝ := 1 / (c * δ) with hM
  have hMpos : 0 < M := by positivity
  refine ⟨C₁ + 2 * π * M ^ 3, by positivity, fun s hsp => ?_⟩
  set E := {θ : ℝ | θ ∈ Ioc (-π) π ∧ s < ‖(1 - Complex.exp (θ * Complex.I)) /
        (1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k)‖} with hE
  rcases lt_or_ge s M with hsM | hsM
  · calc volume E ≤ volume (Ioc (-π) π) := measure_mono fun t ht => ht.1
      _ = ENNReal.ofReal (2 * π) := by rw [Real.volume_Ioc]; ring_nf
      _ ≤ ENNReal.ofReal ((C₁ + 2 * π * M ^ 3) / s ^ 3) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ (by positivity)]
          have : s ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hsp.le hsM.le 3
          nlinarith
  · have hsub : E ⊆ {t : ℝ | t ∈ Icc (-δ) δ ∧ s < |t| / ‖symb a (fun k => (k : ℝ)) 0 t‖} := by
      rintro θ ⟨hθ, hst⟩
      show θ ∈ Icc (-δ) δ ∧ s < |θ| / ‖symb a (fun k => (k : ℝ)) 0 θ‖
      rw [symb_nat]
      set b := 1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k with hb
      have hle : ‖(1 - Complex.exp (θ * Complex.I)) / b‖ ≤ |θ| / ‖b‖ := by
        rw [norm_div]
        exact div_le_div_of_nonneg_right (norm_one_sub_exp_le θ) (norm_nonneg _)
      have hst' : s < |θ| / ‖b‖ := lt_of_lt_of_le hst hle
      refine ⟨?_, hst'⟩
      have hθ0 : θ ≠ 0 := by rintro rfl; simp at hst'; linarith
      have hta : 0 < |θ| := abs_pos.mpr hθ0
      have hre := hcb θ (Ioc_subset_Icc_self hθ)
      have hbre : c * θ ^ 2 ≤ ‖b‖ := by
        refine hre.trans ?_
        have : (1 - boundary a θ) = b := rfl
        rw [this]; exact Complex.re_le_norm _
      have hbpos : 0 < ‖b‖ := lt_of_lt_of_le (by positivity) hbre
      have h1 : |θ| / ‖b‖ ≤ 1 / (c * |θ|) := by
        rw [div_le_div_iff₀ hbpos (by positivity)]
        have : |θ| * (c * |θ|) = c * θ ^ 2 := by rw [← sq_abs θ]; ring
        rw [this]; linarith
      have h2 : s < 1 / (c * |θ|) := lt_of_lt_of_le hst' h1
      rw [lt_div_iff₀ (by positivity)] at h2
      have h3 : |θ| ≤ δ := by
        by_contra hcon
        push Not at hcon
        have : M * (c * δ) = 1 := by rw [hM]; field_simp
        have : s * (c * |θ|) ≥ M * (c * δ) := by
          have := mul_le_mul hsM (mul_le_mul_of_nonneg_left hcon.le hc.le) (by positivity)
            (by positivity)
          linarith
        linarith
      exact abs_le.mp h3
    calc volume E ≤ _ := measure_mono hsub
      _ ≤ ENNReal.ofReal (C₁ / s ^ 3) := hloc s hsp
      _ ≤ ENNReal.ofReal ((C₁ + 2 * π * M ^ 3) / s ^ 3) := by
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr
          have : 0 ≤ 2 * π * M ^ 3 := by positivity
          linarith

/-- **The critical exponent `3` is attained in weak `L³` and not in `L³`.** For every aperiodic
`F` the function `(1 - e^{iθ}) / (1 - F(e^{iθ}))` is in weak `L³(-π, π]` (distribution function
`O(s⁻³)`) and in `L^p` for all `p < 3`; there is an aperiodic `F` for which it is not in `L³`. -/
theorem weakLThree_and_not_memLp_three :
    (∀ a : ℕ → ℝ, (∀ k, 0 ≤ a k) → HasSum a 1 →
      (∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
        volume {θ : ℝ | θ ∈ Ioc (-π) π ∧ s < ‖(1 - Complex.exp (θ * Complex.I)) /
          (1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k)‖} ≤
          ENNReal.ofReal (C / s ^ 3)) ∧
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
  ⟨fun _ ha hs haper => exists_volume_lt_norm_le ha hs haper,
    memLp_lt_three_and_exists_not_memLp_three.1,
    memLp_lt_three_and_exists_not_memLp_three.2⟩

/-! ## Uniform measure of near-resonance sets -/

/-- `Re w^α ≥ cos(απ/2) ‖w‖^α` for `Re w ≥ 0`, `0 ≤ α ≤ 1`. -/
lemma re_cpow_ge {w : ℂ} (hw : 0 ≤ w.re) (hw0 : w ≠ 0) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    Real.cos (α * π / 2) * ‖w‖ ^ α ≤ (w ^ (α : ℂ)).re := by
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.exp_re]
  have hre : (Complex.log w * α).re = Real.log ‖w‖ * α := by
    simp [Complex.mul_re, Complex.log_re]
  have him : (Complex.log w * α).im = w.arg * α := by
    simp [Complex.mul_im, Complex.log_im]
  rw [hre, him, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw0), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  have harg : |w.arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hw
  rw [← Real.cos_abs (w.arg * α)]
  have hpi := Real.pi_pos
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith) ?_
  rw [abs_mul, abs_of_nonneg h0]
  nlinarith

lemma re_cpow_nonneg {w : ℂ} (hw : 0 ≤ w.re) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    0 ≤ (w ^ (α : ℂ)).re := by
  by_cases hw0 : w = 0
  · rw [hw0, Complex.zero_cpow (by exact_mod_cast h0.ne')]; simp
  · refine le_trans ?_ (re_cpow_ge hw hw0 h0.le h1)
    have hpi := Real.pi_pos
    have : 0 ≤ Real.cos (α * π / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
    exact mul_nonneg this (Real.rpow_nonneg (norm_nonneg _) _)

lemma mem_slitPlane_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) (hw0 : w ≠ 0) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hw.lt_or_eq with h | h
  · exact Or.inl h
  · right; intro him; exact hw0 (Complex.ext (by simp [← h]) (by simp [him]))

/-- **Half-plane Fatou bound for `Ψ^α`.** -/
theorem lintegral_re_cpow_inv_symb_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (hl : ∀ k, 0 ≤ lam k) {k₀ : ℕ} (hak : 0 < a k₀) (hlk : 0 < lam k₀) {d : ℝ} (hd : 0 ≤ d)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {h : ℝ} (hh : 0 < h) :
    ∫⁻ t in Icc (-(2 * h)) (2 * h), ENNReal.ofReal (((symb a lam d t)⁻¹) ^ (α : ℂ)).re ≤
      ENNReal.ofReal (10 * π * h * ((psi a lam d h) ^ (α : ℂ)).re) := by
  have hpre : ∀ z : ℂ, 0 < z.re → 0 < (psi a lam d z).re := by
    intro z hz
    have hw := re_den_pos ha hs hl hak hlk hd hz
    have hw0 : (d : ℂ) * z + 1 - lap a lam z ≠ 0 := by
      intro h0; rw [h0] at hw; simp at hw
    unfold psi
    rw [Complex.inv_re]
    exact div_pos hw (Complex.normSq_pos.mpr hw0)
  have hdiff : DifferentiableOn ℂ (fun z => (psi a lam d z) ^ (α : ℂ)) {z | 0 < z.re} :=
    (differentiableOn_psi ha hs hl hak hlk hd).cpow_const fun z hz =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (hpre z hz))
  have hre : ∀ z : ℂ, 0 < z.re → 0 ≤ ((psi a lam d z) ^ (α : ℂ)).re := fun z hz =>
    re_cpow_nonneg (hpre z hz).le hα0 hα1
  have hbd : ∀ t : ℝ, ContinuousWithinAt (fun z => (psi a lam d z) ^ (α : ℂ)) {z | 0 < z.re}
      (-((t : ℂ) * Complex.I)) ∨
      ((psi a lam d (-((t : ℂ) * Complex.I))) ^ (α : ℂ)).re ≤ 0 := by
    intro t
    by_cases h0 : symb a lam d t = 0
    · right
      rw [psi_neg_I, h0, inv_zero, Complex.zero_cpow (by exact_mod_cast hα0.ne')]; simp
    · left
      refine (continuousWithinAt_psi ha hs hl d t h0).cpow continuousWithinAt_const ?_
      rw [psi_neg_I]
      exact mem_slitPlane_of_re_nonneg (re_inv_nonneg_of_re_nonneg (re_symb_nonneg ha hs d t))
        (inv_ne_zero h0)
  have := lintegral_re_le_of_halfPlane hdiff hre hbd hh
  simp_rw [psi_neg_I] at this
  exact this

/-- **Uniform bound for near-resonance sets.** For aperiodic `F(z) = ∑_{k ≥ 1} aₖ zᵏ`
(`aₖ ≥ 0`, `∑ aₖ = 1`, `a₀ = 0`), every `α ∈ (0, 1)` and `ε > 0`,
`|{θ ∈ (-π, π] : |1 - F(e^{iθ})| ≤ ε}| ≤ 10 π² ε^α / cos(απ/2)`, a constant independent of `F`. -/
theorem volume_norm_one_sub_le_le (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (ha0 : a 0 = 0)
    (haper : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    volume {θ : ℝ | θ ∈ Ioc (-π) π ∧
        ‖1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ ≤ ε} ≤
      ENNReal.ofReal (10 * π ^ 2 * ε ^ α / Real.cos (α * π / 2)) := by
  have hpi := Real.pi_pos
  obtain ⟨k₀, hk₁, hak⟩ := exists_pos_coeff ha hs haper
  have hlk : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₁
  have hl : ∀ k : ℕ, (0 : ℝ) ≤ (k : ℝ) := fun k => k.cast_nonneg
  set lam : ℕ → ℝ := fun k => (k : ℝ) with hlam
  have hcos : 0 < Real.cos (α * π / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  -- the mass bound at `h = π / 2`
  have hmass := lintegral_re_cpow_inv_symb_le (lam := lam) ha hs hl hak hlk (le_refl 0) hα0
    hα1.le (h := π / 2) (by positivity)
  rw [show 2 * (π / 2) = π by ring] at hmass
  have hval : ((psi a lam 0 (π / 2 : ℝ)) ^ (α : ℂ)).re ≤ 2 := by
    have hL : lapR a lam (π / 2) ≤ 1 / 2 := by
      have hS := summable_lapR (lam := lam) ha hs hl (x := π / 2) (by positivity)
      have hle : ∀ k, a k * Real.exp (-(lam k) * (π / 2)) ≤ a k * Real.exp (-(π / 2)) := by
        intro k
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; simp [ha0]
        · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (ha k)
          have : (1 : ℝ) ≤ lam k := by simp only [hlam]; exact_mod_cast hk
          nlinarith
      have h1 : lapR a lam (π / 2) ≤ Real.exp (-(π / 2)) := by
        have := hasSum_le hle hS.hasSum (hs.mul_right (Real.exp (-(π / 2))))
        rw [one_mul] at this; exact this
      have h2 : Real.exp (-(π / 2)) ≤ 1 / 2 := by
        have := Real.add_one_le_exp (π / 2)
        have e : Real.exp (-(π / 2)) * Real.exp (π / 2) = 1 := by rw [← Real.exp_add]; simp
        have : 0 < Real.exp (-(π / 2)) := Real.exp_pos _
        nlinarith [Real.pi_gt_three]
      linarith
    have hLnn : 0 ≤ lapR a lam (π / 2) :=
      tsum_nonneg fun k => mul_nonneg (ha k) (Real.exp_pos _).le
    have hpsi : psi a lam 0 ((π / 2 : ℝ) : ℂ) = ((1 - lapR a lam (π / 2))⁻¹ : ℝ) := by
      unfold psi; rw [lap_ofReal]; push_cast; ring
    have hn : ‖psi a lam 0 ((π / 2 : ℝ) : ℂ)‖ ≤ 2 := by
      rw [hpsi, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
        have : 0 < 1 - lapR a lam (π / 2) := by linarith
        positivity)]
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ((psi a lam 0 (π / 2 : ℝ)) ^ (α : ℂ)).re ≤ ‖(psi a lam 0 (π / 2 : ℝ)) ^ (α : ℂ)‖ :=
          Complex.re_le_norm _
      _ = ‖psi a lam 0 (π / 2 : ℝ)‖ ^ α := Complex.norm_cpow_real _ _
      _ ≤ 2 ^ α := Real.rpow_le_rpow (norm_nonneg _) hn hα0.le
      _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
      _ = 2 := Real.rpow_one 2
  have hmass' : ∫⁻ t in Icc (-π) π, ENNReal.ofReal (((symb a lam 0 t)⁻¹) ^ (α : ℂ)).re ≤
      ENNReal.ofReal (10 * π ^ 2) := by
    refine hmass.trans (ENNReal.ofReal_le_ofReal ?_)
    have : 10 * π * (π / 2) * ((psi a lam 0 (π / 2 : ℝ)) ^ (α : ℂ)).re ≤ 10 * π * (π / 2) * 2 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hval) (by positivity)
    have e : 10 * π * (π / 2) * 2 = 10 * π ^ 2 := by ring
    push_cast at this ⊢
    linarith
  -- Chebyshev
  set Q : ℝ := ε ^ α / Real.cos (α * π / 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set v : ℝ → ℝ := fun t => (((symb a lam 0 t)⁻¹) ^ (α : ℂ)).re with hv
  have hvm : Measurable v :=
    Complex.continuous_re.measurable.comp
      ((continuous_symb ha hs hl 0).measurable.inv.pow_const _)
  set f : ℝ → ENNReal := fun t => ENNReal.ofReal (Q * v t) with hf
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp (measurable_const.mul hvm)
  have hsub : {θ : ℝ | θ ∈ Ioc (-π) π ∧
      ‖1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ ≤ ε} ⊆
      {0} ∪ ({t | 1 ≤ f t} ∩ Icc (-π) π) := by
    rintro θ ⟨hθ, hθε⟩
    by_cases hθ0 : θ = 0
    · exact Or.inl hθ0
    right
    refine ⟨?_, Ioc_subset_Icc_self hθ⟩
    have hsy : symb a lam 0 θ = 1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k :=
      symb_nat a θ
    have hne : symb a lam 0 θ ≠ 0 := by
      rw [hsy]
      have := genFun_ne_one haper (z := circleMap 0 1 θ) (by simp)
        (circleMap_ne_one hθ.1 hθ.2 hθ0)
      rwa [← boundary_eq_genFun] at this
    set w := (symb a lam 0 θ)⁻¹ with hw
    have hw0 : w ≠ 0 := inv_ne_zero hne
    have hwre : 0 ≤ w.re := re_inv_nonneg_of_re_nonneg (re_symb_nonneg ha hs 0 θ)
    have hnorm : 1 / ε ≤ ‖w‖ := by
      rw [hw, norm_inv, ← one_div]
      exact one_div_le_one_div_of_le (norm_pos_iff.mpr hne) (by rw [hsy]; exact hθε)
    have hge := re_cpow_ge hwre hw0 hα0.le hα1.le
    have hpow : (1 / ε) ^ α ≤ ‖w‖ ^ α := Real.rpow_le_rpow (by positivity) hnorm hα0.le
    show 1 ≤ ENNReal.ofReal (Q * v θ)
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hvθ : v θ = (w ^ (α : ℂ)).re := rfl
    rw [hvθ, hQ]
    have hεα : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
    have e1 : (1 / ε) ^ α = (ε ^ α)⁻¹ := by rw [one_div, Real.inv_rpow hε.le]
    rw [e1] at hpow
    have h3 : Real.cos (α * π / 2) * (ε ^ α)⁻¹ ≤ (w ^ (α : ℂ)).re :=
      le_trans (mul_le_mul_of_nonneg_left hpow hcos.le) hge
    rw [div_mul_eq_mul_div, le_div_iff₀ hcos]
    have := mul_le_mul_of_nonneg_left h3 hεα.le
    have e2 : ε ^ α * (Real.cos (α * π / 2) * (ε ^ α)⁻¹) = Real.cos (α * π / 2) := by
      field_simp
    linarith
  have hv0 : ∀ t, 0 ≤ v t := fun t =>
    re_cpow_nonneg (re_inv_nonneg_of_re_nonneg (re_symb_nonneg ha hs 0 t)) hα0 hα1.le
  calc volume {θ : ℝ | θ ∈ Ioc (-π) π ∧
        ‖1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ ≤ ε}
      ≤ volume ({0} ∪ ({t | 1 ≤ f t} ∩ Icc (-π) π)) := measure_mono hsub
    _ ≤ volume ({0} : Set ℝ) + volume ({t | 1 ≤ f t} ∩ Icc (-π) π) := measure_union_le _ _
    _ = (volume.restrict (Icc (-π) π)) {t | 1 ≤ f t} := by
        rw [measure_singleton, zero_add, Measure.restrict_apply' measurableSet_Icc]
    _ ≤ ∫⁻ t in Icc (-π) π, f t := by
        have := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Icc (-π) π))
          hfm.aemeasurable 1
        rwa [one_mul] at this
    _ = ENNReal.ofReal Q * ∫⁻ t in Icc (-π) π, ENNReal.ofReal (v t) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun t => ?_
        simp only [hf]
        rw [ENNReal.ofReal_mul hQ0]
    _ ≤ ENNReal.ofReal Q * ENNReal.ofReal (10 * π ^ 2) := by gcongr
    _ = ENNReal.ofReal (10 * π ^ 2 * ε ^ α / Real.cos (α * π / 2)) := by
        rw [← ENNReal.ofReal_mul hQ0, hQ]; congr 1; ring

/-! ## From weak `L³` to `L^p`, `p < 3`, near the origin -/

/-- A weak-`L³` function on a set of finite measure is in `L^p` for `0 < p < 3`. -/
lemma lintegral_rpow_lt_top_of_weak {S : Set ℝ} (hSm : MeasurableSet S) {A : ℝ} (hA : 0 ≤ A)
    (hS : volume S ≤ ENNReal.ofReal A) {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s : ℝ, 0 < s → volume {t | t ∈ S ∧ s < f t} ≤ ENNReal.ofReal (C / s ^ 3))
    {p : ℝ} (hp0 : 0 < p) (hp3 : p < 3) :
    ∫⁻ t in S, ENNReal.ofReal (f t ^ p) < ⊤ := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul (volume.restrict S) (Eventually.of_forall hf0)
    hf.aemeasurable hp0]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hmeas : ∀ s : ℝ, (volume.restrict S) {a | s < f a} = volume {t | t ∈ S ∧ s < f t} := by
    intro s
    rw [Measure.restrict_apply' hSm]
    congr 1; ext t; simp [and_comm]
  have hcover : Ioi (0 : ℝ) ⊆ Ioc 0 1 ∪ Ioi 1 := by
    intro t ht
    rcases le_or_gt t 1 with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  refine lt_of_le_of_lt ((lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)) ?_
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hint : IntegrableOn (fun t : ℝ => A * t ^ (p - 1)) (Ioc 0 1) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := p - 1) (by linarith))
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp this).const_mul A
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
      hint.lintegral_lt_top
    rw [hmeas]
    rw [ENNReal.ofReal_mul hA]
    gcongr
    exact (measure_mono (fun x (hx : x ∈ {x | x ∈ S ∧ t < f x}) => hx.1)).trans hS
  · have hint : IntegrableOn (fun t : ℝ => C * t ^ (p - 4)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
      hint.lintegral_lt_top
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [hmeas]
    calc volume {x | x ∈ S ∧ t < f x} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal (C / t ^ 3) * ENNReal.ofReal (t ^ (p - 1)) := by gcongr; exact hC t ht0
      _ = ENNReal.ofReal (C / t ^ 3 * t ^ (p - 1)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (C * t ^ (p - 4)) := by
          congr 1
          have e : t ^ (p - 4) = t ^ (p - 1) / t ^ ((3 : ℕ) : ℝ) := by
            rw [← Real.rpow_sub ht0]; norm_num; ring_nf
          rw [e, Real.rpow_natCast]
          ring

/-- **`L^p`, `p < 3`, near the origin for exponential series.** Under the hypotheses of
`exists_volume_lt_le_local`, `∫_{-δ}^{δ} (|t| / ‖Φ(-i t)‖)^p dt < ∞` for `0 < p < 3`,
`δ = π/(4 λ_{k₀})`. -/
theorem lintegral_rpow_div_norm_symb_lt_top (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (hl : ∀ k, 0 ≤ lam k) {k₀ : ℕ} (hak : 0 < a k₀) (hlk : 0 < lam k₀) {d : ℝ} (hd : 0 ≤ d)
    {p : ℝ} (hp0 : 0 < p) (hp3 : p < 3) :
    ∫⁻ t in Icc (-(π / (4 * lam k₀))) (π / (4 * lam k₀)),
      ENNReal.ofReal ((|t| / ‖symb a lam d t‖) ^ p) < ⊤ := by
  obtain ⟨C, hC0, hC⟩ := exists_volume_lt_le_local ha hs hl hak hlk hd
  have hf : Measurable fun t : ℝ => |t| / ‖symb a lam d t‖ :=
    continuous_abs.measurable.div (continuous_symb ha hs hl d).norm.measurable
  refine lintegral_rpow_lt_top_of_weak measurableSet_Icc (A := 2 * (π / (4 * lam k₀)))
    (by have := Real.pi_pos; positivity) (le_of_eq ?_) hf (fun t => by positivity) hC0 hC hp0 hp3
  rw [Real.volume_Icc]; ring_nf

/-- **Sharpness at `p = 3` near the origin.** There is a probability `(aₖ)` on `ℕ` (integer
frequencies `λₖ = k`, no drift) for which `∫_{-δ}^{δ} (|t| / ‖Φ(-i t)‖)³ dt = ∞` for every
`δ > 0`. -/
theorem exists_lintegral_cube_eq_top :
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ HasSum a 1 ∧ ∀ δ : ℝ, 0 < δ →
      ∫⁻ t in Icc (-δ) δ, ENNReal.ofReal ((|t| / ‖symb a (fun k => (k : ℝ)) 0 t‖) ^ (3 : ℝ)) = ⊤ := by
  obtain ⟨a, ha, -, hs, haper, hnot⟩ :=
    OperatorTheoryNotes.RenewalCriticalExponentThree.exists_aperiodic_not_memLp_three
  refine ⟨a, ha, hs, fun δ hδ => ?_⟩
  have hpi := Real.pi_pos
  by_contra hfin
  have hfin' : ∫⁻ t in Icc (-δ) δ,
      ENNReal.ofReal ((|t| / ‖symb a (fun k => (k : ℝ)) 0 t‖) ^ (3 : ℝ)) < ⊤ := lt_top_iff_ne_top.mpr hfin
  apply hnot
  obtain ⟨c, hc, hcb⟩ := exists_re_one_sub_boundary_ge (a := a) ha hs haper
    (k₀ := (exists_pos_coeff ha hs haper).choose) (by have := (exists_pos_coeff ha hs haper).choose_spec.1; omega)
    (exists_pos_coeff ha hs haper).choose_spec.2
  set X : ℝ → ℝ := fun t => |t| / ‖symb a (fun k => (k : ℝ)) 0 t‖ with hX
  set M : ℝ := 1 / (c * δ) with hM
  have hXle : ∀ θ ∈ Ioc (-π) π, δ ≤ |θ| → X θ ≤ M := by
    intro θ hθ hθδ
    have hta : 0 < |θ| := lt_of_lt_of_le hδ hθδ
    have hre := hcb θ (Ioc_subset_Icc_self hθ)
    have hbn : c * θ ^ 2 ≤ ‖symb a (fun k => (k : ℝ)) 0 θ‖ := by
      rw [symb_nat]; exact hre.trans (Complex.re_le_norm _)
    have hbpos : 0 < ‖symb a (fun k => (k : ℝ)) 0 θ‖ :=
      lt_of_lt_of_le (by have : 0 < θ ^ 2 := by rw [← sq_abs]; positivity
                         positivity) hbn
    simp only [hX]
    rw [div_le_iff₀ hbpos, hM]
    have : |θ| ≤ 1 / (c * δ) * (c * θ ^ 2) := by
      rw [← sq_abs θ]; field_simp; nlinarith
    have h2 : 1 / (c * δ) * (c * θ ^ 2) ≤ 1 / (c * δ) * ‖symb a (fun k => (k : ℝ)) 0 θ‖ :=
      mul_le_mul_of_nonneg_left hbn (by positivity)
    linarith
  have hmeasR : AEStronglyMeasurable (fun θ : ℝ => (1 - Complex.exp (θ * Complex.I)) /
      (1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k)) (volume.restrict (Ioc (-π) π)) := by
    have hnum : Continuous fun θ : ℝ => 1 - Complex.exp (θ * Complex.I) := by fun_prop
    have hden : Continuous fun θ : ℝ => 1 - boundary a θ :=
      continuous_const.sub (continuous_boundary ha hs)
    exact (hnum.measurable.div hden.measurable).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by simp) hmeasR]
  have e3 : (3 : ENNReal).toReal = (3 : ℝ) := by simp
  rw [e3]
  have hpt : ∀ θ : ℝ, ‖(1 - Complex.exp (θ * Complex.I)) /
      (1 - ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k)‖ₑ ^ (3 : ℝ) ≤
      ENNReal.ofReal (X θ ^ (3 : ℝ)) := by
    intro θ
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
    simp only [hX]; rw [symb_nat, norm_div]
    exact div_le_div_of_nonneg_right (norm_one_sub_exp_le θ) (norm_nonneg _)
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  have hcover : Ioc (-π) π ⊆ Icc (-δ) δ ∪ ({θ | δ ≤ |θ|} ∩ Ioc (-π) π) := by
    intro θ hθ
    rcases le_or_gt δ |θ| with h | h
    · exact Or.inr ⟨h, hθ⟩
    · exact Or.inl (abs_le.mp h.le)
  refine lt_of_le_of_lt ((lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)) ?_
  refine ENNReal.add_lt_top.mpr ⟨hfin', ?_⟩
  refine lt_of_le_of_lt (setLIntegral_mono' ((measurableSet_le measurable_const
    continuous_abs.measurable).inter measurableSet_Ioc) (g := fun _ => ENNReal.ofReal (M ^ (3 : ℝ)))
    fun θ hθ => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by simp only [hX]; positivity)
      (hXle θ hθ.2 hθ.1) (by norm_num))) ?_
  rw [setLIntegral_const]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_of_le_of_lt (measure_mono inter_subset_right) ?_)
  rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top

/-- **Critical exponent `3` for exponential series near the origin.** For every probability
`(aₖ)`, frequencies `λₖ ≥ 0` with `a_{k₀} λ_{k₀} > 0` and drift `d ≥ 0`, the function
`t ↦ t / Φ(-i t)`, `Φ(z) = d z + 1 - ∑ aₖ e^{-λₖ z}`, is in weak `L³` and in `L^p` (`p < 3`) on
`[-δ, δ]`, `δ = π/(4 λ_{k₀})`; for some `(aₖ)` with `λₖ = k`, `d = 0` it is in no `L³(-δ, δ)`. -/
theorem exponential_series_critical_exponent :
    (∀ (a lam : ℕ → ℝ) (d : ℝ) (k₀ : ℕ), (∀ k, 0 ≤ a k) → HasSum a 1 → (∀ k, 0 ≤ lam k) →
      0 < a k₀ → 0 < lam k₀ → 0 ≤ d →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
        volume {t : ℝ | t ∈ Icc (-(π / (4 * lam k₀))) (π / (4 * lam k₀)) ∧
          s < |t| / ‖symb a lam d t‖} ≤ ENNReal.ofReal (C / s ^ 3)) ∧
      ∀ p : ℝ, 0 < p → p < 3 →
        ∫⁻ t in Icc (-(π / (4 * lam k₀))) (π / (4 * lam k₀)),
          ENNReal.ofReal ((|t| / ‖symb a lam d t‖) ^ p) < ⊤) ∧
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ HasSum a 1 ∧ ∀ δ : ℝ, 0 < δ →
      ∫⁻ t in Icc (-δ) δ, ENNReal.ofReal ((|t| / ‖symb a (fun k => (k : ℝ)) 0 t‖) ^ (3 : ℝ)) = ⊤ :=
  ⟨fun _ _ _ _ ha hs hl hak hlk hd => ⟨exists_volume_lt_le_local ha hs hl hak hlk hd,
    fun _ hp0 hp3 => lintegral_rpow_div_norm_symb_lt_top ha hs hl hak hlk hd hp0 hp3⟩,
    exists_lintegral_cube_eq_top⟩

end

end OperatorTheoryNotes.RenewalWeakLThreeAndContinuousTime
