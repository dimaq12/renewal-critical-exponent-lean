import Mathlib

/-!
# Herglotz positivity, an exact Calderón-type splitting, and a weighted reduction for
# `(1 - z)(1 - F(z))⁻¹`

Let `F(z) = ∑_{k ≥ 1} a_k z^k` with `a_k ≥ 0`, `∑ a_k = 1`, aperiodic, and
`R(θ) = (1 - e^{iθ}) / (1 - F(e^{iθ}))`. Gomilko and Tomilov (Rev. Mat. Iberoam. 37(3) (2021) 1045–1081;
arXiv:1701.04357) proved
`R ∈ L²`, showed that `R ∉ L^p` in general for `p > 3`, and left `p ∈ (2, 3]` open; the
endpoint `p = 3` is answered negatively in `RenewalCriticalExponentThree`.
The range `p ∈ (2, 3)` is settled in `RenewalCriticalWindow` (`memLp_of_lt_three`).

Contents.

* Herglotz positivity: `Re (1/(1 - w)) = (1 - ‖w‖² + ‖1 - w‖²)/(2‖1 - w‖²) ≥ 1/2` for
  `‖w‖ ≤ 1`, `w ≠ 1` (`re_inv_one_sub_eq`, `half_le_re_inv_one_sub`).
* The exact splitting `(1 - b) X = (1 - a) X + (a + b)`, `X = (a + b)/(a - b)`
  (`calderon_split`). The variant with `- (a + b)` holds only when `a + b = 0`
  (`calderon_split_neg_iff`), so it fails for `a = 1`, `b = i` (`calderon_split_neg_false`).
* The pointwise reduction: if `Re (1 - f θ) ≥ c θ²`, then for every `α ≥ 0`,
  `‖R(θ)‖^{2+α} ≤ c^{-(1+α)} |θ|^{-α} Re (1/(1 - f θ))` (`norm_rpow_le_weighted_re_inv`).
  For a renewal function this lower bound holds near `0` (`re_one_sub_boundary_ge`) and, if
  `F` is aperiodic, on all of `[-π, π]` (`exists_re_one_sub_boundary_ge`), giving
  `exists_norm_rpow_le_weighted_re_inv`.
* The reduction does not close `(2, 3)`: for the closed form `1 - f = (1 - e^{iθ})^γ`
  (the boundary value of `F(z) = 1 - (1 - z)^γ`, `γ ∈ (0, 1)`, whose Taylor coefficients are
  nonnegative with sum `1`, a classical fact not formalized here), `R` is bounded
  (`norm_power_quotient_le`) while `θ^{-α} Re ((1 - e^{iθ})^{-γ})` is not integrable near `0`
  as soon as `α + γ ≥ 1` (`not_integrableOn_weighted_power`).
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace OperatorTheoryNotes.HerglotzCalderonRenewal

noncomputable section

/-! ## Herglotz positivity -/

/-- `Re (1/(1 - w)) = (1 - ‖w‖² + ‖1 - w‖²) / (2 ‖1 - w‖²)` for `w ≠ 1`. -/
theorem re_inv_one_sub_eq {w : ℂ} (hw : w ≠ 1) :
    ((1 - w)⁻¹).re = (1 - ‖w‖ ^ 2 + ‖1 - w‖ ^ 2) / (2 * ‖1 - w‖ ^ 2) := by
  have h0 : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  have hn : 0 < ‖1 - w‖ := norm_pos_iff.mpr h0
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  have e1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have e2 : ‖1 - w‖ ^ 2 = (1 - w.re) ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [e1, div_eq_div_iff (by positivity) (by positivity)]
  simp only [Complex.sub_re, Complex.one_re]
  rw [e2]; ring

/-- Herglotz positivity: `Re (1/(1 - w)) ≥ 1/2` for `‖w‖ ≤ 1`, `w ≠ 1`. -/
theorem half_le_re_inv_one_sub {w : ℂ} (hw1 : ‖w‖ ≤ 1) (hw : w ≠ 1) :
    1 / 2 ≤ ((1 - w)⁻¹).re := by
  rw [re_inv_one_sub_eq hw]
  have h0 : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  have hn : 0 < ‖1 - w‖ ^ 2 := by have := norm_pos_iff.mpr h0; positivity
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg w]

/-- `|Re (1/u)| ≤ 1/‖u‖`. -/
theorem abs_re_inv_le (u : ℂ) : |(u⁻¹).re| ≤ ‖u‖⁻¹ := by
  rw [← norm_inv]; exact Complex.abs_re_le_norm _

/-! ## The exact splitting of the Herglotz kernel -/

/-- Exact splitting: writing `1 - b = (1 - a) + (a - b)`,
`(1 - b) (a + b)/(a - b) = (1 - a) (a + b)/(a - b) + (a + b)` for `a ≠ b`.
With `a = e^{iφ}`, `b = e^{iθ}` the Cauchy singularity is moved onto the weight `1 - e^{iφ}`,
which vanishes at `φ = 0`, up to the bounded term `e^{iφ} + e^{iθ}`. -/
theorem calderon_split {a b : ℂ} (hab : a ≠ b) :
    (1 - b) * ((a + b) / (a - b)) = (1 - a) * ((a + b) / (a - b)) + (a + b) := by
  have h : a - b ≠ 0 := sub_ne_zero.mpr hab
  field_simp
  ring

/-- The variant with `- (a + b)` holds exactly when `a + b = 0`. -/
theorem calderon_split_neg_iff {a b : ℂ} (hab : a ≠ b) :
    (1 - b) * ((a + b) / (a - b)) = (1 - a) * ((a + b) / (a - b)) - (a + b) ↔ a + b = 0 := by
  rw [calderon_split hab]
  constructor
  · intro h
    have : (2 : ℂ) * (a + b) = 0 := by linear_combination h
    simpa using this
  · intro h; rw [h]; ring

/-- The variant with `- (a + b)` fails for `a = 1 = e^{i·0}`, `b = i = e^{iπ/2}`. -/
theorem calderon_split_neg_false :
    ¬ ((1 - Complex.I) * ((1 + Complex.I) / (1 - Complex.I))
        = (1 - 1) * ((1 + Complex.I) / (1 - Complex.I)) - (1 + Complex.I)) := by
  have hne : (1 : ℂ) ≠ Complex.I := by
    intro h; have := congrArg Complex.im h; simp at this
  rw [calderon_split_neg_iff hne]
  intro h; have := congrArg Complex.re h; simp at this

/-- The kernel `(e^{iθ} - e^{iφ})(e^{iφ} + e^{iθ})/(e^{iφ} - e^{iθ}) = -(e^{iφ} + e^{iθ})`. -/
theorem kernel_eq {a b : ℂ} (hab : a ≠ b) : (b - a) * ((a + b) / (a - b)) = -(a + b) := by
  have h : a - b ≠ 0 := sub_ne_zero.mpr hab
  field_simp
  ring

/-- `‖e^{iφ} + e^{iθ}‖ ≤ 2`. -/
theorem norm_exp_add_exp_le (φ θ : ℝ) :
    ‖Complex.exp (φ * Complex.I) + Complex.exp (θ * Complex.I)‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num

/-- Splitting on the circle, combined with the bound on the remainder. -/
theorem calderon_split_circle {φ θ : ℝ}
    (h : Complex.exp (φ * Complex.I) ≠ Complex.exp (θ * Complex.I)) :
    (1 - Complex.exp (θ * Complex.I)) *
        ((Complex.exp (φ * Complex.I) + Complex.exp (θ * Complex.I)) /
          (Complex.exp (φ * Complex.I) - Complex.exp (θ * Complex.I)))
      - (1 - Complex.exp (φ * Complex.I)) *
        ((Complex.exp (φ * Complex.I) + Complex.exp (θ * Complex.I)) /
          (Complex.exp (φ * Complex.I) - Complex.exp (θ * Complex.I)))
      = Complex.exp (φ * Complex.I) + Complex.exp (θ * Complex.I) := by
  rw [calderon_split h]; ring

/-! ## The pointwise weighted reduction -/

/-- `‖1 - e^{iθ}‖ ≤ |θ|`. -/
theorem norm_one_sub_exp_le (θ : ℝ) : ‖1 - Complex.exp (θ * Complex.I)‖ ≤ |θ| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  rw [norm_sub_rev, mul_comm, Real.norm_eq_abs] at h
  exact h

/-- Energy bound (`p = 2`): if `Re u ≥ c θ²`, then `‖(1 - e^{iθ})/u‖² ≤ c⁻¹ Re (1/u)`. -/
theorem norm_sq_le_re_inv {θ c : ℝ} {u : ℂ} (hθ : θ ≠ 0) (hc : 0 < c)
    (hu : c * θ ^ 2 ≤ u.re) :
    ‖(1 - Complex.exp (θ * Complex.I)) / u‖ ^ 2 ≤ c⁻¹ * (u⁻¹).re := by
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hre : 0 < u.re := lt_of_lt_of_le (by positivity) hu
  have hu0 : u ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hs := norm_one_sub_exp_le θ
  have hs2 : ‖1 - Complex.exp (θ * Complex.I)‖ ^ 2 ≤ θ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hs 2
    rwa [sq_abs] at this
  rw [norm_div, div_pow, Complex.inv_re, Complex.normSq_eq_norm_sq]
  rw [div_le_iff₀ (by positivity)]
  have : c⁻¹ * (u.re / ‖u‖ ^ 2) * ‖u‖ ^ 2 = c⁻¹ * u.re := by field_simp
  rw [this]
  have : θ ^ 2 ≤ c⁻¹ * u.re := by rw [le_inv_mul_iff₀ hc]; linarith
  linarith

/-- **Weighted Herglotz reduction.** If `Re u ≥ c θ²` with `c > 0`, `θ ≠ 0`, then for every
`α ≥ 0`, `‖(1 - e^{iθ})/u‖^{2+α} ≤ c^{-(1+α)} |θ|^{-α} Re (1/u)`. -/
theorem norm_rpow_le_weighted_re_inv {θ c α : ℝ} {u : ℂ} (hθ : θ ≠ 0) (hc : 0 < c)
    (hα : 0 ≤ α) (hu : c * θ ^ 2 ≤ u.re) :
    ‖(1 - Complex.exp (θ * Complex.I)) / u‖ ^ (2 + α)
      ≤ c ^ (-(1 + α)) * |θ| ^ (-α) * (u⁻¹).re := by
  set x := ‖(1 - Complex.exp (θ * Complex.I)) / u‖ with hx
  have hθa : 0 < |θ| := abs_pos.mpr hθ
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hre : 0 < u.re := lt_of_lt_of_le (by positivity) hu
  have hu0 : u ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hx0 : 0 ≤ x := norm_nonneg _
  -- `x ≤ 1/(c|θ|)`
  have hxle : x ≤ (c * |θ|)⁻¹ := by
    rw [hx, norm_div, div_le_iff₀ hn]
    have h1 : c * |θ| ^ 2 ≤ ‖u‖ := by
      rw [sq_abs]; exact hu.trans (Complex.re_le_norm u)
    have h2 := norm_one_sub_exp_le θ
    have : |θ| = (c * |θ|)⁻¹ * (c * |θ| ^ 2) := by field_simp
    calc ‖1 - Complex.exp (θ * Complex.I)‖ ≤ |θ| := h2
      _ = (c * |θ|)⁻¹ * (c * |θ| ^ 2) := this
      _ ≤ (c * |θ|)⁻¹ * ‖u‖ := by gcongr
  have hsq : x ^ 2 ≤ c⁻¹ * (u⁻¹).re := norm_sq_le_re_inv hθ hc hu
  have hpow : x ^ α ≤ c ^ (-α) * |θ| ^ (-α) := by
    calc x ^ α ≤ ((c * |θ|)⁻¹) ^ α := Real.rpow_le_rpow hx0 hxle hα
      _ = c ^ (-α) * |θ| ^ (-α) := by
        rw [Real.inv_rpow (by positivity), Real.mul_rpow hc.le hθa.le,
          Real.rpow_neg hc.le, Real.rpow_neg hθa.le, mul_inv]
  have hsplit : x ^ (2 + α) = x ^ 2 * x ^ α := by
    rw [Real.rpow_add' hx0 (by linarith), Real.rpow_two]
  have hcsplit : c ^ (-(1 + α)) = c⁻¹ * c ^ (-α) := by
    rw [neg_add, Real.rpow_add hc, Real.rpow_neg_one]
  have hinv0 : 0 ≤ (u⁻¹).re := by
    rw [Complex.inv_re]; exact div_nonneg hre.le (Complex.normSq_nonneg _)
  rw [hsplit, hcsplit]
  calc x ^ 2 * x ^ α ≤ (c⁻¹ * (u⁻¹).re) * (c ^ (-α) * |θ| ^ (-α)) :=
        mul_le_mul hsq hpow (Real.rpow_nonneg hx0 _) (by positivity)
    _ = c⁻¹ * c ^ (-α) * |θ| ^ (-α) * (u⁻¹).re := by ring

/-- The Herglotz density `|1 - e^{iθ}| Re (1/u)` is dominated by `|(1 - e^{iθ})/u|`. -/
theorem herglotz_density_le (θ : ℝ) (u : ℂ) :
    ‖1 - Complex.exp (θ * Complex.I)‖ * |(u⁻¹).re|
      ≤ ‖(1 - Complex.exp (θ * Complex.I)) / u‖ := by
  rw [div_eq_mul_inv, norm_mul]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)

/-! ## Renewal functions -/

/-- Boundary values `f(θ) = ∑ aₖ e^{ikθ}` of `F(z) = ∑ aₖ zᵏ`. -/
def boundary (a : ℕ → ℝ) (θ : ℝ) : ℂ := ∑' k, (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k

lemma norm_term (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (θ : ℝ) (k : ℕ) :
    ‖(a k : ℂ) * Complex.exp (θ * Complex.I) ^ k‖ = a k := by
  rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (ha k)]

lemma hasSum_boundary {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (θ : ℝ) :
    HasSum (fun k => (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k) (boundary a θ) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simp_rw [norm_term a ha θ]
  exact hs.summable

lemma re_term (a : ℕ → ℝ) (θ : ℝ) (k : ℕ) :
    ((a k : ℂ) * Complex.exp (θ * Complex.I) ^ k).re = a k * Real.cos (k * θ) := by
  rw [← Complex.exp_nat_mul]
  have : (k : ℂ) * (θ * Complex.I) = ((k * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- `Re (1 - f(θ)) = ∑ aₖ (1 - cos kθ)`. -/
theorem hasSum_re_one_sub_boundary {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (θ : ℝ) :
    HasSum (fun k => a k * (1 - Real.cos (k * θ))) (1 - boundary a θ).re := by
  have h1 := Complex.hasSum_re (hasSum_boundary ha hs θ)
  simp_rw [re_term] at h1
  have h2 := hs.sub h1
  rw [Complex.sub_re, Complex.one_re]
  convert h2 using 1
  funext k; ring

/-- Near `0`: if `|k₀ θ| ≤ π`, then `Re (1 - f(θ)) ≥ (2/π²) k₀² a_{k₀} θ²`. -/
theorem re_one_sub_boundary_ge {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (k₀ : ℕ)
    {θ : ℝ} (hθ : |k₀ * θ| ≤ π) :
    2 / π ^ 2 * (k₀ : ℝ) ^ 2 * a k₀ * θ ^ 2 ≤ (1 - boundary a θ).re := by
  have hterm : ∀ k, 0 ≤ a k * (1 - Real.cos (k * θ)) := fun k =>
    mul_nonneg (ha k) (by linarith [Real.cos_le_one (k * θ)])
  refine le_trans ?_ (le_hasSum (hasSum_re_one_sub_boundary ha hs θ) k₀ fun j _ => hterm j)
  have hc := Real.cos_le_one_sub_mul_cos_sq hθ
  have := mul_le_mul_of_nonneg_left (by linarith : 2 / π ^ 2 * (k₀ * θ) ^ 2
    ≤ 1 - Real.cos (k₀ * θ)) (ha k₀)
  nlinarith [this]

lemma norm_boundary_le {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (θ : ℝ) :
    ‖boundary a θ‖ ≤ 1 := by
  have := norm_tsum_le_tsum_norm (f := fun k => (a k : ℂ) * Complex.exp (θ * Complex.I) ^ k)
    (by simp_rw [norm_term a ha θ]; exact hs.summable)
  simp_rw [norm_term a ha θ] at this
  rw [hs.tsum_eq] at this
  exact this

lemma continuous_boundary {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) :
    Continuous (boundary a) := by
  apply continuous_tsum (u := a)
  · intro k; fun_prop
  · exact hs.summable
  · intro k θ; rw [norm_term a ha θ]

/-- **Global quadratic lower bound.** If `F` is aperiodic (`F(z) = 1`, `‖z‖ ≤ 1` forces `z = 1`)
and `a_{k₀} > 0` for some `k₀ ≥ 1`, then `Re (1 - f(θ)) ≥ c θ²` on `[-π, π]` for some `c > 0`. -/
theorem exists_re_one_sub_boundary_ge {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    (haper : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1)
    {k₀ : ℕ} (hk₀ : k₀ ≠ 0) (hak₀ : 0 < a k₀) :
    ∃ c > 0, ∀ θ ∈ Icc (-π) π, c * θ ^ 2 ≤ (1 - boundary a θ).re := by
  have hk : (1 : ℝ) ≤ k₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk₀
  have hk0 : (0 : ℝ) < k₀ := by linarith
  set δ := π / k₀ with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ π := by rw [hδ, div_le_iff₀ hk0]; nlinarith [Real.pi_pos]
  set K := Icc (-π) π ∩ {θ : ℝ | δ ≤ |θ|} with hK
  have hKc : IsCompact K := by
    apply isCompact_Icc.inter_right
    exact isClosed_le continuous_const continuous_abs
  have hKne : K.Nonempty := ⟨π, ⟨⟨by linarith [Real.pi_pos], le_rfl⟩,
    by simp [abs_of_pos Real.pi_pos, hδle]⟩⟩
  set g : ℝ → ℝ := fun θ => (1 - boundary a θ).re
  have hg : Continuous g := by
    have := continuous_boundary ha hs; fun_prop
  obtain ⟨θ₁, hθ₁K, hmin⟩ := hKc.exists_isMinOn hKne hg.continuousOn
  -- `g θ₁ > 0`
  have hgpos : 0 < g θ₁ := by
    have hnn : 0 ≤ g θ₁ := hasSum_le (fun k => mul_nonneg (ha k)
      (by linarith [Real.cos_le_one (k * θ₁)])) hasSum_zero (hasSum_re_one_sub_boundary ha hs θ₁)
    rcases hnn.lt_or_eq with h | h
    · exact h
    exfalso
    have hre : (boundary a θ₁).re = 1 := by
      have : g θ₁ = 1 - (boundary a θ₁).re := by simp [g]
      linarith
    have hnorm := norm_boundary_le ha hs θ₁
    have him : (boundary a θ₁).im = 0 := by
      have h1 : (boundary a θ₁).re ^ 2 + (boundary a θ₁).im ^ 2 ≤ 1 := by
        have e : (boundary a θ₁).re ^ 2 + (boundary a θ₁).im ^ 2 = ‖boundary a θ₁‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [e]; nlinarith [norm_nonneg (boundary a θ₁)]
      rw [hre] at h1; nlinarith [sq_nonneg (boundary a θ₁).im]
    have hf1 : boundary a θ₁ = 1 := Complex.ext (by simp [hre]) (by simp [him])
    have hz := haper (Complex.exp (θ₁ * Complex.I))
      (by rw [Complex.norm_exp_ofReal_mul_I]) hf1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz
    have hθn : θ₁ = n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    obtain ⟨⟨h1, h2⟩, h3⟩ := hθ₁K
    simp only [mem_ofPred_eq] at h3
    rcases lt_trichotomy n 0 with hn' | hn' | hn'
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hn'
      nlinarith [Real.pi_pos]
    · rw [hn'] at hθn; simp at hθn; rw [hθn, abs_zero] at h3; linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
      nlinarith [Real.pi_pos]
  set c₁ := 2 / π ^ 2 * (k₀ : ℝ) ^ 2 * a k₀
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨min c₁ (g θ₁ / π ^ 2), lt_min hc₁ (by positivity), fun θ hθ => ?_⟩
  by_cases hθδ : |θ| ≤ δ
  · have hkθ : |k₀ * θ| ≤ π := by
      rw [abs_mul, abs_of_pos hk0]
      calc (k₀ : ℝ) * |θ| ≤ k₀ * δ := by gcongr
        _ = π := by rw [hδ]; field_simp
    have := re_one_sub_boundary_ge ha hs k₀ hkθ
    calc min c₁ (g θ₁ / π ^ 2) * θ ^ 2 ≤ c₁ * θ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg θ)
      _ ≤ _ := this
  · push Not at hθδ
    have hθK : θ ∈ K := ⟨hθ, le_of_lt hθδ⟩
    have hgθ : g θ₁ ≤ g θ := hmin hθK
    have hθ2 : θ ^ 2 ≤ π ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg θ) (abs_le.mpr hθ) 2
    calc min c₁ (g θ₁ / π ^ 2) * θ ^ 2 ≤ g θ₁ / π ^ 2 * θ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg θ)
      _ ≤ g θ₁ / π ^ 2 * π ^ 2 := by gcongr
      _ = g θ₁ := by field_simp
      _ ≤ g θ := hgθ

/-- **Pointwise weighted reduction for aperiodic renewal functions.** There is `c > 0` such
that for all `α ≥ 0` and `θ ∈ [-π, π] \ {0}`,
`‖(1 - e^{iθ})/(1 - f(θ))‖^{2+α} ≤ c^{-(1+α)} |θ|^{-α} Re (1/(1 - f(θ)))`.
Integrating, `∫ |θ|^{-α} Re (1/(1 - f)) < ∞` is *sufficient* for `R ∈ L^{2+α}`; it is not
necessary (see `not_integrableOn_weighted_power`). -/
theorem exists_norm_rpow_le_weighted_re_inv {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hs : HasSum a 1) (haper : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a k : ℂ) * z ^ k = 1 → z = 1)
    {k₀ : ℕ} (hk₀ : k₀ ≠ 0) (hak₀ : 0 < a k₀) :
    ∃ c > 0, ∀ α : ℝ, 0 ≤ α → ∀ θ ∈ Icc (-π) π, θ ≠ 0 →
      ‖(1 - Complex.exp (θ * Complex.I)) / (1 - boundary a θ)‖ ^ (2 + α)
        ≤ c ^ (-(1 + α)) * |θ| ^ (-α) * ((1 - boundary a θ)⁻¹).re := by
  obtain ⟨c, hc, h⟩ := exists_re_one_sub_boundary_ge ha hs haper hk₀ hak₀
  exact ⟨c, hc, fun α hα θ hθ hθ0 => norm_rpow_le_weighted_re_inv hθ0 hc hα (h θ hθ)⟩

/-! ## The weighted condition is not necessary

For `γ ∈ (0, 1)`, `F(z) = 1 - (1 - z)^γ` has boundary values with `1 - f(θ) = w^γ`,
`w = 1 - e^{iθ}`. Then `R = w^{1-γ}` is bounded, while `Re (1/(1 - f)) ≥ cos(γπ/2) θ^{-γ}`
makes `θ^{-α} Re (1/(1 - f))` non-integrable at `0` once `α + γ ≥ 1`. -/

/-- For `Re w > 0` and `0 ≤ γ ≤ 1`: `Re (w^{-γ}) ≥ cos(γπ/2) ‖w‖^{-γ}`. -/
theorem re_inv_cpow_ge {w : ℂ} (hw : 0 < w.re) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Real.cos (γ * (π / 2)) * ‖w‖ ^ (-γ) ≤ ((w ^ (γ : ℂ))⁻¹).re := by
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [Complex.cpow_def_of_ne_zero hw0, ← Complex.exp_neg, Complex.exp_re]
  have hre : (-(Complex.log w * γ)).re = -(Real.log ‖w‖ * γ) := by
    simp [Complex.log_re]
  have him : (-(Complex.log w * γ)).im = -(w.arg * γ) := by
    simp [Complex.log_im]
  rw [hre, him, Real.cos_neg, mul_comm (Real.exp _)]
  have hexp : Real.exp (-(Real.log ‖w‖ * γ)) = ‖w‖ ^ (-γ) := by
    rw [Real.rpow_def_of_pos hn]; ring_nf
  rw [hexp]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn.le _)
  have harg : |w.arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hw.le
  rw [← Real.cos_abs (w.arg * γ), abs_mul, abs_of_nonneg hγ0]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · nlinarith [Real.pi_pos]
  · rw [mul_comm γ]; exact mul_le_mul_of_nonneg_right harg hγ0

lemma re_one_sub_exp_pos {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ π) :
    0 < (1 - Complex.exp (θ * Complex.I)).re := by
  rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ h0
  rw [Real.cos_zero] at this; linarith

/-- Lower bound `Re ((1 - e^{iθ})^{-γ}) ≥ cos(γπ/2) θ^{-γ}` on `(0, π]`. -/
theorem re_inv_power_ge {θ γ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ π) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Real.cos (γ * (π / 2)) * θ ^ (-γ)
      ≤ (((1 - Complex.exp (θ * Complex.I)) ^ (γ : ℂ))⁻¹).re := by
  have hre := re_one_sub_exp_pos h0 hπ
  refine le_trans ?_ (re_inv_cpow_ge hre hγ0 hγ1)
  have hw0 : (1 - Complex.exp (θ * Complex.I)) ≠ 0 := by
    intro h; rw [h] at hre; simp at hre
  have hn : 0 < ‖1 - Complex.exp (θ * Complex.I)‖ := norm_pos_iff.mpr hw0
  have hle : ‖1 - Complex.exp (θ * Complex.I)‖ ≤ θ := by
    have := norm_one_sub_exp_le θ; rwa [abs_of_pos h0] at this
  have hcos : 0 ≤ Real.cos (γ * (π / 2)) := by
    apply Real.cos_nonneg_of_mem_Icc; constructor <;> nlinarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn hle (by linarith)) hcos

/-- `R = (1 - e^{iθ}) / (1 - e^{iθ})^γ` is bounded by `2^{1-γ}` on `(0, π]`. -/
theorem norm_power_quotient_le {θ γ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ π) (hγ1 : γ ≤ 1) :
    ‖(1 - Complex.exp (θ * Complex.I)) / (1 - Complex.exp (θ * Complex.I)) ^ (γ : ℂ)‖
      ≤ 2 ^ (1 - γ) := by
  have hre := re_one_sub_exp_pos h0 hπ
  set w := 1 - Complex.exp (θ * Complex.I)
  have hw0 : w ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have e : w / w ^ (γ : ℂ) = w ^ (((1 - γ : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.cpow_sub _ _ hw0, Complex.cpow_one]
  rw [e, Complex.norm_cpow_real]
  have hw2 : ‖w‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I]; norm_num
  exact Real.rpow_le_rpow (norm_nonneg _) hw2 (by linarith)

/-- **The weighted condition fails although `R` is bounded.** For `γ ∈ (0, 1)` and
`α + γ ≥ 1`, `θ ↦ θ^{-α} Re ((1 - e^{iθ})^{-γ})` is not integrable on `(0, π)`. -/
theorem not_integrableOn_weighted_power {α γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hαγ : 1 ≤ α + γ) :
    ¬ IntegrableOn (fun θ : ℝ => θ ^ (-α) *
        (((1 - Complex.exp (θ * Complex.I)) ^ (γ : ℂ))⁻¹).re) (Ioo 0 π) := by
  intro hint
  set κ := Real.cos (γ * (π / 2))
  have hκ : 0 < κ := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> nlinarith [Real.pi_pos]
  have hpow : IntegrableOn (fun θ : ℝ => θ ^ (-(α + γ))) (Ioo 0 π) := by
    refine Integrable.mono' (hint.const_mul κ⁻¹)
      ((measurable_id.pow_const _).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ => ?_)
    obtain ⟨h0, hπ⟩ := hθ
    have hlow := re_inv_power_ge h0 hπ.le hγ0.le hγ1.le
    have hθα : 0 < θ ^ (-α) := Real.rpow_pos_of_pos h0 _
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h0 _)]
    have e : θ ^ (-(α + γ)) = κ⁻¹ * (θ ^ (-α) * (κ * θ ^ (-γ))) := by
      rw [neg_add, Real.rpow_add h0]; field_simp
    rw [e]
    gcongr
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff Real.pi_pos).mp hpow
  linarith

end

end OperatorTheoryNotes.HerglotzCalderonRenewal
