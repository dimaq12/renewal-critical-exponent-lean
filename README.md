# Renewal reciprocals and the critical exponent three

Author: Dmitry Serikov (dmitry.serikoff@gmail.com) · Repository: https://github.com/dimaq12/renewal-critical-exponent-lean

Lean 4 formalisation accompanying the paper
[*Renewal reciprocals, the critical exponent three, and sublevel sets for the Erdős–de Bruijn–Kingman problem*](paper/renewal_critical_exponent_three.pdf).

Let $F(z) = \sum_{k \ge 1} a_k z^k$ with $a_k \ge 0$ and $\sum_k a_k = 1$, and call $F$ aperiodic if
$F(z) = 1$, $|z| \le 1$, implies $z = 1$. Gomilko and Tomilov proved that $(1-z)(1-F(z))^{-1}$
belongs to $L^2(\mathbb T)$ for every aperiodic $F$, showed that it need not belong to $L^p(\mathbb T)$
for $p > 3$, and left the range $p \in (2,3]$ open. With
$\widetilde R(\theta) = (1-e^{i\theta})/(1-F(e^{i\theta}))$ on $(-\pi,\pi]$ we show that
$\widetilde R \in L^p$ for every $p < 3$ and $\widetilde R$ is in weak $L^3$, and we construct an
aperiodic $F$ with $\widetilde R \notin L^3$. For the near-resonance sets
$E_\varepsilon = \{\theta : |1 - F(e^{i\theta})| \le \varepsilon\}$ we prove
$|E_\varepsilon| \le 8\arctan(\varepsilon/(2-\varepsilon)) \le 8\varepsilon$ for every $F$ of the above
form, aperiodic or not (for $0<\varepsilon<2$); a uniform linear bound also follows from Kolmogorov's weak type $(1,1)$
inequality, and the point here is the explicit constant. Analogous local statements hold for
exponential series $dz + 1 - \sum_k a_k e^{-\lambda_k z}$ with real frequencies and a drift $d \ge 0$.
For fixed $F$, $\varepsilon^{-1}|E_\varepsilon|\to2\ell/\mu$ ($\ell$ the period, $\mu$ the mean);
the uniform constant $\limsup_{\varepsilon\downarrow0}\sup_F\varepsilon^{-1}|E_\varepsilon|$
exceeds $2.52$. The local weak $L^3$ bound holds for $dz+\int(1-e^{-zu})\,\nu(du)$ with arbitrary
$d\ge0$, $\nu\ne0$.

## Main results

| Result | Lean declaration |
|---|---|
| $\widetilde R \in L^p$ for $0 < p < 3$ | `RenewalCriticalWindow.memLp_of_lt_three` |
| weak $L^3$ bound | `RenewalWeakLThreeAndContinuousTime.exists_volume_lt_norm_le` |
| an aperiodic $F$ with $\widetilde R \notin L^3$ | `RenewalCriticalExponentThree.exists_aperiodic_not_memLp_three` |
| weak $L^3$ and not $L^3$ (combined statement) | `RenewalWeakLThreeAndContinuousTime.weakLThree_and_not_memLp_three` |
| $\lvert E_\varepsilon\rvert \le 8\arctan(\varepsilon/(2-\varepsilon))$, $0 < \varepsilon < 2$ | `RenewalSublevelEndpointAndAperiodicity.volume_norm_one_sub_le_eight_arctan` |
| $\lvert E_\varepsilon\rvert \le 8\varepsilon^\alpha$, $\alpha \in [0,1]$ | `RenewalSublevelEndpointAndAperiodicity.volume_norm_one_sub_le_eight_rpow` |
| $F(z) = z$: $\lvert E_\varepsilon\rvert \ge 2\varepsilon$ | `RenewalSublevelEndpointAndAperiodicity.volume_norm_one_sub_exp_ge_two_eps` |
| no uniform bound $C\varepsilon^\alpha$ with $\alpha > 1$ | `RenewalSublevelEndpointAndAperiodicity.not_forall_volume_le_rpow_of_one_lt` |
| aperiodicity and common periods | `RenewalSublevelEndpointAndAperiodicity.aperiodic_iff_no_common_period` |
| $\operatorname{Re}(1-F)^{-1} \ge 1/2$ | `HerglotzCalderonRenewal.half_le_re_inv_one_sub` |
| exponential series with a drift: weak $L^3$ and $L^p$, $p < 3$, near $0$ | `RenewalWeakLThreeAndContinuousTime.exponential_series_critical_exponent` |

All names are in the namespace `OperatorTheoryNotes`; the first component is the module. The
appendix of the paper maps every formalised statement to its declaration. The positive results are
formalised for $a_0 \in [0,1)$. Proved in the paper only: the small-$\varepsilon$ limit $2\ell/\mu$ and the lower bound for the
uniform constant, the weak $L^3$ bound for general Lévy measures (Lean: finite atomic case), the
consequence for the renewal sequence
($\sum_k |b_{k+1} - b_k|^q = \infty$ for $q \le 3/2$ for the counterexample, via the Hausdorff–Young
inequality), the harmonic-majorant lemma for general Herglotz functions (the Lean proof treats
$(1+F)/(1-F)$ directly), the rescaling for $a_0 > 0$ in the sublevel bound, the counterexample with a
positive drift $d > 0$ (the formal counterexample covers $d = 0$), the lacunarity of the
counterexample (the formal statement asserts aperiodicity, $a_0 = 0$ and $\widetilde R \notin L^3$),
and the elementary comparison of $\widetilde R$ with the classical formulation in terms of
$\theta/(1-F(e^{i\theta}))$ and $L^p(\mathbb T)$.

## Building

The library uses Lean `leanprover/lean4:v4.36.0` and Mathlib (`v4.36.0`, pinned in `lake-manifest.json`).

```
lake exe cache get && lake build
```

The axiom audit prints the axioms of every public theorem and definition of the library:

```
lake env lean AxiomAudit.lean
```

All 246 entries depend at most on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry` and no use of `native_decide` (`Lean.ofReduceBool`).

## Contents

| Path | Description |
|---|---|
| `OperatorTheoryNotes/` | Lean 4 library, 5 modules (namespace `OperatorTheoryNotes`) |
| `OperatorTheoryNotes.lean` | root file importing all modules |
| `AxiomAudit.lean` | `#print axioms` for every public declaration |
| `paper/renewal_critical_exponent_three.tex`, `.pdf` | the paper (with `renewal_refs.bib`) |

The modules are the minimal set closed under `import` containing the modules cited in the
paper.

## License

Apache License 2.0, see `LICENSE`.
