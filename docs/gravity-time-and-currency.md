# Gravity, Time, Resolution Towers, and the Cumulant Currency

This guide covers the cumulant generating functional `cgf φ = log ⟨e^φ⟩`, its exact relative-entropy identity `cgf φ − ⟨φ⟩ = D_KL(μ ‖ μ_φ)`, shared-base coupling defects and covariance gravity, reverse-description section costs, resolution counting on `H¹(G; ZMod q)`, and the CRT four-resolution cross-ratio on the arithmetic tower.

## The Cumulant Currency

<!-- finding:gravity_time_and_currency -->

The cumulant functional `cgf φ = log ⟨e^φ⟩` satisfies the exact KL identity
`cgf φ − ⟨φ⟩ = D_KL(μ ‖ μ_φ)` and unifies coupling, compression, temperature,
and resolution-tower defects: shared-base coupling has defect equal to the
log-correlation of redundancy profiles (vanishing iff zero Gibbs covariance,
nonnegative for comonotone profiles, and strictly negative under anti-aligned
profiles); reverse-description cost equals fiber information and sits below the
priced lift increment by a Jensen gap; and on the resolution tower, CRT reduces
four-resolution gravity to a scaled partition-function cross-ratio that is
strictly negative on `C₃` at `(2, 3)`.

<!-- /finding -->

In [`Meno/SectorAction.lean`](../Meno/SectorAction.lean) and [`Meno/InfoRatchet.lean`](../Meno/InfoRatchet.lean), the cumulant generating functional `cgf φ = log ⟨e^φ⟩` under the Gibbs law `μ` unifies the correction terms across coupling, reverse-description coding, resolution towers, and temperature scaling:

- **KL identity and Gibbs–Jensen.** [`SectorAction.cgf_sub_gibbsExpect_eq_relativeEntropy`](../Meno/InfoRatchet.lean#L1786-L1789 "lean:Meno.SectorAction.cgf_sub_gibbsExpect_eq_relativeEntropy") proves `cgf φ − ⟨φ⟩ = D_KL(μ ‖ tilt φ μ)`, yielding [`SectorAction.gibbsExpect_le_cgf`](../Meno/InfoRatchet.lean#L1824-L1825 "lean:Meno.SectorAction.gibbsExpect_le_cgf") and the constancy boundary (`cgf_sub_gibbsExpect_eq_zero_iff`), while `cgf_bilinear_eq_zero_iff` characterizes additivity by zero Gibbs covariance of `e^φ` and `e^ψ`.
- **Recognitions.** Lift increments (`lift_complexity_eq_cgf`), coupling defects (`gravityDefect_eq_cgf`), temperature scaling (`log_classScaledPartFn_eq_cgf`), and four-resolution tower defects (`residue_gravity_crossRatio_cgf`) are all exact linear combinations of `cgf` evaluations.

## Covariance Gravity

Pulling back an energy along surjections `f : X → Λ`, `g : Y → Λ` onto their fiber product `X ×_Λ Y` gives a single coupling law in [`Meno/InfoRatchet.lean`](../Meno/InfoRatchet.lean):

- **Log-correlation law and sign trichotomy.** [`SectorAction.gravity_defect`](../Meno/InfoRatchet.lean#L1984-L1989 "lean:Meno.SectorAction.gravity_defect") proves `K(couple) + K(base) − K(lift f) − K(lift g) = log ⟨m · m′⟩ − log ⟨m⟩ − log ⟨m′⟩`, vanishing iff `gibbsCov m m′ = 0` ([`SectorAction.gravity_defect_eq_zero_iff`](../Meno/InfoRatchet.lean#L2039-L2042 "lean:Meno.SectorAction.gravity_defect_eq_zero_iff")). Comonotone redundancy profiles yield nonnegative defects ([`SectorAction.gravityDefect_nonneg_of_comonotone`](../Meno/InfoRatchet.lean#L2107-L2111 "lean:Meno.SectorAction.gravityDefect_nonneg_of_comonotone")), whereas anti-aligned profiles repel strictly ([`exists_gravity_defect_neg`](../Meno/InfoRatchet.lean#L2841-L2846 "lean:Meno.exists_gravity_defect_neg")).
- **Constant-fiber chart and counting corollary.** For constant fibers (zero covariance), coupling is exact ([`SectorAction.complexity_gravity`](../Meno/InfoRatchet.lean#L2541-L2544 "lean:Meno.SectorAction.complexity_gravity")), with counting as the zero-energy `uniformAction` instance ([`counting_gravity`](../Meno/InfoRatchet.lean#L2635-L2641 "lean:Meno.counting_gravity")). The cumulant KL identity and covariance gravity law are independently verified via [`Headline.covariance_gravity_and_cumulant_kl`](../comparator/Solution.lean#L116-L142 "lean:Headline.covariance_gravity_and_cumulant_kl").

## Compression, Time's Arrow, and the Resolution Tower

- **Reverse-description coding and Jensen ratchet.** For any surjection `f` between finite types, reverse descriptions are sections whose total log-count equals fiber information ([`sectionCost_eq_sum_log_fiberCount`](../Meno/InfoRatchet.lean#L454-L457 "lean:Meno.sectionCost_eq_sum_log_fiberCount")). Under a Gibbs law, the priced lift increment dominates the mean log-redundancy ([`lift_complexity_ge_gibbs_log_rate`](../Meno/InfoRatchet.lean#L2174-L2176 "lean:Meno.SectorAction.lift_complexity_ge_gibbs_log_rate")), with equality iff fibers are constant (`lift_complexity_sub_eq_iff_fiberCount_const`).
- **Resolution counting and carrier bridge ([`Meno/ResolutionCount.lean`](../Meno/ResolutionCount.lean)).** At resolution `q`, `H¹(G; ℤ) ⧸ q H¹(G; ℤ) ≃ H¹(G; ZMod q)` has `q^{b₁}` classes (`card_quotient`) and uniform gauge fibers of size `q^{|E| − b₁}` (`card_gauge`). The coarse-grained `residueAction`, `descriptionAction`, and `pairAction` share the same positive uniform-entropy deficit `Δ` (`carrier_gravity_deficits_cancel`, `uniformComplexity_residue_bridge_pos`).
- **Arithmetic tower gravity ([`Meno/TowerGravity.lean`](../Meno/TowerGravity.lean)).** Chinese remainder identifies the `lcm`-reduction with the fiber product over the `gcd` ([`IncidenceGraph.h1ReductionCRT`](../Meno/TowerGravity.lean#L231-L235 "lean:Meno.IncidenceGraph.h1ReductionCRT")), reducing the four-resolution tower defect to the cross-ratio of scaled partition functions ([`IncidenceGraph.residue_gravity_crossRatio`](../Meno/TowerGravity.lean#L163-L170 "lean:Meno.IncidenceGraph.residue_gravity_crossRatio")). The defect vanishes along divisibility chains (`residue_gravity_dvd`), while on `C₃` at `(2, 3)` it is strictly negative ([`cycle3_crossRatio_neg`](../Meno/TowerGravity.lean#L517-L523 "lean:Meno.cycle3_crossRatio_neg")).
