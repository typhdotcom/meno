import Meno
import comparator.Solution
import VersoBlueprint.Informal.Block
import VersoBlueprint.Realizations.Authoring
import VersoBlueprint.Realizations.Capture

open Lean Elab Command Informal
open Verso.Genre Verso.Genre.Manual

set_option verso.blueprint.project "meno"
set_option verso.blueprint.policies "[{\"kind\":\"formalization\",\"sourceOrigin\":\"meno\",\"targetOrigin\":\"meno\",\"sourceFormat\":\"verso\",\"targetFormat\":\"lean\"}]"
set_option maxHeartbeats 8000000

run_cmd liftCoreM do
  Realizations.Authoring.configureProject `meno

#docs (Manual) menoDoc "Sector lattices, Siegel–Poisson duality, and graph cohomology" :=
:::::::
:::theorem "duality_and_zeta" (lean := "Meno.QuadraticAction.duality_real, Meno.QuadLatticeAction.duality, Meno.IncidenceGraph.cycle_harmonic_duality, Meno.QuadLatticeAction.meanEnergy_T_dual, Meno.meno_mellin, Meno.meno_zeta_functional_equation_real, Meno.riemannZeta_three_eq_meno_spectral_integral, Meno.QuadLatticeAction.completedZeta_functional_equation, Meno.IncidenceGraph.completedZeta_functional_equation, Headline.siegel_poisson_and_riemann_mellin")
Full-generality non-diagonal Siegel–Poisson duality `Z(π² Q⁻¹) = √(det Q / πʳ) Z(Q)`
lifts intrinsically to `QuadLatticeAction` and identifies harmonic cohomology
`H¹(G; ℤ)` with dual priced cycles `H₁(G; ℤ)`. Differentiating the scaled
duality yields mean-energy and variance T-duality; Mellin-transforming the
rank-one excess gives Riemann's functional equation and Apéry's spectral
integral, while the general scaled duality yields completed lattice and graph
zeta functional equations.
:::

:::theorem "davenport_heilbronn_zero" (lean := "Meno.exists_zero_of_newton, Meno.Epstein.Coercive.exists_zero, Meno.Engine.boxAcc_holds, Meno.Engine.exists_zero_of_acc, Meno.DH.exists_zero, Meno.theta112_completedZeta_eq, Meno.theta112_completedZeta_zero, Headline.davenport_heilbronn_zero") (uses := "duality_and_zeta")
On the theta graph `θ(1, 1, 2)`, the harmonic carrier is the scaled
discriminant-`−20` form `F(x, y) = 3x² − 2xy + 2y²` and its completed graph
zeta equals `Γ(s) 5ˢ Z_F(s)` for `Re s > 1`. A kernel-checked fixed-point
interval sweep (`decide +kernel` at `U = 2⁶⁴`) fed into the complex Newton
contraction certificate locates a Davenport–Heilbronn zero with `Re s > 1.96`
and `|Im s − 23.0196| < 0.031`, inside the half-plane of absolute convergence
where no Euler product can vanish.
:::

:::theorem "topology_matter_and_geometry" (lean := "Meno.IncidenceGraph.cycleBasis, Meno.IncidenceGraph.b1_eq, Meno.IncidenceGraph.exists_unimodular_relating, Meno.MatterSector.mass_pos, Meno.MatterSector.not_gradient, Meno.IncidenceGraph.pairing_sq_le_energy_mul_normSq, Meno.MatterSector.mass_systole, Meno.IncidenceGraph.dualNorm_combination_eq_iff, Meno.cycle_systole_equality, Meno.theta_mass_gt_systole, Headline.graph_harmonic_energy_and_systole")
Every finite multigraph carries an intrinsic cycle lattice `H₁(G; ℤ)` of rank
`b₁ = |E| − |V| + c` whose bases are unimodularly related, making harmonic
energies, masses, and partition functions chart-invariant. Nonzero classes of
`H¹(G; ℤ)` are locally consistent, globally unsatisfiable matter sectors whose
variational mass obeys the sharp systole inequality `⟨c, κ⟩² ≤ E(κ) ‖c‖²` (with
equality on `C_n` and strict excess on the theta graph).
:::

:::theorem "binding_and_sign" (lean := "Meno.TwoComplex.restrict_injective, Meno.TwoComplex.binding_kills_matter, Meno.TwoComplex.attach_partFn_lt, Meno.TwoComplex.partFn_add_killed, Meno.IncidenceGraph.binding_attractive_iff, Meno.theta_binding_attractive_class, Meno.wedge_binding_zero, Meno.exists_overlap_pos_binding_neg") (uses := "topology_matter_and_geometry")
Attaching 2-cells along integral cycles kills every matter sector with nonzero
face period, drops the partition function strictly, and partitions the spectrum
into survivors and casualties. At `b₁ = 2`, the intrinsic binding energy of two
basis sectors is positive iff their cycles overlap with consistent orientation
(strictly attractive on the theta graph, zero on a wedge), whereas at `b₁ = 3`
the doubled triangle exhibits screening (`⟨c₀, c₁⟩ > 0` with repulsive binding).
:::

:::theorem "gravity_time_and_currency" (lean := "Meno.SectorAction.cgf_sub_gibbsExpect_eq_relativeEntropy, Meno.SectorAction.gibbsExpect_le_cgf, Meno.SectorAction.gravity_defect, Meno.SectorAction.gravity_defect_eq_zero_iff, Meno.SectorAction.gravityDefect_nonneg_of_comonotone, Meno.exists_gravity_defect_neg, Meno.SectorAction.complexity_gravity, Meno.counting_gravity, Meno.SectorAction.lift_complexity_ge_gibbs_log_rate, Meno.sectionCost_eq_sum_log_fiberCount, Meno.IncidenceGraph.h1ReductionCRT, Meno.IncidenceGraph.residue_gravity_crossRatio, Meno.cycle3_crossRatio_neg, Headline.covariance_gravity_and_cumulant_kl") (uses := "duality_and_zeta, topology_matter_and_geometry")
The cumulant functional `cgf φ = log ⟨e^φ⟩` satisfies the exact KL identity
`cgf φ − ⟨φ⟩ = D_KL(μ ‖ μ_φ)` and unifies coupling, compression, temperature,
and resolution-tower defects: shared-base coupling has defect equal to the
log-correlation of redundancy profiles (vanishing iff zero Gibbs covariance,
nonnegative for comonotone profiles, and strictly negative under anti-aligned
profiles); reverse-description cost equals fiber information and sits below the
priced lift increment by a Jensen gap; and on the resolution tower, CRT reduces
four-resolution gravity to a scaled partition-function cross-ratio that is
strictly negative on `C₃` at `(2, 3)`.
:::

:::theorem "symmetry_and_self_reference" (lean := "Meno.cycle_no_invariant_representative, Meno.cycle_equivariant_section_iff, Meno.exists_equivariant_section_iff, Meno.symmetricChoicePrice_le_shannonEntropy, Meno.symmetricChoicePrice_le_entropy_add_asymmetry, Meno.cycle_symmetricChoicePrice_eq, Meno.no_self_enumeration, Meno.descriptionCost_split, Meno.log_card_lt_descriptionCost, Headline.symmetric_choice_and_self_reference") (uses := "gravity_time_and_currency")
For any group action on fine states and observations, an equivariant section
exists iff every observation has a stabilizer-fixed lift; otherwise every
stabilizer-invariant distribution pays at least the log of the smallest
stabilizer orbit in the fiber, and every distribution pays that floor as
entropy plus asymmetry (evaluated explicitly on `C_n` at resolution `q` as
`log (n / coprimePart n q)`). Independently, the Lawvere–Cantor diagonal rules
out surjections `A → (A → ZMod 2)` in every universe and prices the finite
predicate-space shortfall strictly above `log |A|`.
:::

:::theorem "correction_and_erasure" (lean := "Meno.noisyStep_closed_iff, Meno.TwoComplex.decodable_iff, Meno.cycle_not_decodable, Meno.cylinder_decodable_one, Meno.cylinder_not_decodable_two, Meno.TwoComplex.Decoder.recoveryCost_le_resolution, Meno.TwoComplex.entropy_split, Meno.TwoComplex.successProb_le_ml, Meno.TwoComplex.logicalEntropy_pos_iff, Meno.TwoComplex.record_hidden_bound, Meno.TwoComplex.ticks_mul_log_le, Meno.TwoComplex.sum_erasure_ge, Meno.TwoComplex.sum_condEntropy_ge, Meno.TwoComplex.Decoder.condEntropy_reset_le, Headline.decoding_distance_and_newton_zero") (uses := "binding_and_sign, gravity_time_and_currency")
On a 2-complex, a decoder maintains a one-valued class step under every error
of Hamming weight `≤ t` iff every non-exact cocycle has weight `> 2t` (distance
1 on bare cycles, exact distance 3 on the `C₃ × P₃` cylinder). Under a noise
law, error entropy splits into syndrome, logical, and gauge terms, ML decoding
is optimal, non-erasing correction must store syndromes in hidden memory until
finite memory runs out, and resetting to zero syndrome erases on average at
least `H(σ_* Q)` per tick (attained by any decoder's reset).
:::

:::theorem "completion_dichotomy" (lean := "Meno.meno_tfae, Meno.meno_dichotomy, Meno.exists_matter, Meno.IncidenceGraph.one_lt_classPartFn, Meno.IncidenceGraph.classSectorAction_gibbsVariance_energy_pos, Meno.IncidenceGraph.residueDefect_pos, Meno.IncidenceGraph.sectionCost_h1TowerMap") (uses := "topology_matter_and_geometry, gravity_time_and_currency")
On any finite multigraph, six properties are pairwise equivalent (`meno_tfae`,
conjunction form `meno_dichotomy`): `0 < b₁`, existence of a matter sector,
strict spectral excess `1 < Z`, strict harmonic energy variance, strict
uniform-entropy deficit at every resolution `q > 1`, and strictly positive
section cost for every genuine tower refinement `q → c q` (`c > 1`).
:::
:::::::
