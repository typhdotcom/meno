# Meno

*Structural Geometrodynamics in Lean 4*

Meno formalizes a speculative thesis and the obstruction that
sharpens it:

> **A universe minimizes the cost of describing itself** — gravity,
> matter, time, and uncertainty are faces of that minimization.
> **And no description of it closes**: there is no objective bit, no
> self-enumerating code, no preferred coordinate system. Matter is a
> constraint system that is locally consistent everywhere and
> globally unsatisfiable — and the universe is interesting exactly
> when it carries one.

Each denial in the second sentence is a theorem of this tree
([The stake, in theorems](#the-stake-in-theorems)), and the closing
"exactly when" is the completion object, a six-way equivalence at
the top of the import graph ([The dichotomy](#the-dichotomy)).

The carrier of the thesis is a **sector lattice with a
positive-definite quadratic action**: the lattice enumerates the
discrete sectors a system can occupy, the action prices them, the
Boltzmann sum reads the partition function, and duality, minimization,
and counting theorems connect the faces. The analytic crown is one
Siegel–Poisson duality, proved at full generality and consumed
everywhere: every duality in the tree flows through it, down to
Riemann's functional equation ([Duality](#duality)).

Everything below is a checked theorem — zero sorry, zero axiom
declarations, `lake build --wfail` green against Lean 4.37.0-rc1 and the pinned
Mathlib. The tree is organized into ten faces, indexed below
([The ten faces](#the-ten-faces)).

______________________________________________________________________

## The stake, in theorems

| Denial | Theorem |
| :--- | :--- |
| **No objective bit** | `cycle_no_invariant_representative` (G4): at `1 < gcd n q` no rotation-invariant cochain represents the winding class — the content is symmetric (`cycleRot_h1Map_int`), yet every encoding of it breaks the symmetry; the choice of bit is physical |
| **No self-enumerating code** | `no_self_enumeration` (G8): no type surjects onto its own `ZMod 2`-valued predicates — every type, every universe, no finiteness hypothesis; on a nonempty finite carrier the shortfall is priced (`log_card_lt_descriptionCost`) |
| **No preferred coordinate system** | `exists_unimodular_relating`: any two lattice bases are unimodularly related, and everything the physics reads is chart-invariant — the partition function (`basisGramData_partFn`), mass (`MatterSector.mass_chart`), binding (`bindingEnergyClass_chart`) |
| **Globally unsatisfiable, locally lawful** | `MatterSector.not_gradient` with `period_eq_zero_iff_exists_grad`: a matter sector is a constraint system that is locally consistent everywhere and globally unsatisfiable; `meno_tfae`: the five strict phenomena — matter, spectrum, fluctuation, deficit, arrow — are pairwise equivalent to cycles and to each other; any one certifies the rest, and `meno_dichotomy` is the conjunction chart |

______________________________________________________________________

## Why these pieces

**Complexity (`K`).** Every sector is weighted by `exp(−E)`; the
Boltzmann sum is the partition function `Z`, and `K = log Z` is the
cost of describing the system. Counting is the zero-energy special
case: a finite type describes for `log |A|`.

**The carrier.** For a graph the carrier is one bundled formal object —
`IncidenceGraph.classQuadAction`, the lattice `H¹(G;ℤ)` with the
polarized form `classForm`, positive definite on the real scalar
extension `ℝ ⊗[ℤ] H¹` (`classForm_self`, `classForm_chart`; integral
positivity and summability are derived, `Meno/LatticeAction.lean`).
`classSectorAction` is its analytic projection, and every
basis-coordinate quadratic action is a form-preserving chart of it
(`chartAction_h1Basis`).

**Sharing (gravity).** When two descriptions couple over a shared
base, encoding the base once is cheaper — and the defect from
exactness is the log-correlation of the two descriptions' redundancy
profiles (`gravity_defect`). Sharing saves exactly the base
precisely at zero covariance.

**Obstruction (matter).** A nonzero cohomology class is locally
consistent and globally unsatisfiable — no potential realizes it. The
irreducible obstruction carries variational mass.

**Compression (time).** A map that merges states destroys information.
Its reverse descriptions are its sections, and their counted cost is
the arrow of time, a coding theorem.

**Fluctuation (uncertainty).** The Gibbs state's variance is the
model's uncertainty, and its response to temperature is dissipation —
tied together by the fluctuation–dissipation identity.

**Symmetry (the physical bit).** Content can be symmetric while every
description of it breaks the symmetry: on the cycle the winding class
is rotation-invariant (`cycleRot_h1Map_int`), yet off coprimality no
rotation-invariant cochain represents it. The choice of bit is
physical.

**Correction (persistence).** A coarse observation keeps a one-valued
successor under noise only when the noise is pure gauge. Attached faces
supply a syndrome a decoder can answer, and answering it is priced: the
syndrome is erased at a fixed average rate, or stored where the
observation cannot see it, until the memory runs out.

**Self-reference (the open boundary).** No description system
enumerates its own binary predicates, and on a nonempty finite
carrier the shortfall is priced: the enumerable budget never pays for
the predicate space.

______________________________________________________________________

## The ten faces

Each face has four anchors: an impossibility, an exact law that
carries its own correction term, a strictness witness where the
correction is genuinely nonzero, and a boundary where it exactly
vanishes. Nine faces have that shape; G7 assembles five strict
phenomena into the completion object. The full tables live in the
linked sections; the anchors are the theorems themselves.

| Face | The law | The anchors |
| :--- | :--- | :--- |
| **G1 — geometry** ([Geometry](#geometry)) | Pairing squared is bounded by harmonic energy times chain norm; mass bounds the systole | law `pairing_sq_le_energy_mul_normSq`, `MatterSector.mass_systole`; boundary `dualNorm_combination_eq_iff`, equality `cycle_systole_equality`; strictness `theta_mass_gt_systole`; impossibility `MatterSector.not_gradient` |
| **G2 — gravity** ([Gravity](#gravity)) | The coupling defect is the log-correlation of the two redundancy profiles | law `gravity_defect`; boundary `gravity_defect_eq_zero_iff`; sign law `gravityDefect_pos_iff`, `gravityDefect_neg_iff`; direction `gravityDefect_nonneg_of_comonotone` with repulsion witness `exists_gravity_defect_neg`; strictness `twoSector_gravityDefect_pos`; impossibility `exists_gravity_defect_ne_zero` |
| **G3 — the tower** ([The resolution tower](#the-resolution-tower)) | The four-resolution defect is a cross-ratio of scaled partition functions | law `residue_gravity_crossRatio`, CRT `h1ReductionCRT`; boundary `residue_gravity_dvd`; strictness `cycle3_crossRatio_neg`; impossibility `exists_incomparable_residue_gravity_neg` |
| **G4 — symmetry** ([Symmetry](#symmetry)) | A symmetry-respecting description exists iff coprimality | law `cycle_equivariant_section_iff`; impossibility `cycle_no_invariant_representative`; strictness `cycle_four_two_no_equivariant_section`; boundary `cycle_three_two_equivariant_section`; in general `exists_equivariant_section_iff`, priced by `symmetricChoicePrice_le_shannonEntropy` |
| **G5 — time** ([Time and information](#time-and-information)) | The ratchet's priced increment dominates the Gibbs-mean log-redundancy | law `lift_complexity_ge_gibbs_log_rate`, `sectionCost_eq_sum_log_fiberCount`; boundary `lift_complexity_sub_eq_iff_fiberCount_const`; strictness `twoSector_jensen_gap_pos`; impossibility `sectionCostE_eq_zero_iff` |
| **G6 — binding** ([Binding](#binding)) | At `b₁ = 2`, the two basis sectors attract exactly when their cycles overlap with consistent orientation | law `binding_attractive_iff` on the intrinsic `bindingEnergyClass`; closed form `ofCycles_bindingEnergy_fin_two`; strictness `theta_binding_attractive_class`; boundary `wedge_binding_zero`; impossibility `exists_overlap_pos_binding_neg` |
| **G7 — the dichotomy** ([The dichotomy](#the-dichotomy)) | Cycles, matter, spectrum, fluctuation, deficit, arrow — pairwise equivalent | `meno_tfae`; conjunction chart `meno_dichotomy` |
| **G8 — self-reference** ([Self-reference](#self-reference)) | No self-enumeration, and the shortfall is priced | impossibility `no_self_enumeration`; law `descriptionCost_split`; strictness `log_card_lt_descriptionCost`; boundary `log_card_eq_descriptionCost_iff` |
| **G9 — the currency** ([The currency](#the-currency-g9)) | The Jensen gap is a relative entropy against the tilted Gibbs law; gravity's, time's, temperature's, and the tower's corrections are its recognitions | law `cgf_sub_gibbsExpect_eq_relativeEntropy`; boundary `cgf_sub_gibbsExpect_eq_zero_iff`, `cgf_bilinear_eq_zero_iff`; strictness `twoSector_cgf_gap_pos`, `twoSector_cgf_bilinear_pos`; impossibility `cgf_not_additive` |
| **G10 — correction** ([Correction](#correction-g10)) | Some decoder keeps the class step one-valued under every error of weight `≤ t` iff every non-exact cocycle weighs more than `2t`; returning to zero syndrome erases, on average per tick, at least the syndrome entropy | law `TwoComplex.decodable_iff`, rate `TwoComplex.sum_condEntropy_ge` attained by `TwoComplex.Decoder.condEntropy_reset_le`, price `TwoComplex.Decoder.recoveryCost_le_resolution`; boundary `TwoComplex.card_eq_iff_saturated`, `cylinder_not_decodable_two`; strictness `cylinder_decodable_one`, `cylinder_recoveryCost_lt`, `cylinder_gibbs_strict`; impossibility `cycle_not_decodable` |

______________________________________________________________________

## What is proved

### Duality

The Siegel–Poisson duality is proved once, in full generality —
non-diagonal Gram forms, any rank — and every duality in the program
flows through it: the carrier bundle carries an intrinsic, basis-free
dual; for a graph the dual **is topology** — priced `H₁` cycles
against harmonic `H¹` classes; and the concrete dualities are the
topological theorem read in concrete lattice bases. Riemann's
derivation of the functional equation runs through the same single
analytic source (`Meno/Zeta.lean`). And duality is **temperature,
inverted**: differentiating the scaled duality — once, then again —
yields the mean-energy and variance functional equations for every
bundled lattice action.

| Result | Statement |
| :--- | :--- |
| `QuadraticAction.duality` | `Z(π²·Q⁻¹) = √(det Q / π^r) · Z(Q)` at full generality, via multidimensional Poisson summation (`Meno/SiegelPoisson.lean`) |
| `QuadLatticeAction.duality` | The intrinsic duality, prefactor `√(disc/π^rank)`, its definition basis-free; outside its defining file the direct analytic invocation of `QuadraticAction.duality` occurs exactly once, here (its in-file scalar/real corollaries in `Meno/SiegelPoisson.lean` sit upstream of the bundle in the import order) |
| `chartAction_dual`, `disc_eq`, `disc_dual` | Every dual basis charts the intrinsic dual as the coordinate dual; the discriminant is basis-independent, with the reciprocal law `disc(Q^∨) = π^{2·rank}/disc(Q)` |
| `dualDual`, `duality_dualDual`, `partFn_dualDual` | The double dual is a bundled form-preserving involution — rank, energy, discriminant, and partition function transported — and applying the duality twice cancels the prefactors |
| `basisGramData_duality` | The per-chart coordinate duality, as a corollary |
| `cyclesDualEquiv` | Period evaluation is a perfect pairing `H₁(G;ℤ) ≃ Dual ℤ H¹(G;ℤ)` — well-defined by Stokes, bijective by the keystone; the transported form is `π²` times the unit-edge chain pairing |
| `cycle_harmonic_duality` | `Z(priced cycles) = √(disc/π^{b₁})·Z(harmonic classes)` (`Meno/BasisIndependence.lean`) |
| `classActionEquivCycleDual` | `classQuadAction ≃q cycleAction.dual`, through the equivalence calculus — `refl`/`trans`/`symm`/`dual` with identity, associativity, and inverse laws (`Equiv.trans_assoc`, `trans_symm`, `symm_trans`), contravariant dual functoriality (`dual_trans`, `dual_refl`, `dual_symm`) — with the two prefactors multiplying to one (`dual_prefactor_mul_one`) |
| `theta_siegelPoisson_duality`, `partitionFn_T_duality_via_spine` | The genuinely non-diagonal theta duality and the cycle-graph T-duality are `cycle_harmonic_duality` read in the concrete bases |
| `thetaGram_offDiag_ne_zero` | The theta Gram's off-diagonal is `−1/6 ≠ 0` — the non-diagonality of the flagship carrier is a theorem, not a remark |
| `QuadraticAction.selfDual`, `QuadraticAction.selfDual_iff` | Self-duality of a bundled action is the quadratic condition `Q² = π²·1` (`Meno/SiegelPoisson.lean`) |
| `QuadraticAction.dualityFlow`, `QuadraticAction.dualityFlow_eq`, `QuadraticAction.dualityFlow_eq_zero_iff` | The duality flow `K − K∨ = −½·log(det Q/π^r)` at every rank — zero exactly on the critical determinant `det Q = π^r` |
| `exists_dualityFlow_eq_zero_not_selfDual` | Negative result: at rank 2 the flow vanishes without self-duality — the critical surface is strictly bigger than the fixed locus |
| `QuadraticAction.duality_via_lattice`, `dualVia_partFn_duality` | A coordinate action embeds canonically (`ofQuadraticAction`), so the coordinate duality is a corollary of the intrinsic one; the categorical duality consumes the corollary (`Meno/SectorPresentation.lean`) |
| `disc_scale`, `scale_dual`, `scaled_duality` | Scaling multiplies the discriminant by `β^rank`, the dual of the scaled bundle is the inverse-scaled dual — `(β·Q)∨ = β⁻¹·(Q∨)`, an equality of bundles — and `Z_{Q∨}(β⁻¹) = √(β^rank·disc/π^rank)·Z_Q(β)` |
| `QuadLatticeAction.meanEnergy_T_dual` | `⟨E⟩_Q(β) + β⁻²·⟨E⟩_{Q∨}(β⁻¹) = rank/(2β)` — differentiated once, for every bundled lattice action |
| `gibbsVariance_T_dual`, `meanEnergy_self_dual` | Differentiating again — the established derivative theorems, no new lattice-sum differentiation — forces `Var_Q(β) + 2β⁻³·⟨E⟩_{Q∨}(β⁻¹) − β⁻⁴·Var_{Q∨}(β⁻¹) = rank/(2β²)`; a self-dual bundle sits at `⟨E⟩(1) = rank/4` |
| `classMeanEnergy_T_dual`, `classGibbsVariance_T_dual`, `classMeanEnergy_self_dual` | Both laws lock harmonic `H¹` to priced `H₁` at reciprocal temperatures — `⟨E⟩_{H¹}(β) + β⁻²·⟨E⟩_{H₁}(β⁻¹) = b₁/(2β)` |
| `theta_classMeanEnergy_T_dual`, `theta_gibbsVariance_T_dual` | Consumed on the non-diagonal theta carrier: `= 1/β`, `= 1/β²` |
| `quadraticMeanEnergy_T_dual`, `quadraticMeanEnergy_self_dual` | The scalar functional equation and the self-dual value `⟨k²⟩_π = 1/(4π)` as the unit instance (`Meno/Duality.lean`) |
| `scalarPartFn_eq_jacobiTheta` | The scalar partition function **is** Jacobi theta on the imaginary axis — the spine's Boltzmann sum identified with Mathlib's modular object (`Meno/QuadraticAction.lean`) |
| `scalarPartFn_duality`, `scalarPartFn_duality_via_poisson` | One scalar T-duality, two independent proof traditions — the modular `S`-transformation and Poisson summation — corroborating each other inside the spine |
| `menoMellin`, `meno_mellin` | The Mellin transform of the spine's excess partition function: `∫_{α>0} (Z(α)−1)·α^{s−1} = 2·Γ(s)·ζ(2s)` for `s > 1/2` (`Meno/Zeta.lean`) |
| `meno_zeta_functional_equation_real` | Riemann's reflection `π^{−s}·2Γ(s)ζ(2s) = π^{−(1/2−s)}·M(1/2−s)` — the functional equation of `ζ`, derived through the spine's T-duality residual |
| `menoSpectralIntegral`, `riemannZeta_three_eq_meno_spectral_integral` | `ζ(3) = (1/√π)·∫_{α>0} (Z(α)−1)·√α` — Apéry's constant is a spectral integral of the spine |

### The lattice zeta

Every bundled lattice action carries a zeta function, and its
functional equation is the scaled Siegel–Poisson duality read as an
inversion law (`Meno/LatticeZeta.lean`). The pair `(Z_Q, Z_{Q∨})` is a
functional-equation pair in Mathlib's sense (`WeakFEPair`): the
completed zeta, its continuation, and the reflection come from that one
hypothesis. For a graph the dual is the priced cycle lattice, so the
reflection exchanges cohomology and homology.

| Result | Statement |
| :--- | :--- |
| `QuadLatticeAction.exists_energy_gap`, `QuadLatticeAction.scaledPartFn_sub_one_le` | Every nonzero lattice point has energy at least some `c > 0` (coercivity at integer coordinates), so `Z(β) − 1 ≤ C·e^{−cβ}` past `β = 1` |
| `QuadLatticeAction.scaledPartFn_one_div` | **The inversion law**: `Z_Q(1/x) = √(π^rank/disc)·x^{rank/2}·Z_{Q∨}(x)` — `scaled_duality` at the dual bundle, the double dual transported back |
| `QuadLatticeAction.fePair`, `QuadLatticeAction.completedZeta` | The FE-pair `(Z_Q, Z_{Q∨})` of weight `rank/2`, root number `√(π^rank/disc)`, vacuum constant terms; the completed lattice zeta `Λ_Q` |
| `QuadLatticeAction.completedZeta_functional_equation` | **The functional equation**: `Λ_Q(rank/2 − s) = √(π^rank/disc)·Λ_{Q∨}(s)` for every complex `s` |
| `QuadLatticeAction.summable_energy_rpow`, `QuadLatticeAction.hasSum_completedZeta` | **The Dirichlet expansion**: `∑_{a≠0} E(a)^{−σ}` converges for `σ > rank/2`, and there `Λ_Q(s) = Γ(s)·∑_{a≠0} E(a)^{−s}` — Riemann's Mellin step at every lattice |
| `QuadLatticeAction.Equiv.completedZeta_eq` | The zeta is an invariant of the bundle: equivalent actions have the same completed zeta |
| `IncidenceGraph.completedZeta`, `IncidenceGraph.completedZeta_functional_equation` | **The topological functional equation**: the zeta of harmonic `H¹(G;ℤ)` at `b₁/2 − s` is the zeta of priced `H₁(G;ℤ)` at `s`, times `√(π^{b₁}/disc)` |

### A graph zeta vanishing where an Euler product cannot

The theta graph `θ(1,1,2)` has cycle Gram `!![2, −1; −1, 3]`, so its
harmonic carrier is the non-principal form `F = 3x² − 2xy + 2y²` of
discriminant `−20`, scaled by `1/5`, and its zeta is `Γ(s)·5^s·Z_F(s)`
past `Re s = 1`. `Z_F` has a Davenport–Heilbronn zero near
`1.993941 + 23.019605i`, in the half-plane of absolute convergence where
no Euler product can vanish. The zero is certified by the kernel alone, with no
compiled evaluation trusted: a Newton contraction on a disc of radius `0.03`, fed by
a pure-`ℕ` interval engine at `U = 2⁶⁴` whose sweep of the `14 000`-odd
lattice points with `Q ≤ 10⁴` the kernel evaluates (`decide +kernel`,
about three and a half minutes), with explicit shell bounds on the tail.

| Result | Statement |
| :--- | :--- |
| `exists_zero_of_newton` | **The Newton certificate**: a `q`-contraction `z ↦ z − f(z)/c` of a closed disc, from `‖f′ − c‖ ≤ q‖c‖` and `‖f(z₀)‖ ≤ (1 − q)ρ‖c‖`, has a zero of `f` (`Meno/ZetaZero.lean`) |
| `Epstein.Coercive.exists_zero` | The zero criterion for an Epstein zeta `Z(s) = ∑ Q(k)^{−s}`: three numbers — `‖Z(z₀)‖`, `‖Z′(z₀) − c‖` and a bound on `∑ (log Q)²·Q^{−(Re z₀ − ρ)}` |
| `Epstein.Coercive.tsum_split`, `Epstein.Coercive.ltail_le` | The cutoff split into a finite square and a tail, and the log-weighted shell bound on the tail through `log x ≤ x^τ/(eτ)` |
| `Engine.boxAcc_holds` | **Engine soundness**: the fixed-point sweep of `[−B, B]²` encloses `Re`, `Im` of `∑ q^{−z₀}` and `∑ −log q·q^{−z₀}` and bounds `∑ (log q)²·q^{−σ}`, with outward-rounded `exp`, `log`, `cos`, `sin` (`Meno/ZetaZeroEngine.lean`) |
| `Engine.exists_zero_of_acc` | **The certificate bridge**: an `ok` sweep, three tail bounds and two scalar inequalities place a zero within `ρ` of the engine's centre (`Meno/ZetaZeroCert.lean`) |
| `DH.sweep` | The sweep itself, run by the kernel (`Meno/ZetaZeroSweep.lean`) |
| `DH.exists_zero` | **A Davenport–Heilbronn zero**: `Z_F` vanishes within `0.03` of `1.993941 + 23.019605i` |
| `theta112_completedZeta_eq` | **The graph zeta is an Epstein zeta**: `Λ_{θ(1,1,2)}(s) = Γ(s)·5^s·Z_F(s)` for `Re s > 1` (`Meno/GraphZetaZero.lean`) |
| `theta112_completedZeta_zero` | **The graph zeta vanishes past the line of absolute convergence**: at some `s` with `Re s > 1.96`, `\|Im s − 23.0196\| < 0.031` |

### Topology, intrinsically

Every finite multigraph (`IncidenceGraph`) carries an intrinsic
integral cycle lattice `H₁(G;ℤ) = ker ∂ℤ` and cohomology
`H¹(G;ℤ) = ℤ-cochains ⧸ gradients`. A presentation **is** a lattice
basis `Module.Basis (Fin n) ℤ G.cycleLattice`: closedness,
real/integer independence,
period realizability, integral potentials, spanning, and the keystone
equivalences are all theorems of any basis (`Meno/GraphHomology.lean`).
The topology layer itself is deliberately unpriced.

| Result | Statement |
| :--- | :--- |
| `IncidenceGraph.cycleBasis` | The fundamental basis equips *every* finite graph, via a saturation argument, the PID structure theorem, and a walk-integration engine |
| `h1QuotEquiv` | `H¹(G;ℤ) ≃ ℤ^{b₁}` for every finite graph |
| `b1_eq` | Euler's formula `b₁ = \|E\| − \|V\| + c`, proved in the topology layer |
| `cochainQuotEquivR`, `finrank_cochainQuotR` | The real keystone: `(E → ℝ) ⧸ im(grad) ≃ ℝ^{b₁}`, with the dimension count |
| `spanning_of_card_eq_b1` | The Euler criterion for spanning: any `b₁`-many independent closed edge-vectors span every closed edge-vector |
| `thetaGraph_b1'`, `wedgeGraph_b1'` | The concrete Betti numbers `b₁(θ) = 2` and `b₁(C_{n₁} ∨ C_{n₂}) = 2`, recomputed through `card_eq_b1` — corroborating the Euler computations (`Meno/GraphInstances.lean`) |
| `finrank_gauge`, `period_eq_zero_iff_exists_grad` | The gauge theorem `dim(ker grad) = #components` — connectivity governs gauge, never exactness |
| `gramOf_cyclesR_posDef` | The positive-definite unit-edge Gram is a theorem of the **priced** layer (`Meno/PeriodHarmonic.lean`) |

### Basis independence

Nothing the physics reads depends on a choice of basis.

| Result | Statement |
| :--- | :--- |
| `card_eq_b1` | Every lattice basis has exactly `b₁` elements |
| `exists_unimodular_relating` | Any two bases are unimodularly related (`Meno/BasisIndependence.lean`) |
| `cycleLatticeBasis_unimodular_related`, `wedgeLatticeBasis_unimodular_related`, `thetaLatticeBasis_unimodular_related` | The hand-built cycle, wedge, and theta bases are unimodularly related to the fundamental basis |
| `exists_int_coords` | Primitivity is forced |
| `basisGramData_partFn`, `IncidenceGraph.partFn`, `MatterSector.mass_chart` | Energies, masses, and the partition function are functions of the graph alone |

### Matter

A matter sector is a nonzero class of `H¹(G;ℤ)` (`MatterSector`,
`Meno/Matter.lean`); its mass is the intrinsic harmonic energy
(`IncidenceGraph.harmonicEnergy`). **Matter is trapped paradox** —
locally consistent, globally unsatisfiable.

| Result | Statement |
| :--- | :--- |
| `harmonicEnergy_pos` | Mass is positive for every nonzero class |
| `harmonicEnergy_isLeast` | Mass is attained as the least cochain energy among realizers |
| `MatterSector.mass_pos`, `MatterSector.mass_isLeast` | The same two facts read at the sector level: every matter sector's mass is positive and variationally attained |
| `energy_eq_harmonicEnergy` | Every presentation computes it |
| `not_gradient` | Every cochain realizing a nonzero class admits no potential |
| `exists_matter` | Nontrivial topology forces matter |
| `wedge_exists_matter`, `wedgeMatter₁_mass` | Concretely on the genuine wedge: matter exists, and the first-cycle sector weighs exactly `1/n₁` (`Meno/CycleHarmonic.lean`) |
| `annihilation` | Annihilation releases the pair's full rest mass |

### Binding

Attaching a 2-cell along a cycle changes the space and kills the
matter that wrapped it (`Meno/Binding.lean`). The theorem that
releases an *energy* equal to a rest mass is algebraic annihilation.

| Result | Statement |
| :--- | :--- |
| `restrict_injective`, `range_restrict` | The induced restriction `H¹(X) → H¹(G)` is injective, with image exactly the classes annihilating the attached cycles |
| `binding_kills_matter` | A sector with nonzero period around a filled face has **no image at all** |
| `attach_h1`, `finrank_attach_h1Homology` | On homology, `H₁(X) = H₁(G)/⟨c⟩` — free of rank `b₁ − 1` for primitive `c` |
| `theta_attach_finrank` | Concretely: filling the theta graph's first cycle leaves `H₁` free of rank exactly `1` (`Meno/ThetaBinding.lean`) |
| `TwoComplex.energy_isLeast` | Survivors keep their exact mass |
| `attach_partFn_add_le`, `attach_partFn_lt` | The partition function strictly drops — by at least the killed sector's entire Boltzmann weight |
| `TwoComplex.partFn_add_killed` | The spectrum *partitions exactly* into survivors and casualties |
| `theta_binding_kills`, `theta_removed_weight` | Concretely: filling the theta graph's first cycle kills its `1/3`-mass sector and costs the spectrum at least `exp(−1/3)` (`Meno/ThetaBinding.lean`) |
| `ofCycles_interaction_fin_two`, `ofCycles_bindingEnergy_fin_two` | **The closed form at `b₁ = 2`** (G6, `Meno/BindingSign.lean`): the priced Gram is the inverse chain Gram (`basisGramData_gram`), so the unit sectors' interaction is `−⟨c₁,c₂⟩/det` and their binding energy `2⟨c₁,c₂⟩/det`, with the chain determinant positive |
| `bindingEnergyClass`, `bindingEnergyClass_chart` | **The intrinsic binding energy** of two `H¹` classes, through `harmonicEnergy` — invariant under the unimodular action by construction, computed by every basis chart |
| `binding_attractive_iff`, `theta_binding_attractive_class` | **The binding sign criterion** (G6): on a rank-two cycle lattice (`b₁ = 2`), the two basis sectors attract **exactly when their cycles overlap with consistent orientation** — `0 < bindingEnergyClass ↔ 0 < ⟨c₁,c₂⟩`. The left side is intrinsic (`bindingEnergyClass`, computed by every chart), so the sign is forced by topology, not by choice of basis. Strictness witness: the intrinsic binding of the theta classes is positive, their cycles overlapping with `⟨c₁,c₂⟩ = 2` |
| `wedge_binding_zero` | **The boundary** (G6): the wedge's basis cycles share no edge, the overlap is zero — disjoint matter does not bind |
| `exists_overlap_pos_binding_neg`, `screened_binding_repulsive`, `screened_overlap_pos`, `screenedTriangle_b1` | **The impossibility** (G6): the sign law is genuinely rank-two. The doubled triangle (`screenedTriangle`, the triangle with two edges doubled) has `b₁ = 3`; its first two basis cycles overlap with consistent orientation (`⟨c₀,c₁⟩ = 1`) yet their sectors bind with energy `−1/4` — both run through the short third cycle, and the third channel screens the overlap. Beyond rank two the sign is a cofactor, not the overlap |
| `HarmonicGramData.bindingEnergy_eq`, `theta_interaction`, `theta_bindingEnergy`, `theta_binding_attractive` | Binding energy is `−2·interaction`; at theta the interaction is `−1/6` — **the closed-form instance** `−2/12` (`⟨c₁,c₂⟩ = 2`, `det = 12`) — the binding energy `1/3`, and the joint sector strictly cheaper than its parts: **attraction**. The criterion's own witness is `theta_binding_attractive_class` |

### Time and information

Descriptions at finite resolution are counted exactly, and the ratchet
is **derived, not defined**: reverse-description cost *equals* fiber
information as a coding theorem. The numerical costs are defined only on
finite types, so `Nat.card`'s junk zero on infinite types never
enters a statement. And the information face inhabits the thesis's **one
integral carrier**: the resolution-`q` residue is
exactly the carrier's quotient, and time's arrow is priced against the
action, not only against counts (`Meno/InfoRatchet.lean`,
`Meno/ResolutionCount.lean`).

| Result | Statement |
| :--- | :--- |
| `card_quotient` | K1: descriptions at resolution `q` modulo local re-description number exactly `q^{b₁}` — every modulus, every finite graph |
| `log_card_split` | K2: description cost splits as gauge + incompressible residue |
| `card_fiber`, `card_gauge` | K3: every compression fiber is uniform, with gauge group `q^{\|E\|−b₁}` — Euler's formula read as a factorization of counts |
| `theta_residue_count`, `theta_gauge_count` | K1 and the gauge count consumed at the theta graph: `q²` residue classes, `q⁴` gauge volume (`Meno/ThetaHarmonic.lean`) |
| `card_sections`, `log_card_sections` | The reverse descriptions of a map are its sections, counted exactly; reverse-description cost equals fiber information |
| `sectionCost_eq_fiberInfoCost`, `descriptionCost_eq` | The same coding identity named at the cost level for any surjection; the forward cost of describing a map is `log \|A → B\|` |
| `sectionCost_pos_of_not_injective` | Reversing a genuinely lossy map has strictly positive cost — the arrow is strict |
| `card_compression_sections` | The compression's sections in closed form: `\|G_q\|^{q^{b₁}}` — one independent gauge choice per incompressible class |
| `sectionCost_compression`, `recoveryCost_compression` | The coding theorem, for the global gauge-fixing and for a single class |
| `sectionCostE_eq_top_iff`, `sectionCostE_eq_zero_iff`, `recoveryCostE_eq_top_iff` | The extended cost is `⊤` when no section exists, zero cost characterizes bijections, unproducible outputs are priced at `⊤` |
| `sectionCostE_eq_sum_recoveryCostE` | The extended coding identity holds on both sides of the boundary — an impossible inverse is not free |
| `section_not_surjective_of_not_injective`, `simplicial_ratchet` | Where fibers are infinite, the cardinality-free form: a section of a non-injective map always misses states |
| `classSectorAction`, `classSectorAction_energy`, `basisGramData_partFn_eq_classSectorAction` | The intrinsic sector action is `H¹(G;ℤ)` with the harmonic energy; every basis-coordinate action is a chart of it (`Meno/BasisIndependence.lean`) |
| `h1ResQuotEquiv`, `latticeQuotEquivQ_h1Res` | Coefficient reduction `h1Res` is surjective with kernel `q·H¹(G;ℤ)`, giving `H¹(G;ℤ)⧸q·H¹(G;ℤ) ≃ H¹(G;ZMod q)`, coordinates commuting with the keystones |
| `uniformAction_h1ResQuot_complexity`, `uniformComplexity_split_carrier` | The residue's uniform complexity `b₁ · log q` and the K2 split, derived through that reduction |
| `residueMass`, `residueMass_chart`, `descriptionMass` | The carrier's intrinsic Gibbs distribution pushes forward to the residue — positive, normalized, computed by every basis chart — and lifts uniformly through the compression |
| `descriptionEntropy_split` | Description entropy = residue entropy + the gauge log |
| `sectionCost_carrierCompression_div`, `sectionCost_carrierCompression_action` | The per-sector gauge-fixing cost is exactly that conditional entropy — at the action level, exactly `K(descriptionAction) − K(residueAction)` |
| `sectionCost_eq_sum_log_fiberCount` | **The counted cost, non-uniform** (G5): a surjection's reverse-description cost is `Σ_d log (fiberCount f d)` — the coding theorem read through the redundancy profile |
| `lift_complexity_ge_gibbs_log_rate` | **The Jensen ratchet bound** (G5): `⟨log ∘ fiberCount f⟩ ≤ K(lift f) − K` — the priced increment dominates the Gibbs-mean log-redundancy |
| `lift_complexity_sub_eq_iff_fiberCount_const` | **The boundary** (G5): the Jensen gap vanishes iff the redundancy is constant — full Gibbs support makes the boundary exact; the ratchet's defect is one more fluctuation quantity |
| `twoSector_jensen_gap_pos` | **The strictness** (G5): at the two-sector witness the Jensen gap is strictly positive |
| `SectorAction.sectionCost_uniformLift` | **The constant-redundancy chart**: `sectionCost f / \|Λ\| = K(uniformLift) − K(base)` — both sides collapse to `log m` at constant fibers |

### Self-reference

The diagonal corner (G8): **no description system enumerates its own
binary predicates, and the shortfall is priced.** The scope is stated
plainly: this is the Lawvere/Cantor core in Meno's vocabulary — the
fixed-point-free diagonal on `ZMod 2`-valued predicates — not a
formalization of the incompleteness theorems (`Meno/Diagonal.lean`).

| Result | Statement |
| :--- | :--- |
| `no_self_enumeration` | **The impossibility** (G8): for every type `A`, in every universe, with no finiteness hypothesis, there is no surjection `A → (A → ZMod 2)` — the direct diagonal |
| `descriptionCost_split` | **The exact law** (G8): on a nonempty finite carrier the forward cost of a binary predicate is the enumerable budget plus its own correction term — `descriptionCost f = log \|A\| + log (\|A → ZMod 2\| / \|A\|)` |
| `log_card_lt_descriptionCost` | **The strictness — the cost corollary** (G8): the correction term is strictly positive at every nonempty finite carrier — `log \|A\| < descriptionCost f` — derived through the counting shadow of the diagonal itself, not from an independent numeric bound |
| `log_card_eq_descriptionCost_iff` | **The boundary** (G8): budget equals price **iff** the carrier is empty — the shortfall vanishes exactly where there is nothing to describe |

### Symmetry

The no-go face (G4): descriptions exist and are priced (K1–K3), and a
description respecting the system's own symmetry can fail to exist at
all. `IncidenceGraph.Auto` is the generic automorphism — vertex and
edge equivalences commuting with `src` and `tgt` — with the pullback
`Auto.cochainMap` on `R`-cochains, its commutation with the gradient
(`Auto.cochainMap_grad`), and the descended actions `Auto.h1Map` (any
coefficient ring) and `Auto.h1ReductionMap` (the finite reduction of
the intrinsic carrier). On the cycle graph the rotation `cycleRot`
acts transitively on edges — an invariant cochain is constant
(`cycleRot_invariant_eq_const`) — and trivially on classes. The
winding-one generator (`windingOneClass`, through the class map
`h1ResClass`) then admits no symmetric description off coprimality:
where the symmetric description fails, every encoding of the class
breaks the symmetry — the choice of bit is physical.

| Result | Statement |
| :--- | :--- |
| `cycle_no_invariant_representative` | **The impossibility**: at `1 < gcd n q` no rotation-invariant cochain represents the generator class — invariance forces constancy, a constant's winding is `n·c`, and `n·c = 1` in `ZMod q` is exactly invertibility of `n` |
| `cycle_equivariant_section_iff` | **The exact law**: a rotation-equivariant section of the resolution-`q` compression exists iff `gcd n q = 1`; the forward construction is the constant cochain scaled by `n⁻¹ mod q` |
| `cycleRot_h1Map_int`, `cycleRot_h1ReductionMap` | The rotation is trivial on integral classes and on the carrier's finite reduction — the *content* is symmetric even where every *description* of it is not |
| `cycle_four_two_no_invariant_representative`, `cycle_four_two_no_equivariant_section` | **The strictness witness** at `(n, q) = (4, 2)`: no invariant representative, no equivariant section |
| `cycle_three_two_equivariant_section` | **The boundary witness** at `(n, q) = (3, 2)`: the equivariant section, exhibited |

#### Symmetric choice

G4 holds for any group (`Meno/SymmetricChoice.lean`). Let `Γ` act on
fine states and observations, with `p` equivariant. Sections always
exist; one commuting with `Γ` exists iff every observation has a lift
fixed by its stabilizer. Where none exists, symmetric choice is still
possible as a distribution, and its least entropy is the log of the
smallest stabilizer orbit in the fiber.

| Result | Statement |
| :--- | :--- |
| `exists_equivariant_section_iff` | **The law**: an equivariant section exists iff every `y` has a lift fixed by `stabilizer Γ y` — any group, any types; the backward direction chooses one lift per orbit |
| `symmetricChoicePrice_le_shannonEntropy` | **The price**: every stabilizer-invariant distribution on the fiber has entropy at least `log` of the smallest stabilizer orbit (`symmetricChoicePrice`) |
| `exists_symmetricChoice_entropy_eq` | **Attainment**: the uniform distribution on a smallest orbit is symmetric and costs exactly the price |
| `symmetricChoicePrice_eq_zero_iff`, `exists_equivariant_section_iff_price` | **The boundary**: the price vanishes iff a fixed lift exists; an equivariant section exists iff it vanishes everywhere |
| `symmetricChoicePrice_le_entropy_add_asymmetry` | **The ledger**: every distribution on the fiber pays the price as entropy plus asymmetry — the entropy that averaging over stabilizer orbits adds (`symmetrize`, `asymmetry_nonneg`, its relative entropy against the average). Classically a representative is paid for by mixing or by choosing |
| `asymmetry_dirac` | **The choosing corner**: a point mass pays `log` of its stabilizer orbit, all in asymmetry; the uniform orbit of `exists_symmetricChoice_entropy_eq` is the mixing corner, all in entropy |
| `symmetricChoicePrice_le_recoveryCost` | **The ceiling**: the price never exceeds the fiber's recovery cost `log \|p⁻¹{y}\|` |
| `cycle_symmetricChoicePrice_pos` | **The strictness**: on `C_n` at `1 < gcd n q`, under the rotation's `ℤ`-action, the winding-one class has positive price |
| `cycle_symmetricChoicePrice_eq` | **The cycle's price, exactly**: `log (n / coprimePart n q)`, with `coprimePart n q` the largest divisor of `n` coprime to `q` — the log of the part of `n` that shares its primes with `q`; `log 4` at `(4, 2)` (`cycle_four_two_symmetricChoicePrice`) |

### Correction (G10)

When does a coarse observation keep a one-valued successor under
noise, and what does keeping it cost? The face answers in six steps.

1. **Closure.** A noisy linear step descends to classes iff every
   error is pure gauge. On a graph a single edge error already breaks
   it.
2. **Decoding.** Attached faces supply a syndrome. Some decoder
   restores closure under every error of weight `≤ t` iff every
   non-exact cocycle weighs more than `2t`.
3. **The price.** A closed corrected step costs at most the syndrome
   count plus the gauge; the class is never paid for.
4. **Under a noise law.** A fully supported error law is never
   closable. Its entropy splits into a syndrome term, a logical term
   and a gauge term; maximum-likelihood decoding is optimal; and the
   logical term is positive exactly when some cocycle is not exact.
5. **Records.** A corrector that erases nothing must write the
   syndrome into memory the observation cannot see. Visible memory adds
   nothing, and a finite memory runs out.
6. **The erasure rate.** Returning to zero syndrome erases, on average
   per tick, at least the syndrome's log-count, or its entropy under a
   noise law. A decoder's reset attains the rate.

Together these give each term of the error-entropy split
(`TwoComplex.entropy_split`) its fate:

| Term | Fate | Anchors |
| :--- | :--- | :--- |
| Syndrome, `H(σ_*P)` | Erased at that average rate, or written to hidden memory, which a finite system exhausts | `TwoComplex.sum_condEntropy_ge`, `TwoComplex.Decoder.condEntropy_reset_le`, `TwoComplex.record_hidden_bound`, `TwoComplex.ticks_mul_log_le` |
| Logical, `H(π_*P \| σ̄)` | The class left undetermined by the syndrome: positive, with every decoding rule failing with positive probability, iff some cocycle is not exact | `TwoComplex.logicalEntropy_pos_iff`, `TwoComplex.successProb_lt_one` |
| Gauge, `H(P \| π)` | Not charged to the reset: an error's log-count is at most the reset's erasure plus `log \|gauge\|` | `TwoComplex.Decoder.log_card_le_erasure_add_gauge`, `TwoComplex.condEntropy_gauge_le` |

#### Closure

A step `r` on fine states is closed over observations `π`, `π'`
(`StepClosed`) when the observation of every successor is a function
of the current observation: the step descends to a one-valued map on
observations. On the carrier the fine states are cochains and the
observation is the class map. The step's descent requires gauge
covariance, and the cost of descending is priced: what the class map
forgets is the gauge fiber, recovered at `log |gauge|`
(`recoveryCost_compression`).

| Result | Statement |
| :--- | :--- |
| `stepClosed_iff`, `StepClosed.unique` | The fiberwise form: any two successors of any two states in one fiber share a fiber; on a surjective observation of a total step the descended map is unique |
| `noisyStep_closed_iff` | **The exact law**: linear dynamics `f` followed by additive error from `S ∋ 0` has a one-valued step on quotients iff `f` carries gauge into gauge and every error is pure gauge |
| `noisyStep_closed_eq_mapQ`, `StepClosed.comp` | **The induced map**: a closed noisy step moves classes by `mapQ f` whatever the errors, and closed steps compose — the class trajectory of a closed history is the quotient module's structure maps, so every invariant of those maps is error-blind |
| `linearStep_closed_iff`, `IncidenceGraph.Auto.stepClosed` | The errorless law, and its symmetry instance: every automorphism's pullback descends to classes at every coefficient ring |
| `IncidenceGraph.cochainNoise_closed_iff`, `IncidenceGraph.edgeNoise_closed_iff` | On the carrier: additive cochain error is closed on classes iff every error is exact; single-edge error at `e` is closed iff the indicator of `e` is exact |
| `cycle_single_not_exact`, `cycle_edgeNoise_not_closed` | **The strictness witness**: on `C_n` at any resolution `q > 1`, no edge indicator is exact, so single-edge error at any edge has no one-valued class step — on a graph the class has error distance one |
| `bridge_edgeNoise_closed` | **The boundary witness**: on the one-edge graph `bridgeGraph`, single-edge error is closed at every coefficient ring |

#### Decoding

On a graph every cochain is a cocycle, so single-edge error changes
the class. A `TwoComplex` adds the constraint: its **syndrome** is
the vector of periods around the attached faces, and its cocycles
are the cochains of zero syndrome. A `Decoder` answers each syndrome
with a cochain carrying it; the corrected step adds an error `s` and
subtracts the answer, leaving the residual `s − D(σ s)`, a cocycle.
Which error weights some decoder can absorb is fixed exactly by the
lightest non-exact cocycle.

| Result | Statement |
| :--- | :--- |
| `TwoComplex.syndrome`, `TwoComplex.cocyclesR`, `TwoComplex.range_grad_le_cocyclesR` | The face periods at any coefficient ring; cocycles are their kernel and contain the gradients (`grad_dotProduct_castCycle`) |
| `TwoComplex.Decoder.corrected_closed_iff` | **The closure law**: the corrected step on cocycles is closed on classes iff every residual is exact |
| `TwoComplex.decodable_iff` | **The distance law**: some decoder makes the corrected step closed under every error of Hamming weight `≤ t` iff every non-exact cocycle has weight `> 2t` |
| `TwoComplex.minWeightDecoder`, `TwoComplex.minWeightDecoder_residual_exact` | Achievability: the minimum-weight decoder's residual weighs at most `2t` (`hammingNorm_sub_le`) |
| `TwoComplex.Decoder.exists_residual_not_exact` | The converse: a non-exact cocycle of weight `≤ 2t` splits into two errors of weight `≤ t` with one syndrome, whose residuals differ by it |
| `cycle_not_decodable` | **The impossibility**: on `C_n` with no faces (`bareComplex`), at resolution `q > 1`, no decoder corrects a single error |
| `cylinder_decodable_one` | **The strictness witness**: on the cylinder `C₃ × P₃` with its six squares filled (`cylinderComplex`), over `ZMod 2`, every nonzero cocycle weighs at least `3` (`cylinder_cocycle_weight`, kernel-checked by `cylinder_pair_cocycle`), so single errors are corrected |
| `cylinder_not_decodable_two` | **The boundary witness**: the radial cut `cylCut` is a non-exact cocycle of weight `3`, detected by the inner ring `cylRing` — no decoder corrects every pair, and the distance is exactly three |

#### The price of correction

The corrected step `(ω, s) ↦ ω + (s − D(σ s))` forgets the error:
every fiber is a copy of the error set, so recovering an input costs
`log |S|`. Closure bounds that price by what the syndrome reports
plus the gauge; the class term `b₁ · log q` of K2 never enters
(`Meno/DecodingCost.lean`).

| Result | Statement |
| :--- | :--- |
| `TwoComplex.exists_closing_decoder_iff` | **The decoder-free closure law**: some decoder leaves every residual exact iff errors of equal syndrome differ by gauge |
| `TwoComplex.Decoder.correctedMap`, `TwoComplex.Decoder.recoveryCost_correctedMap` | The corrected step as a map on cocycle–error pairs; its recovery cost is `log \|S\|` at every output |
| `TwoComplex.card_fiber_le_gauge`, `TwoComplex.card_le_card_syndrome_mul_gauge` | **The capacity law**: each syndrome fiber of a closable error set injects into the gauge, so `\|S\| ≤ \|σ S\| · \|gauge\|` |
| `TwoComplex.card_eq_iff_saturated` | **The boundary**: equality iff `S` is gauge-saturated — closed under adding any gradient |
| `TwoComplex.Decoder.recoveryCost_le`, `TwoComplex.Decoder.recoveryCost_eq_iff` | **The price**: a closed corrected step costs at most `log \|σ S\| + log \|gauge\|`, exactly at saturation |
| `TwoComplex.Decoder.recoveryCost_le_resolution` | At resolution `q` the gauge term is K2's: `log \|σ S\| + (\|E\| − b₁) · log q` (`card_gauge`) |
| `cylinder_recoveryCost_lt` | **The strictness witness**: single errors on the cylinder are corrected, but a vertex gradient of weight `3` leaves the error set — the price falls strictly below the bound |
| `gaugeErrors_card_eq` | **The boundary witness**: pure-gauge errors attain the capacity law — one syndrome, a full gauge coset |

#### Under a noise law

The capacity law needs a closable error set, and a fully supported
error law never is: an error with the distance's weight has positive
mass. Under such noise the class step is one-valued only with some
probability. Factoring the syndrome through the gauge quotient,
`σ = σ̄ ∘ π` (`TwoComplex.classSyndrome`), the price splits three
ways (`Meno/DecodingGibbs.lean`).

| Result | Statement |
| :--- | :--- |
| `TwoComplex.entropy_split` | **The error-entropy split**: `H(P) = H(σ_*P) + H(π_*P \| σ̄) + H(P \| π)` — syndrome information, the **logical entropy** (`TwoComplex.logicalEntropy`: which class, given the syndrome), and the gauge term |
| `TwoComplex.condEntropy_gauge_le`, `TwoComplex.condEntropy_gauge_lt` | **The gauge bound**: on a fully supported law the gauge term is at most `log \|gauge\|`, strictly unless the law is uniform on gauge cosets (`TwoComplex.card_gaugeFiber`) |
| `TwoComplex.successProb`, `TwoComplex.successProb_eq_sum` | **The success law**: a decoding rule guesses a class per syndrome and succeeds with the mass of each guessed class carrying its syndrome |
| `TwoComplex.mlRule`, `TwoComplex.successProb_le_ml` | **ML optimality**: the rule choosing a heaviest class in each syndrome fiber beats every rule — every decoder is a rule (`TwoComplex.Decoder.successProb_eq`) |
| `TwoComplex.Decoder.successProb_eq_one`, `TwoComplex.logicalEntropy_eq_zero` | **The boundary**: a decoder closing the support succeeds with probability one and leaves no logical entropy — the counting law is the zero-logical-entropy chart (`FinDist.condEntropy_eq_zero_of_injOn`) |
| `TwoComplex.logicalEntropy_pos_iff`, `TwoComplex.successProb_lt_one` | **The logical dichotomy**: on a fully supported law, logical entropy is positive iff some cocycle is not exact, and then every rule fails with positive probability |
| `cylinder_gibbs_strict` | **The strictness witness**: on the cylinder over `ZMod 2` the radial cut forces both, for every fully supported law |

The dichotomy settles every fixed size; how the two quantities scale is
numerical. scripts/threshold.py estimates them on the `L × L` torus
(`H¹ = (ℤ/2)²`) under i.i.d. edge flips at rate `p`, computing each
class's gauge-summed mass exactly by row transfer matrix and checking
against full enumeration at `L = 3`. For `L = 4…8`, the logical-entropy
curves cross at `p ≈ 0.104–0.109`. Below the crossing they fall with
`L`; above it they rise. ML failure has the same crossing between
sizes of equal parity (`p ≈ 0.104–0.116`).

#### Records

A corrector that erases nothing reads the noisy state and writes a
fine state together with a record into blank memory `K`, by an
injective map (`recordStep`). Injectivity sends the noisy states
reachable from one fiber into the one fiber a closed step lands in, so
the observation's fiber size is the capacity, and only memory inside
the fiber counts (`Meno/Record.lean`).

| Result | Statement |
| :--- | :--- |
| `card_reach_le_card_fiber` | **The record bound**: a non-erasing step closed over `π`, `π'` injects the noisy states reachable from the fiber over `o` into the fiber over `g o` |
| `TwoComplex.record_hidden_bound` | **The hidden bound**: with the record unobserved, a closed non-erasing step writes at least as many records as `S` meets gauge classes (`TwoComplex.card_mul_le_card_reach`, `TwoComplex.card_classFiber`) |
| `TwoComplex.record_visible_closed` | **The visible collapse**: with the record observed, a closed non-erasing step tolerates only pure-gauge errors — the errorless law of `noisyStep_closed_iff`, the memory adding nothing |
| `TwoComplex.Decoder.recorder_injective`, `TwoComplex.Decoder.recorder_closed`, `TwoComplex.Decoder.card_records` | **Attainment**: recording the syndrome and correcting by a decoder closing `S` is injective, closed, and writes exactly as many records as `S` meets gauge classes |
| `TwoComplex.Decoder.eraser_closed`, `TwoComplex.Decoder.eraser_not_injective` | **The erasing alternative**: the same correction with a one-point record is closed, and erases once `S` meets two gauge classes |

When the memory is reused rather than blank, write A for the memory
states a step starts from and A' for those it lands in.

| Result | Statement |
| :--- | :--- |
| `TwoComplex.card_mul_card_le_card_memory` | **The growth law**: a closed non-erasing step has `\|A'\| ≥ (gauge classes of S) · \|A\|` (`TwoComplex.addRep_injective`) |
| `TwoComplex.reusedMemory_closed` | **The reuse collapse**: a step closed from every memory state tolerates only pure-gauge errors (`TwoComplex.subset_range_of_card_le_one`) |
| `TwoComplex.card_pow_mul_le_card_memory`, `TwoComplex.ticks_mul_log_le` | **The tick law and bound**: over `T` ticks the occupied memory grows by that factor per tick, so a finite memory `M` supports at most `log \|M\| / log (gauge classes of S)` closed non-erasing ticks — once `S` meets two gauge classes, no finite memory sustains closure without erasing |

#### The erasure rate

The **erasure** of a map on a finite set is the log-count it does not
carry to its image (`erasure`, zero on injective maps by
`erasure_eq_zero_of_injOn`). A **reset** reads a cocycle plus an error
from `S`, with a memory state, and writes a cocycle and a memory state
(`TwoComplex.noisyInputs`). No closure is assumed: the floor is the
price of returning to zero syndrome (`Meno/Erasure.lean`).

| Result | Statement |
| :--- | :--- |
| `TwoComplex.log_card_syndrome_add_le` | **The tick law**: `log \|σ S\| + log \|A\| ≤ log \|A'\| + erasure` — each tick grows the occupied memory or erases, by `log \|σ S\|` together (`TwoComplex.card_le_card_noisyInputs`, `TwoComplex.card_image_le`) |
| `TwoComplex.sum_erasure_ge` | **The rate law**: over `T` ticks on a memory `M`, `Σ erasure ≥ T · log \|σ S\| + log \|A₀\| − log \|M\|` — at least `log \|σ S\|` per tick on average |
| `TwoComplex.Decoder.erasure_reset` | **Attainment**: correcting by a decoder and leaving memory untouched erases exactly `log \|σ S\|`; for a decoder closing `S` that is the number of gauge classes `S` meets (`TwoComplex.Decoder.card_records`) |
| `TwoComplex.Decoder.log_card_le_erasure_add_gauge` | **The price, split**: for a closable `S`, `log \|S\| ≤ erasure + log \|gauge\|` — the syndrome part of an error is erased, the rest fits the gauge |

Under a noise law the counts become entropies. A memory law `P` on
cocycles and memory, an independent error law `Q`, and a reset `Φ`
give the input law `I = (P ⊗ Q)` pushed along `((x, m), s) ↦ (x + s, m)`
(`TwoComplex.noisyIn`). The tick's erasure is the conditional entropy
`H(I | Φ)`, which by the chain rule is exactly what `Φ` removes
(`Meno/ErasureGibbs.lean`).

| Result | Statement |
| :--- | :--- |
| `TwoComplex.entropy_input_ge` | **The input bound**: `H(I) ≥ H(P) + H(σ_*Q)` — noise adds at least the syndrome entropy (`TwoComplex.map_syndrome_input`) |
| `TwoComplex.entropy_tick` | **The tick law**: `H(P) + H(σ_*Q) ≤ H(Φ_*I) + H(I \| Φ)` |
| `TwoComplex.sum_condEntropy_ge` | **The rate law**: over `T` ticks, `Σ H(Iₜ \| Φₜ) ≥ T · H(σ_*Q) + H(P₀) − log \|cocycles × M\|` — the average erasure per tick is at least the syndrome entropy, the first term of `TwoComplex.entropy_split` |
| `TwoComplex.Decoder.condEntropy_reset_le` | **Attainment**: a decoder's reset erases at most `H(σ_*Q)` per tick |
| `FinDist.entropy_le_crossEntropy`, `FinDist.condEntropy_nonneg`, `FinDist.entropy_prod`, `FinDist.map_snd_prod`, `FinDist.entropy_le_map_add_map`, `FinDist.sum_mass_comp` | **The library beneath**: the cross-entropy bound against any support-dominating subprobability (from `log t ≤ t − 1`), nonnegative conditional entropy, additivity on products, subadditivity along a separating pair of maps |

### Gravity

There is **one gravity law** (G2): the four-term defect of coupling
two descriptions over a shared base is exactly the log-correlation
of their redundancy profiles (`gravity_defect`), its sign is
exactly the covariance's (`gravityDefect_pos_iff`,
`gravityDefect_neg_iff`), and it vanishes precisely at zero Gibbs
covariance (`gravity_defect_eq_zero_iff`). The priced identity
`SectorAction.complexity_gravity` — coupling saves exactly the base
— is its **zero-covariance chart**: constant redundancy profiles
have zero covariance, and the identity is that instance of the
law. One statement has the counting, entropy,
partition-function, and carrier identities as literal instances:
**counting** is the zero-energy special case, **entropy** the
Gibbs-split corollary, and on the graph carrier the identity holds
priced by the action itself, with pricing and counting numerically
bridged by the same deficit at all three levels, strict wherever
there is anything to price, and the resolutions forming a tower
whose losses are priced in one currency.

#### The covariance gravity law (G2)

| Result | Statement |
| :--- | :--- |
| `SectorAction.lift`, `SectorAction.couple` | The unconditioned constructions: energy pulled back along any surjective map from a finite type — surjectivity carries the zero-energy sector — and the pullback `SGD.Pullback` priced by the base; no fiber hypotheses |
| `fiberCount`, `SectorAction.gibbsCov`, `gibbsCov_self` | The redundancy profile of a description map, and the Gibbs covariance whose diagonal is the standing `gibbsVariance` |
| `lift_complexity`, `couple_complexity` | The priced increments are log Gibbs-mean redundancies: `K(lift f) = K + log⟨fiberCount f⟩`, `K(couple) = K + log⟨fiberCount f · fiberCount g⟩` (pullback fibers are fiber products, `fiberCount_pullback_base`) |
| `gravity_defect` | **The covariance gravity law**: `gravityDefect = log⟨m·m'⟩ − log⟨m⟩ − log⟨m'⟩` — sharing two descriptions over one base saves exactly the base, corrected by the log-correlation of their redundancy profiles; the correction is a fluctuation quantity |
| `gravity_defect_eq_zero_iff` | **The boundary**: the defect vanishes iff `gibbsCov (fiberCount f) (fiberCount g) = 0` — the constant-fiber identity is the zero-covariance chart, not a law of coupling |
| `gibbsCov_double_sum`, `gravityDefect_nonneg_of_comonotone` | **The direction theorem**: `Cov(φ,ψ) = ½ Σ_{d,d'} μ_d μ_{d'} (φ_d − φ_{d'})(ψ_d − ψ_{d'})`, so comonotone redundancy binds — `0 ≤ defect` |
| `gravityDefect_pos_iff`, `gravityDefect_neg_iff` | **The sign law**: with the boundary, the trichotomy is complete — the defect is strictly positive exactly at strictly positive Gibbs covariance of the redundancy profiles, strictly negative exactly at strictly negative; the sign of gravity's correction **is** the sign of the correlation |
| `twoSectorAction`, `twoSectorMap`, `twoSector_gravityDefect_pos` | **The strictness witness**: base `Bool` with energies `0`/`1` and redundancy profile `(1, 2)` on both legs — the defect is `log⟨m²⟩ − 2 log⟨m⟩ > 0`, by strict Gibbs fluctuation of the non-constant profile |
| `twoSectorMapFlip`, `twoSector_gravityDefect_neg`, `exists_gravity_defect_neg` | **The repulsion witness — coupling can repel**: flip one leg's profile (`(2, 1)` against `(1, 2)`) and the covariance collapses to `−μ_f·μ_t < 0` — the defect is strictly negative, anti-aligned redundancy makes the coupled description strictly cheaper than the shared-base account, and the comonotone hypothesis is essential |
| `exists_gravity_defect_ne_zero` | **The impossibility**: there is no correlation-free general coupling — the defect is not identically zero |

#### The gravity theorem and its corollaries

| Result | Statement |
| :--- | :--- |
| `SectorAction.complexity_gravity` | **The gravity theorem**: `K(coupling) + K(base) = K(lift) + K(lift)` (`Meno/InfoRatchet.lean`) |
| `coupling_energyEquiv`, `uniformLift_energyEquiv` | Energy-level decompositions of the constant-fiber constructions: `coupling ≈ base ⊗ (free ⊗ free)`, `lift ≈ base ⊗ free` — read through `SectorAction.EnergyEquiv` and `complexity_congr` |
| `SectorAction.prod`, `partFn_prod`, `complexity_prod` | Independent composition: sectors pair, energies add, the partition function multiplies, and complexity adds — `K(A ⊗ B) = K(A) + K(B)` |
| `partFn_gravity` | The partition-function form — the exponential of the complexity form |
| `counting_gravity` | **Counting is the zero-energy corollary**: `log \|X ×_D Y\| + log \|D\| = log \|X\| + log \|Y\|` for uniform-fiber maps into a finite shared base — the gravity theorem instantiated at `uniformAction D` |
| `uniformAction` | A finite type as a sector lattice with zero energy — `Z = \|A\|`, `K = log \|A\|` (`uniformAction_partFn`, `uniformAction_complexity`, `Meno/UniformAction.lean`) |

#### Gravity priced on the carrier

The residue action is *derived*, not reconstructed, and descriptions
and pairs are actions too (`Meno/InfoRatchet.lean`,
`Meno/ResolutionCount.lean`).

| Result | Statement |
| :--- | :--- |
| `SectorAction.coarseGrain`, `residueAction` | The residue action is the coarse-graining of the harmonic action at the quotient map |
| `residueWeight`, `residueMass_eq_residueWeight_div` | Unnormalized coset weights `W ξ = ∑_{κ mod q = ξ} exp(−E_harm κ)`, with `residueMass = W/Z` |
| `residueAction_E_freeEnergy` | Energy is the effective free-energy difference `F ξ − F 0` with `F = −log W` |
| `classPartFn_eq_residueWeight_mul`, `classComplexity_residue_split` | The harmonic partition function factorizes, `Z = W 0 · Z_residue`, with the complexity decomposition |
| `SectorAction.uniformLift`, `SectorAction.coupling` | The priced uniform lift and priced shared-base coupling |
| `uniformLift_gibbsDist`, `coupling_gibbsDist` | Their Gibbs laws are exactly the `FinDist` constructions |
| `descriptionAction`, `pairAction` | The carrier instances (`descriptionAction_gibbsDist`, `pairAction_gibbsDist`), both coupling marginals the description distribution (`pairDist_fst`, `pairDist_snd`), moments transported untouched (`descriptionAction_gibbsExpect_E`, `pairAction_gibbsVariance_E`) |
| `carrier_gravity_partFn`, `carrier_gravity_action` | Gravity on the carrier, priced: `Z(pair)·Z(residue) = Z(description)²` and `K(pair) + K(residue) = 2·K(description)` |
| `SectorAction.entropy_gravity`, `carrier_gravity_entropy` | The entropy form `H(pair) + H(residue) = 2·H(description)` is a corollary of the priced calculus — the four Gibbs entropy splits, complexity gravity, and the expectation transports — instantiated at the residue action |
| `carrier_gravity_complexity` | The counting identity on the carrier — `counting_gravity` instantiated at the compression, with the same fiber arguments as the entropy form above |
| `carrier_gravity_deficits_cancel` | The uniform-entropy deficits at all three levels are the same `Δ` and cancel across the identity — why pricing and counting are numerically one face on the carrier |

#### The bridge and its strictness

| Result | Statement |
| :--- | :--- |
| `FinDist.defect` | The uniform entropy defect `Δ(P) = log\|X\| − H(P)` — nonnegative by maximum entropy, zero exactly at uniform, preserved by lifting and coupling |
| `uniformComplexity_residue_bridge`, `uniformComplexity_description_bridge`, `uniformComplexity_pair_bridge` | `K_uniform = K(action) + ⟨E⟩ + Δ` at all three levels **with the same deficit**, through the Gibbs entropy split `H = K + ⟨E⟩` (`SectorAction.entropy_gibbs`) |
| `residueAction_E_eq_zero_iff`, `residueAction_E_pos_iff` | Energy vanishes exactly at the zero class and is strictly positive exactly off it |
| `residueMass_lt_residueMass_zero` | The zero class is strictly modal — through the single Gaussian Fourier engine of Siegel–Poisson (`hasSum_gaussFourier_periodization`, `periodization_lt_periodization_zero`, `Meno/SiegelPoisson.lean`) |
| `uniformComplexity_residue_bridge_pos` | On every graph with cycles at every resolution `1 < q`, all three bridge terms are strictly positive — subsuming `residueDist_ne_uniform` and `residueDefect_pos` |
| `uniformComplexity_description_bridge_pos`, `uniformComplexity_pair_bridge_pos` | The strictness reaches the description and pair bridges |
| `theta_residue_bridge_pos`, `theta_residueDefect_pos` | Concretely at the theta graph with `q = 2` |

#### The resolution tower

| Result | Statement |
| :--- | :--- |
| `coarseGrain_id`, `coarseGrain_comp` | Coarse-graining has identity and composition laws |
| `h1TowerMap`, `h1TowerMap_comp` | For `q ∣ q'` the finer reduction maps canonically onto the coarser — identity, composition, and surjectivity laws |
| `residueWeight_tower`, `residueMass_tower`, `residueDist_tower` | Residue weights, masses, and the Gibbs law push forward |
| `residueAction_tower`, `residueDist_tower_trans`, `residueAction_tower_trans` | The coarse residue action **is** the coarse-graining of the finer one; distributions and actions compose across the tower |
| `theta_residueAction_tower`, `theta_towerMap_triangle` | Concretely at theta, `4 → 2`, with the commuting triangle `8 → 4 → 2` |
| `classPartFn_tower` | The partition-function factorization is transitive |
| `card_h1TowerMap_fiber`, `sectionCost_h1TowerMap` | **Resolution loss is priced**: one step `q' = c·q` merges `c^{b₁}` classes per coarse class; reversing it costs `b₁·log c` per sector |
| `residue_tower_entropy_chain`, `residue_tower_condEntropy_eq` | Under the Gibbs law the loss is the conditional entropy of the tower map — the difference of the two `K + ⟨E⟩` decompositions |
| `residue_tower_condEntropy_eq_defect` | **The two prices are one currency**: `H(q'\|q) = b₁·log c − (Δ(q') − Δ(q))` — via the generic Gibbs inequality and the constant-fiber bounds (`FinDist.condEntropy_le_log`) |
| `residue_tower_price_strict`, `theta_tower_price` | Strict for any genuine refinement — `0 < H(q'\|q) < b₁·log c` and `Δ(q) < Δ(q')`; on theta at `4 → 2`: fibers of `4`, cost `2·log 2` |
| `FinDist.condEntropy_comp`, `residue_tower_condEntropy_trans` | Conditional entropies add along the tower by the unconditional chain rule: `H(q″\|q) = H(q″\|q′) + H(q′\|q)` |
| `sectionCost_h1TowerMap_trans`, `residue_tower_price_trans` | Section costs add; the deficit increments telescope |
| `theta_tower_price_triangle` | The full triangle consumed on theta: `H(8\|2) = H(8\|4) + H(4\|2) = 2·log 4 − (Δ(8) − Δ(2))` |
| `h1ReductionCRT`, `card_h1Reduction_mul_gcd` | **CRT on the tower** (G3, `Meno/TowerGravity.lean`): the `lcm` reduction **is** the fiber product of the two reductions over their common coarsening — the finer resolution is the coupling of the coarser ones; the counting identity is `Nat.gcd_mul_lcm` raised to `b₁` |
| `residueWeight_zero_eq_classScaledPartFn`, `harmonicEnergy_zsmul` | **The key lemma** (G3): the modal coset weight is the scaled partition function — `residueWeight q 0 = classScaledPartFn (q²)`; the fiber of zero is `q·H¹`, enumerated from the carrier by multiplication by `q`, with quadratic energy |
| `residue_gravity_crossRatio` | **The cross-ratio law** (G3): the four-resolution gravity defect on the tower is `(log Z(q²) + log Z(q'²)) − (log Z(gcd²) + log Z(lcm²))` — a cross-ratio of scaled partition functions |
| `residue_gravity_dvd` | **The boundary** (G3): along a divisibility chain the defect vanishes identically — gravity is exact along chains; off them it can strictly fail (`cycle3_crossRatio_neg`) |
| `cycle3_classScaledPartFn`, `cycle3_crossRatio_neg` | **The strictness** (G3): on `C₃` at `(2, 3)` the defect is strictly negative — `Z(1/3)·Z(12) > Z(4/3)·Z(3)` by first-mode lower bounds against geometric tails — **at the witness, incomparable resolutions couple supermodularly** |
| `exists_incomparable_residue_gravity_neg` | **The impossibility** (G3): there is no resolution-independent gravity on the tower — an incomparable pair of resolutions, neither dividing the other, whose four-resolution defect is strictly negative. Exactness is a fact about the divisibility order (`residue_gravity_dvd`), not about coupling; at the witness the coupling is supermodular — the opposite sign from G2's comonotone direction |
| `residue_tower_price_id`, `sectionCost_h1TowerMap_id` | The identity step has zero price and zero cost |

#### The relative-entropy engine

One definition is behind every such bound, and its admissibility
condition is part of the statement.

| Result | Statement |
| :--- | :--- |
| `FinDist.relativeEntropy`, `FinDist.FullSupport` | The reference's full support is a *required argument* — the mathematically invalid expression is unstatable |
| `defect_eq_relativeEntropy`, `relativeEntropy_uniformLift_map` | Nonnegative, strict for distinct distributions, zero exactly at equality; the maximum-entropy defect is its uniform special case, the conditional-entropy gap its fiber-uniformization case |
| `relativeEntropy_map_le`, `residueDefect_mono` | **Data processing**: pushforward along a surjection can only lose relative entropy — the tower deficit is monotone, the Fourier modal argument needed only for strictness |
| `entropy_eq_map_add_condEntropy`, `condEntropy_id`, `condEntropy_comp` | The entropy chain rule is one unconditional engine; its conditional identity and composition laws are corollaries |
| `theta_priced_faces` | One theorem carries the whole priced package on one explicit graph at `q = 2`: partition-function gravity, complexity gravity, priced time, the complete residue, description, and pair bridge packages, and all three strict energy variances |

### Uncertainty

The Gibbs state's fluctuations are the model's uncertainty.
Fluctuation–dissipation is stated once
for every bundled lattice action, and temperature is an operation on
the carrier bundle (`Meno/Fluctuation.lean`, `Meno/LatticeAction.lean`).

| Result | Statement |
| :--- | :--- |
| `gibbsVariance_nonneg`, `gibbsVariance_pos` | The variance of any observable against the Boltzmann weights is nonnegative, and strictly positive as soon as the observable misses its own mean somewhere (`Meno/SectorAction.lean`) |
| `summable_harmonicEnergy_gibbs`, `summable_harmonicEnergy_sq_gibbs` | Both harmonic-energy moments are summable — a polynomial-times-Gaussian bound against the half-energy Boltzmann weight |
| `classSectorAction_gibbsVariance_energy_nonneg`, `classSectorAction_gibbsVariance_energy_pos` | The carrier's energy variance is **unconditionally** nonnegative and **strictly positive** on any graph with cycles (`Meno/BasisIndependence.lean`) |
| `residueAction_gibbsVariance_E_pos` | The same strictness at every finite resolution — residue, description, and pair actions, with its transports |
| `hasDerivAt_meanEnergy_eq_neg_gibbsVariance`, `meanEnergy_strictAntiOn` | **Fluctuation–dissipation**: `d⟨E⟩/dβ = −Var_β(E)` — `Z′ = −M₁`, `M₁′ = −M₂`, dominated at half temperature — with strict dissipation from any nonzero-energy sector (`Meno/Fluctuation.lean`) |
| `QuadLatticeAction.scale` | Temperature as an operation on the carrier bundle: identity, multiplicativity, equivalence transport, chart compatibility (`scale_one`, `scale_scale`, `Equiv.scale`, `scale_chartAction`), with the `β = 1` recovery of the unscaled partition function and mean energy (`scaledPartFn_one`, `meanEnergy_one`) |
| `QuadLatticeAction.hasDerivAt_meanEnergy_eq_neg_gibbsVariance`, `QuadLatticeAction.meanEnergy_strictAntiOn` | Stated **once for every bundled lattice action**, basis-free moments computing through every chart |
| `classQuadActionβ`, `hasDerivAt_classMeanEnergy_eq_neg_gibbsVariance`, `classMeanEnergy_strictAntiOn` | The intrinsic carrier is a direct specialization (`classQuadActionβ := classQuadAction.scale`, `β = 1` recovery proved once on the bundle, scaled moments invariant under `≃q`): `d⟨E⟩/dβ = −Var` holds intrinsically, and on any graph with cycles the Gibbs mean energy strictly falls |
| `theta_hasDerivAt_classMeanEnergy`, `theta_classMeanEnergy_strictAntiOn` | Both consumed on the genuinely non-diagonal theta carrier |
| `unitQuadAction`, `hasDerivAt_quadraticMeanEnergy_eq_neg_gibbsVariance`, `quadraticMeanEnergy_strictAntiOn`, `quadraticObj_gibbsVariance_pos` | The canonical scalar family is the rank-one chart of the same engine, its public theorems derived from it (`Meno/Duality.lean`) |
| `M2_sq_lt_Z_mul_M4` | An independent Cauchy–Schwarz corroboration of the moment engine: `M₂² < Z·M₄` |

### The currency (G9)

One functional prices the corrections. The cumulant functional of
the Gibbs law, `cgf φ = log ⟨e^φ⟩` (`Meno/SectorAction.lean`,
beside the moments), satisfies the exact law: its gap over the
Gibbs mean is a relative entropy — of the Gibbs law against its own
tilt by the observable — so the Jensen bound and its constancy
boundary are corollaries of the relative-entropy engine. Gravity's
coupling defect, time's Jensen gap, temperature's scaled
complexity, and the tower's cross-ratio are each a difference of
`cgf` evaluations, on the two observables the model owns:
redundancy and energy.

| Result | Statement |
| :--- | :--- |
| `SectorAction.cgf` | **The currency**: `cgf φ = log ⟨e^φ⟩` — unconditioned, like `partFn` and `gibbsExpect`; each law carries its own summability, automatic on a finite sector type |
| `FinDist.tilt`, `tilt_norm_pos`, `FullSupport.tilt` | **The tilted distribution**: reweight by `exp (φ x)` — normalizable with no support hypothesis (total mass one forces a positive mass, `exists_mass_pos`), full-support-preserving |
| `cgf_sub_gibbsExpect_eq_relativeEntropy` | **The KL identity** (the exact law, `Meno/InfoRatchet.lean`): `cgf φ − ⟨φ⟩` is the relative entropy of the Gibbs law against its own tilt by the observable |
| `gibbsExpect_le_cgf`, `cgf_sub_gibbsExpect_eq_zero_iff` | The Gibbs–Jensen bound and its boundary (the observable is constant), both corollaries of the relative-entropy engine (`relativeEntropy_nonneg`, `relativeEntropy_eq_zero_iff`) |
| `cgf_bilinear_eq_zero_iff` | **The bilinear boundary**: the additivity defect on a pair vanishes iff the exponentiated observables are Gibbs-uncorrelated |
| `lift_complexity_eq_cgf` | **The time recognition**: the lift's priced increment is `cgf` of the log-redundancy — `lift_complexity` in cumulant form |
| `gravityDefect_eq_cgf` | **The gravity recognition**: the defect is the additivity defect of `cgf` at the two log-redundancies — `gravity_defect` in cumulant form |
| `log_classScaledPartFn_eq_cgf` | **The temperature recognition** (`Meno/BasisIndependence.lean`): the log β-scaled partition function is the harmonic complexity plus `cgf` of the temperature-shift observable — `⟨e^{(1−β)E}⟩ = Z(β)/Z` on the intrinsic carrier |
| `residue_gravity_crossRatio_cgf` | **The tower recognition** (`Meno/TowerGravity.lean`): the four class complexities cancel — the tower defect is the four-term `cgf` combination of energy observables |
| `twoSector_cgf_gap_pos`, `twoSector_cgf_bilinear_pos` | **The strictness** at the two-sector witness: the Jensen gap and the additivity defect are strictly positive |
| `cgf_not_additive` | **The impossibility**: there is no linear currency — the cumulant functional is not additive in the observable, witnessed by the two-sector data |
| `lift_complexity_ge_gibbs_log_rate`, `lift_complexity_sub_eq_iff_fiberCount_const`, `gravity_defect_eq_zero_iff` | G5's Jensen bound with its boundary, and G2's boundary, are instances of the KL identity and the bilinear boundary |

### Geometry

The systole face (G1): for every finite graph, every class, and every
integral cycle, **pairing squared is bounded by harmonic energy times
chain norm** — and the bound is the dual-norm characterization of the
harmonic representative, sharp exactly on its scalar multiples. The
impossibility anchor is the standing `MatterSector.not_gradient`: the
class whose mass the inequality bounds admits no global potential.
Every symmetric simplicial complex's fundamental groupoid carries a
Lawvere-subadditive geodesic length, and on the `n`-cycle the
combinatorial and harmonic masses meet — the equality case of
the systole inequality, through the walk-length bridge.

| Result | Statement |
| :--- | :--- |
| `pairing_sq_le_energy_mul_normSq` | **The systole inequality** (`Meno/Systole.lean`): `⟨c, κ⟩² ≤ E(κ) · ‖c‖²` for every graph, class, and integral cycle — the attained realizer (`realizer_dotProduct_castCycle`) meets Cauchy–Schwarz |
| `MatterSector.mass_systole` | **The mass–systole bound**: `1/‖c‖² ≤ mass` for every cycle pairing nontrivially with matter — the integer pairing squared is at least one |
| `dualNorm_combination_le`, `dualNorm_combination_eq_iff` | **Dual-norm attainment**: `⟨z, κ⟩²/‖z‖² ≤ E(κ)` for every real cycle combination `z ≠ 0`, with equality iff `z` is parallel to the harmonic representative `periodRep` — whose coefficients are `(gramOf c)⁻¹ *ᵥ k` (`basisGramData_gram`, `harmonicEnergy_eq_periodRep_normSq`) |
| `theta_pairing_normSq_ge_four`, `theta_mass_gt_systole` | **The strictness** at the theta graph: every cycle pairing nontrivially with `thetaMatter` has chain norm at least `4` (chain Gram `!![4, 2; 2, 4]`, coordinates via `castCycle_normSq_eq_repr_quadForm`), so the systole bound `1/4` is strictly below the mass `1/3` |
| `cycleMatter`, `cycleMatter_mass`, `cycleMatter_pairing`, `cycleFullCycle_normSq` | Matter on `C_n`: the winding-one class — mass `1/n`, pairing `1` on the full cycle, chain norm `n` |
| `cycle_systole_equality` | **The equality case**: on `C_n` with the full cycle the systole inequality is equality — `1 = (1/n) · n` |
| `simplicialGeodesic` | The geodesic length instance (`Meno/Groupoid.lean`) |
| `geodesic_harmonic_duality` | `n · (1/n) = 1` — **the systole equality instance**: geodesic length is the chain norm of the full cycle (`cycleGeodesic_canonical`), the walk-layer energy is the intrinsic mass, and `cycle_systole_equality` closes the circle |
| `cycleCanonicalObj`, `cycleCanonicalObj_partFn_eq_partitionFn` | The canonical cycle groupoid object — winding classes of the fundamental groupoid — with partition function recovering the walk model's `partitionFn`, no extra hypotheses |
| `GroupoidObj.toLoopKernelObj`, `cycleLoopKernel` | Every grounded groupoid object **is** a spine loop kernel — all five data fields transfer verbatim; the cycle instance |
| `cycleSectorPresentation`, `cycleLoopKernel_partFn_eq_partitionFn` | Winding coordinates present the cycle kernel as the rank-one quadratic action `!![1/n]`; its partition function transits the spine to `partitionFn n` — every step a spine theorem |
| `cycleSectorPresentation_partFn_eq_gramData` | Two origins, one analytic object: the groupoid presentation and the Hodge harmonic Gram data produce the same Gram matrix |
| `cycleCanonicalObj_T_duality` | Cycle groupoid T-duality as a corollary of `partitionFn_T_duality_via_spine` — no winding hypothesis, no dual-object construction |
| `cycleLoopKernel_dualVia_partFn` | The categorical dual consumed concretely: `Z(dualVia) = √((1/n)/π)·Z(C_n)` |

______________________________________________________________________

## The dichotomy

The completion object (G7): **one six-way equivalence at the top
of the tree** (`Meno/Completion.lean`) — cycles, matter, spectrum,
fluctuation, deficit, and the arrow, pairwise equivalent, so **any
one phenomenon certifies all the others**. The forward directions
require a strict engine for each of the five phenomena; the
reverse directions are matter's converse and four vacuum collapses
at `b₁ = 0` — deleting any consumed engine, or anything
load-bearing beneath it, breaks the file. **The universe of the
model is interesting exactly when it is globally unsatisfiable**:
each of the five phenomena occurs precisely where the graph
carries a constraint system that is locally consistent everywhere
and globally unsatisfiable — a nonzero class, `0 < b₁`.

| Result | Statement |
| :--- | :--- |
| `meno_tfae` | **The completion** (G7): six statements, pairwise equivalent — `0 < b₁`, matter exists, the spectrum strictly exceeds the vacuum, the harmonic energy genuinely fluctuates, every resolution `1 < q` carries a strict information deficit, every genuine refinement step of the tower has strictly positive section cost. Any single phenomenon certifies the rest: observe fluctuation alone, and matter must exist |
| `meno_dichotomy` | **The dichotomy** (the conjunction chart of `meno_tfae`): `0 < b₁` **iff** the five phenomena's conjunction |
| `exists_matter` | **The matter conjunct**: `0 < b₁` forces a nonzero `H¹` class |
| `one_lt_classPartFn` | **The spectrum conjunct** (`Meno/Binding.lean`): with cycles, `1 < classPartFn` — the vacuum contributes `exp(−0) = 1` and a matter sector adds its own Boltzmann weight to the same convergent sum (`summable_classWeight`) |
| `classSectorAction_gibbsVariance_energy_pos` | **The fluctuation conjunct**: the intrinsic carrier's energy variance is strictly positive on any graph with cycles |
| `residueDefect_pos` | **The deficit conjunct**: with cycles, at every resolution `1 < q` the Gibbs residue law sits strictly below maximal ignorance |
| `sectionCost_h1TowerMap` | **The arrow conjunct's engine**: reversing one resolution step costs `b₁·log c` per coarse sector — with cycles, strictly positive at any genuine refinement |
| `classPartFn_eq_one_of_b1_eq_zero`, `classSectorAction_gibbsVariance_energy_eq_zero_of_b1_eq_zero`, `residueDefect_eq_zero_of_b1_eq_zero`, `sectionCost_h1TowerMap_eq_zero_of_b1_eq_zero` | **The vacuum collapses** (the reverse engines): at `b₁ = 0` the spectrum is exactly the vacuum (`Z = 1`), the energy variance is exactly zero, every resolution's deficit is exactly zero, and every tower step is exactly free — each through the vacuum keystone `h1Class_eq_zero_of_b1_eq_zero` (every class vanishes) |
| `MatterSector.b1_pos` | **Matter's converse** (`Meno/Matter.lean`, the converse of `exists_matter`): a matter sector exists only where the graph has cycles — at `b₁ = 0` the keystone coordinates land in `Fin 0 → ℤ` and every class is zero; the engine beneath the vacuum keystone |

The repository invariants remain machine-assisted by
`scripts/audit.py` (README citations resolve; the
architecture listing matches the tree; every declaration is
reachable from the publicly claimed results or enumerated with its
retention predicate). Audit chronology lives in the repository log.

______________________________________________________________________

## Architecture

```
Meno/
├── SectorAction.lean          Analytic primitive: sectors, Boltzmann weights, partFn, complexity, the cumulant functional (G9)
├── QuadraticAction.lean       kᵀQk actions; scalar & diagonal Siegel–Poisson duality
├── SiegelPoisson.lean         Full-generality (non-diagonal) Siegel–Poisson via Poisson summation
├── Fluctuation.lean           Fluctuation–dissipation at every rank: β-scaling, d⟨E⟩/dβ = −Var(E), strict dissipation
├── LatticeAction.lean         The carrier bundle: real-extension positivity, charts, intrinsic dual & duality
├── LoopKernel.lean            Categorical presentation: End(base) as sector lattice
├── SectorPresentation.lean    MulEquiv coordinates; duality transport
├── Geodesic.lean              Lawvere-subadditive length class
├── HarmonicForm.lean          HarmonicGramData; variational builder; binding algebra
├── IncidenceGraph.lean        The graph substrate: ∂, grad, Stokes (any ring); walks; components; gauge; H₁; b₁
├── GraphHomology.lean         Pure graph homology: every basis's derived data; keystones; Euler; the H₁ ≃ Dual H¹ pairing
├── ThetaGraph.lean            The theta graph: incidence data and raw integral cycle facts
├── GraphInstances.lean        Cycle, theta, genuine wedge: connectivity, Euler b₁, and the concrete lattice bases
├── PeriodHarmonic.lean        Least-norm-at-prescribed-periods machinery; cycle & wedge Gram forms
├── HarmonicClass.lean         Priced Gram data of a basis; intrinsic harmonic energy on H¹; variational identity
├── BasisIndependence.lean     Bases unimodularly related; partFn is the graph's; classQuadAction; H₁↔H¹ duality
├── WedgePresentation.lean     Wedge matter; hand-built bases unimodularly related to the fundamental one
├── Matter.lean                MatterSector = nonzero H¹ class; mass, positivity, trapped paradox
├── Binding.lean               2-complexes; the induced map; binding kills matter; exact spectral decomposition
├── ThetaBinding.lean          Binding at the theta graph: kill, rank drop `2 → 1`, removed weight
├── Systole.lean               The systole inequality (G1): Cauchy–Schwarz law, dual-norm attainment, mass–systole, C_n equality
├── BindingSign.lean           The binding sign criterion (G6): rank-two closed form, intrinsic binding energy, attraction iff overlap, the rank-three screening impossibility
├── TowerGravity.lean          Arithmetic gravity on the tower (G3): CRT, the key lemma, the cross-ratio law, chain exactness, C₃ strictness
├── Basic.lean                 The pullback substrate: fibers, the shared-base pullback, sigma-fiber and marginal equivalences
├── UniformAction.lean         The uniform (zero-energy) sector action; pullback finiteness
├── InfoRatchet.lean           Fiber information; the coding theorem; the gravity theorem and its counting corollary; finite distributions; the currency's KL identity (G9)
├── ResolutionCount.lean       K1–K3 at every resolution; gauge count; section cost; the Gibbs residue distribution
├── Symmetry.lean              Graph automorphisms; the rotation; the symmetry no-go and the equivariant-section law (G4)
├── SymmetricChoice.lean       G4 in general: the equivariant-section law for any group, the entropy price of symmetric choice, the mix-or-choose ledger, its boundary and ceiling; the cycle's price exactly
├── Closure.lean               Correction (G10) — closed steps: the descent law for noisy linear steps, the induced class map, composition; automorphisms descend; single-edge error on C_n does not
├── Decoding.lean              Correction (G10) — syndromes and decoders on 2-complexes; the exact distance law; the bare cycle corrects nothing; the C₃ × P₃ cylinder has distance three
├── DecodingCost.lean          Correction (G10) — the price: decoder-free closure, the capacity law and its saturation boundary, the K2 gauge term
├── DecodingGibbs.lean         Correction (G10) — fully supported noise: the error-entropy split, the gauge bound, ML optimality, the closed-support boundary, the logical dichotomy
├── Record.lean                Correction (G10) — non-erasing correction: the record bound, hidden versus visible memory, the syndrome recorder attains it; reused memory grows per tick and runs out
├── Erasure.lean               Correction (G10) — the rate a reset pays: the tick law, the rate law, attainment by a decoder, the price split into erasure and gauge
├── ErasureGibbs.lean          Correction (G10) — the erasure rate under a noise law: the input bound, the tick law, the rate law at the syndrome entropy, attainment by a decoder
├── Diagonal.lean              Self-reference (G8): the diagonal no-self-enumeration; the priced shortfall, its split law, its empty-carrier boundary
├── Simplicial.lean            Walk/homotopy/Hodge model (independent corroborating route)
├── Groupoid.lean              Fundamental groupoid; geodesic instance; the cycle bridge to the spine
├── CycleHarmonic.lean         Flagship bridge: walk route ≡ period route; T-duality on C_n
├── ThetaHarmonic.lean         The theta graph: non-diagonal Gram derived from topology
├── Hodge.lean                 Graph partition functions (identified with the spine)
├── Duality.lean               The scalar quadratic family and Gibbs wrappers (identified with the spine)
├── Zeta.lean                  Riemann functional equation through the spine's theta identification
├── LatticeZeta.lean           The lattice zeta: scaled Siegel–Poisson as an FE pair, the completed zeta, its Dirichlet expansion, the graph zeta's H¹ ↔ H₁ functional equation
├── ZetaZero.lean              The Newton certificate; Epstein zetas of binary forms: coercivity, derivatives, shell tails, the cutoff split, the zero criterion
├── ZetaZeroEngine.lean        Pure-ℕ interval arithmetic at a parametric unit: exp, log, cos/sin with quadrant reduction; the sweep and its soundness
├── ZetaZeroSweep.lean         The kernel-checked sweep for 3x² − 2xy + 2y² at U = 2⁶⁴
├── ZetaZeroCert.lean          The certificate bridge; the Davenport–Heilbronn zero of Z_F
├── GraphZetaZero.lean         θ(1,1,2): its zeta is Γ(s)·5^s·Z_F(s); a zero past the line of absolute convergence
└── Completion.lean            The completion object (G7): the six-way equivalence — cycles, matter, spectrum, fluctuation, deficit, arrow — with the dichotomy as its conjunction chart
```

The legacy layer (`Meno/Simplicial.lean`–`Meno/Zeta.lean`) is
a second, independent derivation of the spine's first objects, with
the identifications proved (`cyclePeriodData_energy_eq`,
`quadraticPartFn_eq_scalarPartFn`, `graphPartitionFn_eq_spine`,
`GroupoidObj.gibbsMass_eq_sector`, …). Two derivations, one object.

______________________________________________________________________

## Scope of the physical vocabulary

The words "gravity", "matter", "time", "uncertainty" name formal
analogues inside a finite, discrete model: gravity is the covariance
law of coupling over a shared base, matter is nontrivial cohomology
with variational mass, time's arrow is the counted cost of reversing
compression, and uncertainty is Gibbs fluctuation with its response
identity. The correction face's "memory", "record" and "erasure" are
likewise counts and entropies of finite maps: erasure is the log-count
a map does not carry to its image, or its conditional entropy under a
law, not heat. The stake's denials are internal in the same way: the
unrepresentable bit, the non-enumerable predicate space, and the
unprivileged basis are theorems of the model, not claims about
physical law. The project's claim is that these analogues are *theorems of
one structure* — the sector lattice with its action — not that the
physical world has been derived. Where a desired statement failed,
the counterexample is kept as a theorem
(`exists_dualityFlow_eq_zero_not_selfDual`).

______________________________________________________________________

## Build

Run the flake checks and build the full library with Lean warnings treated as errors.

```bash
nix develop -c nu tasks.nu check
```

## Stored analysis

`tasks.nu` pins droste independently of the Lean library. The snapshot and
project commands install that pin, build both projects, and use the shared
Perkeep math service at `localhost:3180`.

```nu
nu tasks.nu snapshot
nu tasks.nu project edges
nu tasks.nu project idioms
nu tasks.nu project generality
```

`snapshot` exports `Meno` and its dependency closure, uploads the blobs, and
updates `~/.local/state/perkeep-math/anchors/meno` (under `$XDG_STATE_HOME`
when set). `project` returns a stored run reference, reusing the result for
that snapshot and projector when available. To analyse a changed build,
run `snapshot` first. Temporary export streams are removed after use;
snapshots and analysis results live in the global store.
