# Topology, Matter, Systole Geometry, and Binding

This guide covers intrinsic cycle homology `H₁(G; ℤ)` and cohomology `H¹(G; ℤ)` on finite multigraphs, chart-invariant harmonic matter sectors and the sharp systole inequality, 2-complex spectral deletion, and the rank-two binding sign criterion contrasted with rank-three screening.

## Intrinsic Graph Homology, Matter, and the Systole Inequality

<!-- finding:topology_matter_and_geometry -->

Every finite multigraph carries an intrinsic cycle lattice `H₁(G; ℤ)` of rank
`b₁ = |E| − |V| + c` whose bases are unimodularly related, making harmonic
energies, masses, and partition functions chart-invariant. Nonzero classes of
`H¹(G; ℤ)` are locally consistent, globally unsatisfiable matter sectors whose
variational mass obeys the sharp systole inequality `⟨c, κ⟩² ≤ E(κ) ‖c‖²` (with
equality on `C_n` and strict excess on the theta graph).

<!-- /finding -->

The graph substrate [`Meno/IncidenceGraph.lean`](../Meno/IncidenceGraph.lean) defines finite directed multigraphs, boundary/gradient operators over any commutative ring, walks, components, and gauge (`finrank_gauge`). On top of it:

- **Intrinsic homology and basis independence ([`Meno/GraphHomology.lean`](../Meno/GraphHomology.lean), [`Meno/BasisIndependence.lean`](../Meno/BasisIndependence.lean)).** [`IncidenceGraph.cycleBasis`](../Meno/GraphHomology.lean#L882 "lean:Meno.IncidenceGraph.cycleBasis") equips every finite graph with a `ℤ`-basis of `H₁(G; ℤ)` of rank [`IncidenceGraph.b1_eq`](../Meno/GraphHomology.lean#L941-L943 "lean:Meno.IncidenceGraph.b1_eq") (`b₁ = |E| − |V| + c`), yielding `H¹(G; ℤ) ≃ ℤ^{b₁}` (`h1QuotEquiv`). Any two bases are unimodularly related ([`IncidenceGraph.exists_unimodular_relating`](../Meno/BasisIndependence.lean#L51-L54 "lean:Meno.IncidenceGraph.exists_unimodular_relating")), so `harmonicEnergy`, masses, and `partFn` are strictly basis-independent (`basisGramData_partFn`, `MatterSector.mass_chart`).
- **Matter sectors ([`Meno/Matter.lean`](../Meno/Matter.lean)).** A `MatterSector G` is a nonzero class in `H¹(G; ℤ)`: every realizing cochain fails to be a gradient ([`MatterSector.not_gradient`](../Meno/Matter.lean#L90-L92 "lean:Meno.MatterSector.not_gradient")), its variational mass is strictly positive ([`MatterSector.mass_pos`](../Meno/Matter.lean#L56 "lean:Meno.MatterSector.mass_pos")) and attained (`MatterSector.mass_isLeast`), and opposite classes annihilate with full rest mass (`annihilation`).
- **Systole inequality ([`Meno/Systole.lean`](../Meno/Systole.lean)).** For every graph, class `κ`, and integral cycle `c`, [`pairing_sq_le_energy_mul_normSq`](../Meno/Systole.lean#L174-L180 "lean:Meno.IncidenceGraph.pairing_sq_le_energy_mul_normSq") proves `⟨c, κ⟩² ≤ E(κ) ‖c‖²`, giving the mass–systole lower bound `1 / ‖c‖² ≤ mass` ([`MatterSector.mass_systole`](../Meno/Systole.lean#L307-L311 "lean:Meno.MatterSector.mass_systole")) with sharp dual-norm attainment characterized by [`dualNorm_combination_eq_iff`](../Meno/Systole.lean#L231-L241 "lean:Meno.IncidenceGraph.dualNorm_combination_eq_iff"). Equality holds on `C_n` ([`cycle_systole_equality`](../Meno/Systole.lean#L449-L456 "lean:Meno.cycle_systole_equality"), matched by the corroborating groupoid/walk layer in `Meno/Groupoid.lean` and `Meno/CycleHarmonic.lean`), whereas the theta graph strictly exceeds the systole (`1/3 > 1/4`, [`theta_mass_gt_systole`](../Meno/ThetaHarmonic.lean#L723 "lean:Meno.theta_mass_gt_systole")). Variational harmonic energy attainment, matter positivity, and the systole inequality are independently verified via [`Headline.graph_harmonic_energy_and_systole`](../comparator/Solution.lean#L51-L62 "lean:Headline.graph_harmonic_energy_and_systole").

## 2-Complex Binding and the Rank-Two Sign Criterion

<!-- finding:binding_and_sign -->

Attaching 2-cells along integral cycles kills every matter sector with nonzero
face period, drops the partition function strictly, and partitions the spectrum
into survivors and casualties. At `b₁ = 2`, the intrinsic binding energy of two
basis sectors is positive iff their cycles overlap with consistent orientation
(strictly attractive on the theta graph, zero on a wedge), whereas at `b₁ = 3`
the doubled triangle exhibits screening (`⟨c₀, c₁⟩ > 0` with repulsive binding).

<!-- /finding -->

Attaching 2-cells along integral cycles (`TwoComplex` in [`Meno/Binding.lean`](../Meno/Binding.lean)) constrains cochains to annihilate attached faces:

- **Spectral deletion.** Restriction `H¹(X) → H¹(G)` is injective ([`TwoComplex.restrict_injective`](../Meno/Binding.lean#L151 "lean:Meno.TwoComplex.restrict_injective")), any sector with nonzero face period has no preimage ([`TwoComplex.binding_kills_matter`](../Meno/Binding.lean#L197-L199 "lean:Meno.TwoComplex.binding_kills_matter")), surviving sectors retain their exact mass (`TwoComplex.energy_isLeast`), the partition function strictly drops ([`TwoComplex.attach_partFn_lt`](../Meno/Binding.lean#L540-L542 "lean:Meno.TwoComplex.attach_partFn_lt")), and the spectrum partitions into survivors and killed states ([`TwoComplex.partFn_add_killed`](../Meno/Binding.lean#L492-L495 "lean:Meno.TwoComplex.partFn_add_killed")). Concrete theta-graph calculations live in [`Meno/ThetaBinding.lean`](../Meno/ThetaBinding.lean).
- **Binding sign law ([`Meno/BindingSign.lean`](../Meno/BindingSign.lean)).** On any graph with `b₁ = 2`, the inverse chain Gram yields the closed form `bindingEnergy = 2 ⟨c₁, c₂⟩ / det` (`ofCycles_bindingEnergy_fin_two`), so the intrinsic basis-independent binding energy is attractive iff the basis cycles overlap with consistent orientation ([`binding_attractive_iff`](../Meno/BindingSign.lean#L146-L149 "lean:Meno.IncidenceGraph.binding_attractive_iff")): strictly positive on the theta graph ([`theta_binding_attractive_class`](../Meno/ThetaHarmonic.lean#L304-L307 "lean:Meno.theta_binding_attractive_class")) and zero on a wedge ([`wedge_binding_zero`](../Meno/BindingSign.lean#L168-L169 "lean:Meno.wedge_binding_zero")).
- **Rank-three screening impossibility.** At `b₁ = 3`, the doubled triangle (`screenedTriangle`) has positively overlapping cycles (`⟨c₀, c₁⟩ = 1`) whose sectors nevertheless repel (`bindingEnergy = −1/4`, [`exists_overlap_pos_binding_neg`](../Meno/BindingSign.lean#L380-L384 "lean:Meno.exists_overlap_pos_binding_neg")), proving that beyond rank 2 the binding sign is governed by a cofactor rather than direct overlap.
