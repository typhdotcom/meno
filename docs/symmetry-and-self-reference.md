# Symmetry, Symmetric Choice, and Self-Reference

This guide covers equivariant sections under arbitrary group actions, the stabilizer-orbit Shannon entropy floor and entropy-plus-asymmetry ledger for symmetric choice (evaluated explicitly on cycle graphs `C_n` at resolution `q`), and the Lawvere–Cantor diagonal obstruction for `ZMod 2`-valued predicates with its finite description-cost shortfall.

## Equivariant Sections and the Price of Symmetric Choice

<!-- finding:symmetry_and_self_reference -->

For any group action on fine states and observations, an equivariant section
exists iff every observation has a stabilizer-fixed lift; otherwise every
stabilizer-invariant distribution pays at least the log of the smallest
stabilizer orbit in the fiber, and every distribution pays that floor as
entropy plus asymmetry (evaluated explicitly on `C_n` at resolution `q` as
`log (n / coprimePart n q)`). Independently, the Lawvere–Cantor diagonal rules
out surjections `A → (A → ZMod 2)` in every universe and prices the finite
predicate-space shortfall strictly above `log |A|`.

<!-- /finding -->

- **Cycle no-go ([`Meno/Symmetry.lean`](../Meno/Symmetry.lean)).** On the cycle graph `C_n`, rotation `cycleRot` acts trivially on integral cohomology and on the finite reduction (`cycleRot_h1Map_int`, `cycleRot_h1ReductionMap`), yet when `1 < gcd n q` no rotation-invariant cochain represents the winding-one class ([`cycle_no_invariant_representative`](../Meno/Symmetry.lean#L241-L245 "lean:Meno.cycle_no_invariant_representative")). A rotation-equivariant section of the resolution-`q` compression exists iff `gcd n q = 1` ([`cycle_equivariant_section_iff`](../Meno/Symmetry.lean#L280-L286 "lean:Meno.cycle_equivariant_section_iff")), witnessed strictly at `(4, 2)` and at the boundary `(3, 2)`.
- **General group-action law and entropy ledger ([`Meno/SymmetricChoice.lean`](../Meno/SymmetricChoice.lean)).** For any group `Γ` acting on fine states `S` and observations `Y` with equivariant `p : S → Y`, an equivariant section exists iff every observation `y` has a lift fixed by `stabilizer Γ y` ([`exists_equivariant_section_iff`](../Meno/SymmetricChoice.lean#L62-L65 "lean:Meno.exists_equivariant_section_iff")). On finite `S`, every stabilizer-invariant distribution on `p⁻¹{y}` has Shannon entropy at least `symmetricChoicePrice Γ p y` — the log of the smallest stabilizer orbit in the fiber ([`symmetricChoicePrice_le_shannonEntropy`](../Meno/SymmetricChoice.lean#L235-L237 "lean:Meno.symmetricChoicePrice_le_shannonEntropy"), attained by the uniform distribution on a smallest orbit). Any distribution on the fiber pays this floor as entropy plus asymmetry ([`symmetricChoicePrice_le_entropy_add_asymmetry`](../Meno/SymmetricChoice.lean#L444-L447 "lean:Meno.symmetricChoicePrice_le_entropy_add_asymmetry")). On `C_n` at resolution `q`, the exact price is `log (n / coprimePart n q)` ([`cycle_symmetricChoicePrice_eq`](../Meno/SymmetricChoice.lean#L738-L744 "lean:Meno.cycle_symmetricChoicePrice_eq")).

## Self-Reference: The Diagonal Corner

In [`Meno/Diagonal.lean`](../Meno/Diagonal.lean) — scoped explicitly to the Lawvere–Cantor fixed-point-free diagonal on `ZMod 2`-valued predicates, not a formalization of Gödel incompleteness:

- **No self-enumeration.** [`no_self_enumeration`](../Meno/Diagonal.lean#L46-L47 "lean:Meno.no_self_enumeration") proves there is no surjection `A → (A → ZMod 2)` for any type `A` in any universe.
- **Priced shortfall.** On any nonempty finite carrier, the forward description cost splits into the enumerable budget plus a strictly positive correction term ([`descriptionCost_split`](../Meno/Diagonal.lean#L77-L80 "lean:Meno.descriptionCost_split"), [`log_card_lt_descriptionCost`](../Meno/Diagonal.lean#L93-L94 "lean:Meno.log_card_lt_descriptionCost")), vanishing iff `IsEmpty A` (`log_card_eq_descriptionCost_iff`).

The equivariant-section law, stabilizer-orbit entropy floor, and diagonal no-self-enumeration with its finite shortfall are independently verified via [`Headline.symmetric_choice_and_self_reference`](../comparator/Solution.lean#L220-L244 "lean:Headline.symmetric_choice_and_self_reference").
