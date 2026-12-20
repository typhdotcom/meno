# Error Correction, Erasure, and the Completion Dichotomy

This guide covers error correction, decoding distance, memory and Landauer-style erasure bounds on 2-complexes (`G10`), and the six-way completion dichotomy (`meno_tfae`, `G7`) equating nontrivial cycle topology (`b₁ > 0`) with matter, spectral excess, energy variance, residue defect, and tower section cost.

## Closure, Decoding, Records, and Erasure (G10)

<!-- finding:correction_and_erasure -->

On a 2-complex, a decoder maintains a one-valued class step under every error
of Hamming weight `≤ t` iff every non-exact cocycle has weight `> 2t` (distance
1 on bare cycles, exact distance 3 on the `C₃ × P₃` cylinder). Under a noise
law, error entropy splits into syndrome, logical, and gauge terms, ML decoding
is optimal, non-erasing correction must store syndromes in hidden memory until
finite memory runs out, and resetting to zero syndrome erases on average at
least `H(σ_* Q)` per tick (attained by any decoder's reset).

<!-- /finding -->

G10 characterizes when a coarse observation keeps a one-valued successor under noise and prices what maintaining it costs across seven modules:

- **Closure ([`Meno/Closure.lean`](../Meno/Closure.lean)).** A noisy linear step descends to a one-valued quotient map iff the dynamics preserve gauge and every error is pure gauge ([`noisyStep_closed_iff`](../Meno/Closure.lean#L115-L117 "lean:Meno.noisyStep_closed_iff")). On a cycle graph at `q > 1`, single-edge error breaks closure (`cycle_edgeNoise_not_closed`), whereas on a single bridge edge it stays closed (`bridge_edgeNoise_closed`).
- **Decoding distance law ([`Meno/Decoding.lean`](../Meno/Decoding.lean)).** On a `TwoComplex`, attached faces supply a syndrome `σ`. Some decoder keeps the corrected step closed on classes under every error of Hamming weight `≤ t` iff every non-exact cocycle has weight `> 2t` ([`TwoComplex.decodable_iff`](../Meno/Decoding.lean#L229-L234 "lean:Meno.TwoComplex.decodable_iff")). Bare cycles correct no single errors ([`cycle_not_decodable`](../Meno/Decoding.lean#L260-L265 "lean:Meno.cycle_not_decodable")), while the `C₃ × P₃` cylinder over `ZMod 2` has exact distance 3 ([`cylinder_decodable_one`](../Meno/Decoding.lean#L354-L359 "lean:Meno.cylinder_decodable_one"), [`cylinder_not_decodable_two`](../Meno/Decoding.lean#L393-L398 "lean:Meno.cylinder_not_decodable_two")). The distance law (together with the complex Newton zero certificate) is independently verified via [`Headline.decoding_distance_and_newton_zero`](../comparator/Solution.lean#L180-L197 "lean:Headline.decoding_distance_and_newton_zero").
- **Capacity and price ([`Meno/DecodingCost.lean`](../Meno/DecodingCost.lean)).** For a closable error set `S`, recovery cost is bounded by `log |σ S| + (|E| − b₁) log q` ([`TwoComplex.Decoder.recoveryCost_le_resolution`](../Meno/DecodingCost.lean#L215-L223 "lean:Meno.TwoComplex.Decoder.recoveryCost_le_resolution")), with equality iff `S` is gauge-saturated (`TwoComplex.card_eq_iff_saturated`).
- **Noisy decoding and ML optimality ([`Meno/DecodingGibbs.lean`](../Meno/DecodingGibbs.lean)).** Under a noise law `P`, error entropy splits three ways: `H(P) = H(σ_* P) + H(π_* P | σ̄) + H(P | π)` ([`TwoComplex.entropy_split`](../Meno/DecodingGibbs.lean#L96-L98 "lean:Meno.TwoComplex.entropy_split")). Maximum-likelihood decoding is optimal ([`TwoComplex.successProb_le_ml`](../Meno/DecodingGibbs.lean#L175-L177 "lean:Meno.TwoComplex.successProb_le_ml")), and under any fully supported law, logical entropy is strictly positive (forcing positive failure probability for every rule) iff some cocycle is not exact ([`TwoComplex.logicalEntropy_pos_iff`](../Meno/DecodingGibbs.lean#L245-L247 "lean:Meno.TwoComplex.logicalEntropy_pos_iff")).
- **Records and memory exhaustion ([`Meno/Record.lean`](../Meno/Record.lean)).** A closed non-erasing step must write at least as many hidden records as `S` meets gauge classes ([`TwoComplex.record_hidden_bound`](../Meno/Record.lean#L151-L156 "lean:Meno.TwoComplex.record_hidden_bound")); visible memory tolerates only pure gauge (`TwoComplex.record_visible_closed`); and over `T` ticks, finite memory `M` runs out at `T · log(gauge classes of S) ≤ log |M|` ([`TwoComplex.ticks_mul_log_le`](../Meno/Record.lean#L265-L274 "lean:Meno.TwoComplex.ticks_mul_log_le")).
- **Counting and Gibbs erasure rates ([`Meno/Erasure.lean`](../Meno/Erasure.lean), [`Meno/ErasureGibbs.lean`](../Meno/ErasureGibbs.lean)).** Returning to zero syndrome erases at least `log |σ S|` per tick in counting form ([`TwoComplex.sum_erasure_ge`](../Meno/Erasure.lean#L145-L151 "lean:Meno.TwoComplex.sum_erasure_ge")) and at least `H(σ_* Q)` per tick under an independent noise law `Q` ([`TwoComplex.sum_condEntropy_ge`](../Meno/ErasureGibbs.lean#L291-L297 "lean:Meno.TwoComplex.sum_condEntropy_ge")), attained by any decoder's reset ([`TwoComplex.Decoder.condEntropy_reset_le`](../Meno/ErasureGibbs.lean#L320-L323 "lean:Meno.TwoComplex.Decoder.condEntropy_reset_le")).

### Numerical Threshold Note (Evidence, Not Proof)

`scripts/threshold.py` runs an unformalized Monte Carlo / row-transfer-matrix estimate of logical entropy and ML failure on the `L × L` torus (`H¹ = (ℤ/2)²`) under i.i.d. edge flips at rate `p` (verified against full enumeration at `L = 3`). Across `L = 4…8`, logical-entropy curves cross near `p ≈ 0.104–0.109` and same-parity ML failure curves cross near `p ≈ 0.104–0.116`. This scaling estimate is numerical evidence only, not a Lean theorem.

## The Six-Way Completion Dichotomy (G7)

<!-- finding:completion_dichotomy -->

On any finite multigraph, six properties are pairwise equivalent (`meno_tfae`,
conjunction form `meno_dichotomy`): `0 < b₁`, existence of a matter sector,
strict spectral excess `1 < Z`, strict harmonic energy variance, strict
uniform-entropy deficit at every resolution `q > 1`, and strictly positive
section cost for every genuine tower refinement `q → c q` (`c > 1`).

<!-- /finding -->

At the top of the import graph ([`Meno/Completion.lean`](../Meno/Completion.lean)), [`meno_tfae`](../Meno/Completion.lean#L153-L161 "lean:Meno.meno_tfae") (and its conjunction chart [`meno_dichotomy`](../Meno/Completion.lean#L213-L220 "lean:Meno.meno_dichotomy")) prove six statements pairwise equivalent for any finite multigraph `G`:

1. `0 < G.b1` (nontrivial cycle topology),
2. `Nonempty (MatterSector G)` ([`exists_matter`](../Meno/Matter.lean#L123-L124 "lean:Meno.exists_matter") / `MatterSector.b1_pos`),
3. `1 < G.classPartFn` ([`IncidenceGraph.one_lt_classPartFn`](../Meno/Binding.lean#L381-L382 "lean:Meno.IncidenceGraph.one_lt_classPartFn")),
4. `0 < G.classSectorAction.gibbsVariance G.harmonicEnergy` ([`IncidenceGraph.classSectorAction_gibbsVariance_energy_pos`](../Meno/BasisIndependence.lean#L452-L453 "lean:Meno.IncidenceGraph.classSectorAction_gibbsVariance_energy_pos")),
5. `∀ q > 1, 0 < G.residueDefect q` ([`IncidenceGraph.residueDefect_pos`](../Meno/ResolutionCount.lean#L1196-L1197 "lean:Meno.IncidenceGraph.residueDefect_pos")),
6. `∀ q, ∀ c > 1, 0 < sectionCost (G.h1TowerMap q (c * q) _)` (via [`IncidenceGraph.sectionCost_h1TowerMap`](../Meno/ResolutionCount.lean#L2292-L2294 "lean:Meno.IncidenceGraph.sectionCost_h1TowerMap")).

At `b₁ = 0`, every class vanishes (`h1Class_eq_zero_of_b1_eq_zero`) and all five phenomena collapse identically to zero/vacuum.
