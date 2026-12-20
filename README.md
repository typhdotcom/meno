# Meno

A Lean 4 formalization of discrete **sector lattices with positive-definite quadratic actions**, graph cohomology and harmonic energies, Siegel–Poisson duality, lattice zeta functions (including a kernel-checked Davenport–Heilbronn zero of a graph zeta past the line of absolute convergence), cumulant/covariance coupling laws, equivariant-section obstructions, and 2-complex error correction and erasure bounds.

The physical vocabulary ("gravity", "matter", "time", "uncertainty", "erasure") names formal structures inside this discrete model — covariance coupling defects, nonzero cohomology classes with variational mass, reverse-description section costs, Gibbs fluctuations, and conditional entropies of finite maps — not claims about physical law.

## Headline Results

The headline results below are restated in pure Mathlib without importing `Meno` in [comparator/Challenge.lean](comparator/Challenge.lean), proved from the library in [comparator/Solution.lean](comparator/Solution.lean), and independently verified with `comparator` and `nanoda`.

| Result | Summary | Challenge | Solution |
|---|---|---|---|
| Siegel–Poisson duality & Riemann Mellin | Non-diagonal `Z(π² Q⁻¹) = √(det Q / πʳ) Z(Q)` for every positive-definite `Q`, Mellin identity `∫₀^∞ (Z(α) − 1) α^(s−1) dα = 2 Γ(s) ζ(2s)`, and Apéry spectral integral `ζ(3) = (1/√π) ∫₀^∞ (Z(α) − 1) √α dα`. | [Challenge](comparator/Challenge.lean#L50-L59 "lean:Headline.siegel_poisson_and_riemann_mellin") | [Solution](comparator/Solution.lean#L14-L23 "lean:Headline.siegel_poisson_and_riemann_mellin") |
| Davenport–Heilbronn Epstein zeta zero | Kernel-certified zero of the Epstein zeta function of `F(x, y) = 3x² − 2xy + 2y²` (discriminant `−20`) with `Re s > 1.96` and `\|Im s − 23.0196\| < 0.031`, inside the half-plane of absolute convergence. | [Challenge](comparator/Challenge.lean#L62-L66 "lean:Headline.davenport_heilbronn_zero") | [Solution](comparator/Solution.lean#L32-L36 "lean:Headline.davenport_heilbronn_zero") |
| Graph harmonic energy & systole inequality | On any finite directed multigraph and integer 1-cochain `τ`, real-gauge energy attains a least value `E*`, `0 < E*` iff `τ` is not an integer gradient, and every integral cycle `c` obeys `⟨τ, c⟩² ≤ E* ‖c‖²`. | [Challenge](comparator/Challenge.lean#L69-L80 "lean:Headline.graph_harmonic_energy_and_systole") | [Solution](comparator/Solution.lean#L51-L62 "lean:Headline.graph_harmonic_energy_and_systole") |
| Covariance gravity & cumulant KL | Exact KL identity `cgf φ − ⟨φ⟩ = D_KL(μ ‖ μ_φ)`, Gibbs–Jensen bound, covariance gravity law `defect = log ⟨m · m′⟩ − log ⟨m⟩ − log ⟨m′⟩`, and zero-covariance exactness boundary. | [Challenge](comparator/Challenge.lean#L84-L110 "lean:Headline.covariance_gravity_and_cumulant_kl") | [Solution](comparator/Solution.lean#L116-L142 "lean:Headline.covariance_gravity_and_cumulant_kl") |
| Symmetric choice & self-reference | Equivariant-section law for arbitrary group actions, stabilizer-orbit Shannon entropy floor and general entropy-plus-asymmetry ledger, and diagonal no-self-enumeration `¬ Surj(A → (A → ZMod 2))` with strict finite shortfall. | [Challenge](comparator/Challenge.lean#L114-L138 "lean:Headline.symmetric_choice_and_self_reference") | [Solution](comparator/Solution.lean#L220-L244 "lean:Headline.symmetric_choice_and_self_reference") |
| Decoding distance & Newton zero criterion | Exact 2-complex decoding distance law (`decodable_iff`: weight-`t` closed decoding iff every non-exact cocycle weighs `> 2t`) and the complex Newton contraction zero certificate. | [Challenge](comparator/Challenge.lean#L141-L158 "lean:Headline.decoding_distance_and_newton_zero") | [Solution](comparator/Solution.lean#L274-L291 "lean:Headline.decoding_distance_and_newton_zero") |

## What Is Established

- **Siegel–Poisson duality and lattice zeta:** One non-diagonal Poisson summation theorem (`QuadraticAction.duality_real`) drives intrinsic `QuadLatticeAction` duality, `H¹(G; ℤ) ↔ H₁(G; ℤ)` graph duality (`IncidenceGraph.cycle_harmonic_duality`), mean-energy and variance T-duality, Riemann's functional equation, and completed lattice/graph zeta functional equations (`QuadLatticeAction.completedZeta_functional_equation`).
- **Kernel-certified Davenport–Heilbronn zero:** On `θ(1, 1, 2)`, `Λ_{θ(1,1,2)}(s) = Γ(s) 5ˢ Z_F(s)` for `F = 3x² − 2xy + 2y²`. A kernel-checked fixed-point interval sweep (`decide +kernel` at `U = 2⁶⁴`) and the Newton criterion certify a zero with `Re s > 1.96`, `|Im s − 23.0196| < 0.031` (`theta112_completedZeta_zero`), where no Euler product can vanish.
- **Topology, matter, systole, and binding:** Intrinsic `H₁(G; ℤ)` bases are unimodularly related (`exists_unimodular_relating`); nonzero `H¹` classes obey `⟨c, κ⟩² ≤ E(κ) ‖c‖²` (`pairing_sq_le_energy_mul_normSq`); attaching 2-cells kills matter with nonzero period; at `b₁ = 2`, binding is attractive iff cycles overlap positively (`binding_attractive_iff`), whereas at `b₁ = 3` screening reverses the sign (`exists_overlap_pos_binding_neg`).
- **Gravity, time, towers, and cumulants:** `cgf φ − ⟨φ⟩ = D_KL(μ ‖ μ_φ)` unifies coupling defects, reverse-description section costs, temperature scaling, and the CRT four-resolution cross-ratio (`residue_gravity_crossRatio`, strictly negative on `C₃` at `(2, 3)`).
- **Symmetry, correction, erasure, and completion:** Equivariant sections exist iff every observation has a stabilizer-fixed lift, with exact cycle entropy price `log (n / coprimePart n q)`; 2-complex correction obeys the distance law `> 2t`, three-way entropy split, ML optimality, finite hidden-memory exhaustion, and average erasure floor `H(σ_* Q)` per tick (`TwoComplex.sum_condEntropy_ge`). At the top of the tree, `meno_tfae` proves six properties pairwise equivalent (`0 < b₁`, matter, `1 < Z`, strict energy variance, positive resolution deficit, and positive tower refinement cost).

## Scope & Tooling Notes

- **Zero `sorry`, zero custom axioms:** Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, built warning-free via `lake build Meno comparator.Solution --wfail`.
- **Numerical evidence:** `scripts/threshold.py` estimates torus logical-entropy and ML-failure thresholds numerically (`L = 4…8`); it is empirical evidence only, not Lean proof (see [docs/correction-and-erasure.md](docs/correction-and-erasure.md)).

## Repository Layout

- [Meno.lean](Meno.lean) — root module importing the full library under `Meno/`.
- [comparator/Challenge.lean](comparator/Challenge.lean), [comparator/Solution.lean](comparator/Solution.lean), [comparator/formalization.yaml](comparator/formalization.yaml) — standalone Comparator challenge, proofs, and metadata.
- [docs/Blueprint.lean](docs/Blueprint.lean) — canonical VersoBlueprint finding graph (`docs/findings.json`).
- [docs/duality-and-zeta.md](docs/duality-and-zeta.md) — Siegel–Poisson duality, temperature response, Riemann/lattice zeta, and the Davenport–Heilbronn zero.
- [docs/topology-matter-and-binding.md](docs/topology-matter-and-binding.md) — intrinsic graph homology, basis independence, matter sectors, systole geometry, and 2-complex binding.
- [docs/gravity-time-and-currency.md](docs/gravity-time-and-currency.md) — cumulant KL identity, covariance gravity, reverse-description coding, and tower cross-ratios.
- [docs/symmetry-and-self-reference.md](docs/symmetry-and-self-reference.md) — equivariant sections, symmetric choice entropy ledger, and diagonal self-reference.
- [docs/correction-and-erasure.md](docs/correction-and-erasure.md) — closure, decoding distance, noisy ML optimality, records, erasure rates, and the six-way completion dichotomy.

## Building and Verification

```nu
nix develop -c lake exe cache get
nix develop -c lake build Meno comparator.Solution --wfail
nix develop -c lake build comparator.Challenge
nix develop -c math-docs check --built
nix develop -c math-docs axioms
nix develop -c math-verify   # ~15 min (nanoda replays the decide +kernel sweep in davenport_heilbronn_zero)
```

[Formalization metadata](comparator/formalization.yaml) · [Apache License 2.0](LICENSE)
