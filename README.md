# Meno

A Lean 4 formalization of discrete **sector lattices with positive-definite quadratic actions**, graph cohomology and harmonic energies, Siegel–Poisson duality, lattice zeta functions (including a kernel-checked Davenport–Heilbronn zero of a graph zeta past the line of absolute convergence), cumulant/covariance coupling laws, equivariant-section obstructions, and 2-complex error correction and erasure bounds.

The physical vocabulary ("gravity", "matter", "time", "uncertainty", "erasure") names formal structures inside this discrete model — covariance coupling defects, nonzero cohomology classes with variational mass, reverse-description section costs, Gibbs fluctuations, and conditional entropies of finite maps — not claims about physical law.

## Headline Results

The four headline results below are restated in pure Mathlib without importing `Meno` in [comparator/Challenge.lean](comparator/Challenge.lean), proved from the library in [comparator/Solution.lean](comparator/Solution.lean), and independently verified with `comparator` and `nanoda`.

| Result | Summary | Challenge | Solution |
|---|---|---|---|
| Siegel–Poisson duality & Riemann Mellin | Non-diagonal `Z(π² Q⁻¹) = √(det Q / πʳ) Z(Q)` for every positive-definite `Q`, Mellin identity `∫₀^∞ (Z(α) − 1) α^(s−1) dα = 2 Γ(s) ζ(2s)`, and Apéry spectral integral `ζ(3) = (1/√π) ∫₀^∞ (Z(α) − 1) √α dα`. | [Challenge](comparator/Challenge.lean#L42-L51 "lean:Headline.siegel_poisson_and_riemann_mellin") | [Solution](comparator/Solution.lean#L23-L32 "lean:Headline.siegel_poisson_and_riemann_mellin") |
| Covariance gravity & cumulant KL | Exact KL identity `cgf φ − ⟨φ⟩ = D_KL(μ ‖ μ_φ)`, Gibbs–Jensen bound, covariance gravity law `defect = log ⟨m · m′⟩ − log ⟨m⟩ − log ⟨m′⟩`, and zero-covariance exactness boundary. | [Challenge](comparator/Challenge.lean#L55-L81 "lean:Headline.covariance_gravity_and_cumulant_kl") | [Solution](comparator/Solution.lean#L42-L68 "lean:Headline.covariance_gravity_and_cumulant_kl") |
| Symmetric choice & self-reference | Equivariant-section law for arbitrary group actions, stabilizer-orbit Shannon entropy floor for symmetric choice, and diagonal no-self-enumeration `¬ Surj(A → (A → ZMod 2))` with strict finite shortfall. | [Challenge](comparator/Challenge.lean#L85-L99 "lean:Headline.symmetric_choice_and_self_reference") | [Solution](comparator/Solution.lean#L146-L160 "lean:Headline.symmetric_choice_and_self_reference") |
| Decoding distance & Newton zero criterion | Exact 2-complex decoding distance law (`decodable_iff`: weight-`t` closed decoding iff every non-exact cocycle weighs `> 2t`) and the complex Newton contraction zero certificate. | [Challenge](comparator/Challenge.lean#L102-L119 "lean:Headline.decoding_distance_and_newton_zero") | [Solution](comparator/Solution.lean#L180-L197 "lean:Headline.decoding_distance_and_newton_zero") |

## What Is Established

- **Siegel–Poisson duality and lattice zeta:** One non-diagonal Poisson summation theorem (`QuadraticAction.duality_real`) drives intrinsic `QuadLatticeAction` duality, `H¹(G; ℤ) ↔ H₁(G; ℤ)` graph duality (`IncidenceGraph.cycle_harmonic_duality`), mean-energy and variance T-duality, Riemann's functional equation, and completed lattice/graph zeta functional equations (`QuadLatticeAction.completedZeta_functional_equation`).
- **Kernel-certified Davenport–Heilbronn zero:** On `θ(1, 1, 2)`, `Λ_{θ(1,1,2)}(s) = Γ(s) 5ˢ Z_F(s)` for `F = 3x² − 2xy + 2y²`. A kernel-checked fixed-point interval sweep (`decide +kernel` at `U = 2⁶⁴`) and the Newton criterion certify a zero with `Re s > 1.96`, `|Im s − 23.0196| < 0.031` (`theta112_completedZeta_zero`), where no Euler product can vanish.
- **Topology, matter, systole, and binding (G1, G6):** Intrinsic `H₁(G; ℤ)` bases are unimodularly related (`exists_unimodular_relating`); nonzero `H¹` classes obey `⟨c, κ⟩² ≤ E(κ) ‖c‖²` (`pairing_sq_le_energy_mul_normSq`); attaching 2-cells kills matter with nonzero period; at `b₁ = 2`, binding is attractive iff cycles overlap positively (`binding_attractive_iff`), whereas at `b₁ = 3` screening reverses the sign (`exists_overlap_pos_binding_neg`).
- **Gravity, time, towers, and cumulants (G2, G3, G5, G9):** `cgf φ − ⟨φ⟩ = D_KL(μ ‖ μ_φ)` unifies coupling defects, reverse-description section costs, temperature scaling, and the CRT four-resolution cross-ratio (`residue_gravity_crossRatio`, strictly negative on `C₃` at `(2, 3)`).
- **Symmetry, correction, erasure, and completion (G4, G7, G8, G10):** Equivariant sections exist iff every observation has a stabilizer-fixed lift, with exact cycle entropy price `log (n / coprimePart n q)`; 2-complex correction obeys the distance law `> 2t`, three-way entropy split, ML optimality, finite hidden-memory exhaustion, and average erasure floor `H(σ_* Q)` per tick (`TwoComplex.sum_condEntropy_ge`). At the top of the tree, `meno_tfae` proves six properties pairwise equivalent (`0 < b₁`, matter, `1 < Z`, strict energy variance, positive resolution deficit, and positive tower refinement cost).

## Scope & Tooling Notes

- **Zero `sorry`, zero custom axioms:** Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, built warning-free via `lake build --wfail`.
- **Numerical evidence:** `scripts/threshold.py` estimates torus logical-entropy and ML-failure thresholds numerically (`L = 4…8`); it is empirical evidence only, not Lean proof (see [docs/correction-and-erasure.md](docs/correction-and-erasure.md)).
- **Stored analysis:** `tasks.nu` optionally pins `droste` (gitignored under `deps/`) for `nu tasks.nu snapshot` and `nu tasks.nu project <edges|idioms|generality>` against a local Perkeep math service at `localhost:3180`.

## Repository Layout

- [Meno.lean](Meno.lean) — root module and compiled index of all 51 Lean modules under `Meno/`.
- [comparator/Challenge.lean](comparator/Challenge.lean), [comparator/Solution.lean](comparator/Solution.lean), [comparator/formalization.yaml](comparator/formalization.yaml) — standalone Comparator challenge, proofs, and metadata.
- [docs/Blueprint.lean](docs/Blueprint.lean) — canonical VersoBlueprint finding graph (`docs/findings.json`).
- [docs/duality-and-zeta.md](docs/duality-and-zeta.md) — Siegel–Poisson duality, temperature response, Riemann/lattice zeta, and the Davenport–Heilbronn zero.
- [docs/topology-matter-and-binding.md](docs/topology-matter-and-binding.md) — intrinsic graph homology, basis independence, matter sectors, systole geometry (G1), and 2-complex binding (G6).
- [docs/gravity-time-and-currency.md](docs/gravity-time-and-currency.md) — cumulant KL identity (G9), covariance gravity (G2), reverse-description coding (G5), and tower cross-ratios (G3).
- [docs/symmetry-and-self-reference.md](docs/symmetry-and-self-reference.md) — equivariant sections, symmetric choice entropy ledger (G4), and diagonal self-reference (G8).
- [docs/correction-and-erasure.md](docs/correction-and-erasure.md) — closure, decoding distance, noisy ML optimality, records, erasure rates (G10), and the six-way completion dichotomy (G7).

## Building and Verification

```nu
nix develop -c nu tasks.nu check             # nix flake check + lake build --wfail
nix develop -c lake build Headlines          # build comparator Challenge & Solution
nix develop -c math-docs check --built       # verify Blueprint findings & Lean links
nix develop -c math-verify                   # independent Comparator + nanoda check
```
