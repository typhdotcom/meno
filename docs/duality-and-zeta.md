# Siegel–Poisson Duality, Lattice Zeta, and the Davenport–Heilbronn Zero

This guide covers full-generality non-diagonal Siegel–Poisson duality (`Z(π² Q⁻¹) = √(det Q / πʳ) Z(Q)`), temperature T-duality, Riemann's functional equation and Apéry's integral, completed lattice and graph zeta functional equations, and the kernel-checked Davenport–Heilbronn zero of `θ(1, 1, 2)` past `Re s > 1.96`.

## Siegel–Poisson Duality and Lattice Zeta

<!-- finding:duality_and_zeta -->

Full-generality non-diagonal Siegel–Poisson duality `Z(π² Q⁻¹) = √(det Q / πʳ) Z(Q)`
lifts intrinsically to `QuadLatticeAction` and identifies harmonic cohomology
`H¹(G; ℤ)` with dual priced cycles `H₁(G; ℤ)`. Differentiating the scaled
duality yields mean-energy and variance T-duality; Mellin-transforming the
rank-one excess gives Riemann's functional equation and Apéry's spectral
integral, while the general scaled duality yields completed lattice and graph
zeta functional equations.

<!-- /finding -->

Every duality in `Meno` flows through one non-diagonal multidimensional Poisson summation theorem proved at full generality in [`Meno/SiegelPoisson.lean`](../Meno/SiegelPoisson.lean):

- **Coordinate and intrinsic duality.** [`QuadraticAction.duality_real`](../Meno/SiegelPoisson.lean#L1242-L1244 "lean:Meno.QuadraticAction.duality_real") establishes `Z(π² Q⁻¹) = √(det Q / πʳ) · Z(Q)` for every positive-definite `Q : Matrix (Fin r) (Fin r) ℝ`. In [`Meno/LatticeAction.lean`](../Meno/LatticeAction.lean), [`QuadLatticeAction.duality`](../Meno/LatticeAction.lean#L674-L677 "lean:Meno.QuadLatticeAction.duality") lifts this to a basis-free bundle involution (`dualDual`, `disc_dual`), and [`IncidenceGraph.cycle_harmonic_duality`](../Meno/BasisIndependence.lean#L857-L860 "lean:Meno.IncidenceGraph.cycle_harmonic_duality") specializes it to any finite multigraph: the dual of harmonic cohomology `H¹(G; ℤ)` is the priced cycle lattice `H₁(G; ℤ)` (`classActionEquivCycleDual`, `cyclesDualEquiv`). At rank 2, `exists_dualityFlow_eq_zero_not_selfDual` records that vanishing duality flow (`det Q = πʳ`) is strictly weaker than self-duality (`Q² = π² I`).
- **Temperature response and fluctuation–dissipation.** Scaling a bundled lattice action by `β` sends `(β Q)∨ = β⁻¹ (Q∨)` (`scale_dual`, `scaled_duality`). Differentiating once and twice yields [`QuadLatticeAction.meanEnergy_T_dual`](../Meno/LatticeAction.lean#L1548-L1550 "lean:Meno.QuadLatticeAction.meanEnergy_T_dual") (`⟨E⟩_Q(β) + β⁻² ⟨E⟩_{Q∨}(β⁻¹) = rank / (2β)`) and `gibbsVariance_T_dual`, paired with `QuadLatticeAction.hasDerivAt_meanEnergy_eq_neg_gibbsVariance` (`d⟨E⟩/dβ = −Var(E)`).
- **Riemann 1859 and Apéry's constant.** In [`Meno/Zeta.lean`](../Meno/Zeta.lean), Mellin-transforming the rank-one excess `Z(α) − 1` yields [`meno_mellin`](../Meno/Zeta.lean#L179-L180 "lean:Meno.meno_mellin") (`∫₀^∞ (Z(α) − 1) α^(s − 1) dα = 2 Γ(s) ζ(2s)` for `s > 1/2`), Riemann's reflection [`meno_zeta_functional_equation_real`](../Meno/Zeta.lean#L977-L981 "lean:Meno.meno_zeta_functional_equation_real"), and Apéry's spectral integral [`riemannZeta_three_eq_meno_spectral_integral`](../Meno/Zeta.lean#L291-L292 "lean:Meno.riemannZeta_three_eq_meno_spectral_integral"). General Siegel–Poisson duality and the Mellin/Apéry identities are independently verified via [`Headline.siegel_poisson_and_riemann_mellin`](../comparator/Solution.lean#L14-L23 "lean:Headline.siegel_poisson_and_riemann_mellin").
- **Lattice and graph zeta functional equations.** In [`Meno/LatticeZeta.lean`](../Meno/LatticeZeta.lean), `(Z_Q, Z_{Q∨})` forms a Mathlib `WeakFEPair`, yielding [`QuadLatticeAction.completedZeta_functional_equation`](../Meno/LatticeZeta.lean#L234-L236 "lean:Meno.QuadLatticeAction.completedZeta_functional_equation") (`Λ_Q(rank/2 − s) = √(π^rank / disc) · Λ_{Q∨}(s)`), its Dirichlet expansion `hasSum_completedZeta`, and the graph-level cohomology–homology reflection [`IncidenceGraph.completedZeta_functional_equation`](../Meno/LatticeZeta.lean#L400-L403 "lean:Meno.IncidenceGraph.completedZeta_functional_equation").

## Kernel-Certified Davenport–Heilbronn Zero of a Graph Zeta

<!-- finding:davenport_heilbronn_zero -->

On the theta graph `θ(1, 1, 2)`, the harmonic carrier is the scaled
discriminant-`−20` form `F(x, y) = 3x² − 2xy + 2y²` and its completed graph
zeta equals `Γ(s) 5ˢ Z_F(s)` for `Re s > 1`. A kernel-checked fixed-point
interval sweep (`decide +kernel` at `U = 2⁶⁴`) fed into the complex Newton
contraction certificate locates a Davenport–Heilbronn zero with `Re s > 1.96`
and `|Im s − 23.0196| < 0.031`, inside the half-plane of absolute convergence
where no Euler product can vanish.

<!-- /finding -->

For the theta graph `θ(1, 1, 2)` (cycle Gram `!![2, -1; -1, 3]`), the harmonic carrier `H¹` is `1/5` times the non-principal binary quadratic form `F(x, y) = 3x² − 2xy + 2y²` of discriminant `−20`:

- **Analytic Newton criterion ([`Meno/ZetaZero.lean`](../Meno/ZetaZero.lean)).** [`exists_zero_of_newton`](../Meno/ZetaZero.lean#L30-L34 "lean:Meno.exists_zero_of_newton") proves that a `q`-contraction Newton map on a closed complex disc forces a zero, specialized to coercive binary Epstein zetas in [`Epstein.Coercive.exists_zero`](../Meno/ZetaZero.lean#L481-L486 "lean:Meno.Epstein.Coercive.exists_zero") with explicit cutoff splits and log-weighted shell tail bounds.
- **Pure-`ℕ` interval engine and kernel sweep ([`Meno/ZetaZeroEngine.lean`](../Meno/ZetaZeroEngine.lean), [`Meno/ZetaZeroSweep.lean`](../Meno/ZetaZeroSweep.lean), [`Meno/ZetaZeroCert.lean`](../Meno/ZetaZeroCert.lean)).** [`Engine.boxAcc_holds`](../Meno/ZetaZeroEngine.lean#L923-L927 "lean:Meno.Engine.boxAcc_holds") certifies outward-rounded `exp`, `log`, `cos`, `sin` accumulation over `[−B, B]²` at `U = 2⁶⁴`; [`Engine.exists_zero_of_acc`](../Meno/ZetaZeroCert.lean#L115-L135 "lean:Meno.Engine.exists_zero_of_acc") bridges an `ok` sweep plus tail bounds to `Epstein.Coercive.exists_zero`; and `DH.sweep` (`decide +kernel`, `Q ≤ 10⁴`) establishes [`DH.exists_zero`](../Meno/ZetaZeroCert.lean#L317 "lean:Meno.DH.exists_zero").
- **Graph zeta zero past absolute convergence ([`Meno/GraphZetaZero.lean`](../Meno/GraphZetaZero.lean)).** [`theta112_completedZeta_eq`](../Meno/GraphZetaZero.lean#L152-L153 "lean:Meno.theta112_completedZeta_eq") identifies `Λ_{θ(1,1,2)}(s) = Γ(s) 5ˢ Z_F(s)` for `Re s > 1`, yielding [`theta112_completedZeta_zero`](../Meno/GraphZetaZero.lean#L196-L198 "lean:Meno.theta112_completedZeta_zero"): a zero with `Re s > 1.96` and `|Im s − 23.0196| < 0.031`, where no Euler product can vanish. The Epstein zeta zero is independently verified in pure Mathlib via [`Headline.davenport_heilbronn_zero`](../comparator/Solution.lean#L32-L36 "lean:Headline.davenport_heilbronn_zero").
