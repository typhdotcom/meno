import Meno

namespace Headline

open MeasureTheory Metric Matrix MulAction Meno

noncomputable def scalarTheta (α : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-α * (k : ℝ) ^ 2)

noncomputable def quadPartFn {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ∑' k : Fin r → ℤ,
    Real.exp (-(∑ i, ∑ j, Q i j * (k i : ℝ) * (k j : ℝ)))

theorem siegel_poisson_and_riemann_mellin :
    (∀ {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}, Q.PosDef →
      quadPartFn ((Real.pi ^ 2) • Q⁻¹)
        = (Q.det / Real.pi ^ r) ^ ((1 : ℝ) / 2) * quadPartFn Q) ∧
    (∀ {s : ℝ}, (1 / 2 : ℝ) < s →
      ((∫ α in Set.Ioi (0 : ℝ), (scalarTheta α - 1) * α ^ (s - 1) : ℝ) : ℂ)
        = 2 * Complex.Gamma (s : ℂ) * riemannZeta (2 * (s : ℂ))) ∧
    (riemannZeta 3 =
      ((1 / Real.sqrt Real.pi
          * ∫ α in Set.Ioi (0 : ℝ), (scalarTheta α - 1) * Real.sqrt α : ℝ) : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r Q hQ
    let A : Meno.QuadraticAction r := ⟨Q, hQ⟩
    exact A.duality_real
  · intro s hs
    exact Meno.menoMellin_cast_eq_riemannZeta_real hs
  · exact Meno.riemannZeta_three_eq_meno_spectral_integral

theorem davenport_heilbronn_zero :
    ∃ s : ℂ, 196 / 100 < s.re ∧ |s.im - 230196 / 10000| < 31 / 1000 ∧
      ∑' k : ℤ × ℤ,
        (if (3 * k.1 ^ 2 - 2 * k.1 * k.2 + 2 * k.2 ^ 2).toNat = 0 then (0 : ℂ)
         else (((3 * k.1 ^ 2 - 2 * k.1 * k.2 + 2 * k.2 ^ 2).toNat : ℕ) : ℂ) ^ (-s)) = 0 := by
  obtain ⟨z, hz, hZ⟩ := Meno.DH.exists_zero
  have hd : ‖z - Meno.Engine.centre Meno.DH.P‖ ≤ ((Meno.DH.P.Dm : ℝ) - Meno.DH.P.D0) / Meno.DH.U :=
    mem_closedBall_iff_norm.mp hz
  have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans hd)
  have him := abs_le.mp ((Complex.abs_im_le_norm _).trans hd)
  simp only [Complex.sub_re, Complex.sub_im, Meno.Engine.centre, Meno.DH.P, Meno.DH.U] at hre him
  norm_num at hre him
  refine ⟨z, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have hq : ∀ k : ℤ × ℤ, Meno.DH.F.q k = (3 * k.1 ^ 2 - 2 * k.1 * k.2 + 2 * k.2 ^ 2).toNat := by
    intro k
    simp only [Meno.Epstein.BinForm.q, Meno.Epstein.BinForm.val, Meno.DH.F]
    ring_nf
  simpa only [Meno.Epstein.Z, Meno.Epstein.term, hq] using hZ

theorem graph_harmonic_energy_and_systole :
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (src tgt : E → V) (τ : E → ℤ),
      let S : Set ℝ :=
        {val : ℝ | ∃ φ : V → ℝ,
          val = ∑ e : E, ((τ e : ℝ) + (φ (tgt e) - φ (src e))) ^ 2}
      ∃ E₀ : ℝ, IsLeast S E₀ ∧
        (0 < E₀ ↔ ¬ ∃ ψ : V → ℤ, ∀ e : E, τ e = ψ (tgt e) - ψ (src e)) ∧
        (∀ c : E → ℤ,
          (∀ v : V, ∑ e : E,
            ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0)) * c e = 0) →
          (∑ e : E, (τ e : ℝ) * (c e : ℝ)) ^ 2 ≤ E₀ * ∑ e : E, (c e : ℝ) ^ 2) := by
  intro V E _ _ _ _ src tgt τ
  let G : Meno.IncidenceGraph := { V := V, E := E, src := src, tgt := tgt }
  let κ : (G.E → ℤ) ⧸ LinearMap.range (G.gradLin ℤ) := Submodule.Quotient.mk τ
  refine ⟨G.harmonicEnergy κ, ?_, ?_, ?_⟩
  · have hleast := G.isLeast_gradShift G.cycleBasis τ
    rw [G.energy_eq_harmonicEnergy G.cycleBasis τ] at hleast
    have hset :
        {val : ℝ | ∃ ω : G.E → ℝ,
            (∃ f : G.V → ℝ, ω = (fun e => ((τ e : ℤ) : ℝ)) + G.grad f) ∧ val = ω ⬝ᵥ ω}
        = {val : ℝ | ∃ φ : V → ℝ,
            val = ∑ e : E, ((τ e : ℝ) + (φ (tgt e) - φ (src e))) ^ 2} := by
      ext val
      constructor
      · rintro ⟨ω, ⟨φ, rfl⟩, rfl⟩
        refine ⟨φ, ?_⟩
        show ∑ e, (((τ e : ℤ) : ℝ) + (φ (tgt e) - φ (src e))) *
            (((τ e : ℤ) : ℝ) + (φ (tgt e) - φ (src e))) = _
        exact Finset.sum_congr rfl fun e _ => (sq _).symm
      · rintro ⟨φ, rfl⟩
        refine ⟨(fun e => ((τ e : ℤ) : ℝ)) + G.grad φ, ⟨φ, rfl⟩, ?_⟩
        show _ = ∑ e, (((τ e : ℤ) : ℝ) + (φ (tgt e) - φ (src e))) *
            (((τ e : ℤ) : ℝ) + (φ (tgt e) - φ (src e)))
        exact Finset.sum_congr rfl fun e _ => sq _
    rw [hset] at hleast
    exact hleast
  · constructor
    · intro hpos ⟨ψ, hψ⟩
      have hκ0 : κ = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨ψ, funext fun e => (hψ e).symm⟩
      rw [hκ0, G.harmonicEnergy_zero] at hpos
      exact lt_irrefl _ hpos
    · intro hng
      apply G.harmonicEnergy_pos
      intro hκ0
      rw [Submodule.Quotient.mk_eq_zero] at hκ0
      obtain ⟨ψ, hψ⟩ := hκ0
      exact hng ⟨ψ, fun e => (congrFun hψ e).symm⟩
  · intro c hc
    have hmem : c ∈ G.cycleLattice := G.mem_cycleLattice.mpr hc
    have hsys := G.pairing_sq_le_energy_mul_normSq κ ⟨c, hmem⟩
    have hpair : ((G.cyclePairing ⟨c, hmem⟩ κ : ℤ) : ℝ) = ∑ e : E, (τ e : ℝ) * (c e : ℝ) := by
      rw [G.cyclePairing_mk]
      show ((∑ e : E, τ e * c e : ℤ) : ℝ) = _
      push_cast
      rfl
    have hnorm :
        ((fun e => ((c e : ℤ) : ℝ)) ⬝ᵥ (fun e => ((c e : ℤ) : ℝ))) = ∑ e : E, (c e : ℝ) ^ 2 := by
      show ∑ e : E, (c e : ℝ) * (c e : ℝ) = _
      exact Finset.sum_congr rfl fun e _ => (sq _).symm
    rwa [hpair, hnorm] at hsys

open Classical in
theorem covariance_gravity_and_cumulant_kl :
    ∀ {Λ : Type} [Fintype Λ] (E : Λ → ℝ),
      (∃ z : Λ, E z = 0) → (∀ k, 0 ≤ E k) →
      let Z : ℝ := ∑ k : Λ, Real.exp (-E k)
      let μ : Λ → ℝ := fun k => Real.exp (-E k) / Z
      (∀ φ : Λ → ℝ,
        let Zφ : ℝ := ∑ y : Λ, Real.exp (φ y) * μ y
        let μφ : Λ → ℝ := fun x => Real.exp (φ x) * μ x / Zφ
        Real.log Zφ - ∑ x : Λ, φ x * μ x
          = ∑ x : Λ, μ x * Real.log (μ x / μφ x) ∧
        ∑ x : Λ, φ x * μ x ≤ Real.log Zφ) ∧
      (∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Λ) (g : Y → Λ),
        Function.Surjective f → Function.Surjective g →
        let m : Λ → ℝ := fun d => (Nat.card {x : X // f x = d} : ℝ)
        let m' : Λ → ℝ := fun d => (Nat.card {y : Y // g y = d} : ℝ)
        let defect : ℝ :=
          (Real.log (∑ p : {p : X × Y // f p.1 = g p.2}, Real.exp (-E (f p.1.1)))
            + Real.log Z)
          - (Real.log (∑ x : X, Real.exp (-E (f x)))
            + Real.log (∑ y : Y, Real.exp (-E (g y))))
        defect
          = Real.log (∑ d : Λ, (m d * m' d) * μ d)
            - Real.log (∑ d : Λ, m d * μ d)
            - Real.log (∑ d : Λ, m' d * μ d) ∧
        (defect = 0 ↔
          ∑ d : Λ, (m d * m' d) * μ d
            - (∑ d : Λ, m d * μ d) * (∑ d : Λ, m' d * μ d) = 0)) := by
  intro Λ _ E hEz hEnn
  let A : Meno.SectorAction :=
    { Λ := Λ
      E := E
      E_zero := hEz
      E_nonneg := hEnn
      summable := (hasSum_fintype _).summable }
  have hZ : A.partFn = ∑ k : Λ, Real.exp (-E k) := tsum_fintype _
  have hμ : ∀ k : Λ, A.gibbsMass k = Real.exp (-E k) / (∑ j : Λ, Real.exp (-E j)) := fun k => by
    show Real.exp (-E k) / A.partFn = _
    rw [hZ]
  have hExp : ∀ φ : Λ → ℝ,
      A.gibbsExpect φ = ∑ x : Λ, φ x * (Real.exp (-E x) / ∑ j : Λ, Real.exp (-E j)) := fun φ => by
    rw [A.gibbsExpect_eq_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hμ]
  refine ⟨?_, ?_⟩
  · intro φ
    have hkl := A.cgf_sub_gibbsExpect_eq_relativeEntropy φ
    have hjen := A.gibbsExpect_le_cgf φ
    have hcgf : A.cgf φ = Real.log (∑ y : Λ, Real.exp (φ y)
        * (Real.exp (-E y) / ∑ j : Λ, Real.exp (-E j))) := by
      show Real.log (A.gibbsExpect (fun y => Real.exp (φ y))) = _
      rw [hExp]
    have hrel : A.gibbsDist.relativeEntropy (A.gibbsDist.tilt φ)
        (A.gibbsDist_fullSupport.tilt φ)
        = ∑ x : Λ, (Real.exp (-E x) / ∑ j : Λ, Real.exp (-E j))
          * Real.log ((Real.exp (-E x) / ∑ j : Λ, Real.exp (-E j))
            / (Real.exp (φ x) * (Real.exp (-E x) / ∑ j : Λ, Real.exp (-E j))
              / ∑ y : Λ, Real.exp (φ y) * (Real.exp (-E y) / ∑ j : Λ, Real.exp (-E j)))) := by
      show ∑ x : Λ, A.gibbsMass x * Real.log (A.gibbsMass x
        / (Real.exp (φ x) * A.gibbsMass x / ∑ y : Λ, Real.exp (φ y) * A.gibbsMass y)) = _
      exact Finset.sum_congr rfl fun x _ => by
        simp only [hμ]
    rw [hcgf, hExp, hrel] at hkl
    rw [hcgf, hExp] at hjen
    exact ⟨hkl, hjen⟩
  · intro X Y _ _ f g hf hg
    have hlaw := A.gravity_defect f g hf hg
    have hiff := A.gravity_defect_eq_zero_iff f g hf hg
    have hdef : A.gravityDefect f g hf hg
        = (Real.log (∑ p : {p : X × Y // f p.1 = g p.2}, Real.exp (-E (f p.1.1)))
            + Real.log (∑ k : Λ, Real.exp (-E k)))
          - (Real.log (∑ x : X, Real.exp (-E (f x)))
            + Real.log (∑ y : Y, Real.exp (-E (g y)))) := by
      show (Real.log (A.couple f g hf hg).partFn + Real.log A.partFn)
          - (Real.log (A.lift f hf).partFn + Real.log (A.lift g hg).partFn) = _
      have hc : (A.couple f g hf hg).partFn
          = ∑ p : {p : X × Y // f p.1 = g p.2}, Real.exp (-E (f p.1.1)) := by
        show ∑' p : {p : X × Y // f p.1 = g p.2}, Real.exp (-E (f p.1.1)) = _
        exact tsum_fintype _
      have hlf : (A.lift f hf).partFn = ∑ x : X, Real.exp (-E (f x)) := tsum_fintype _
      have hlg : (A.lift g hg).partFn = ∑ y : Y, Real.exp (-E (g y)) := tsum_fintype _
      rw [hc, hZ, hlf, hlg]
    have hcov : A.gibbsCov (Meno.fiberCount f) (Meno.fiberCount g)
        = ∑ d : Λ, ((Nat.card {x : X // f x = d} : ℝ) * (Nat.card {y : Y // g y = d} : ℝ))
            * (Real.exp (-E d) / ∑ j : Λ, Real.exp (-E j))
          - (∑ d : Λ, (Nat.card {x : X // f x = d} : ℝ)
              * (Real.exp (-E d) / ∑ j : Λ, Real.exp (-E j)))
            * (∑ d : Λ, (Nat.card {y : Y // g y = d} : ℝ)
              * (Real.exp (-E d) / ∑ j : Λ, Real.exp (-E j))) := by
      unfold SectorAction.gibbsCov
      rw [hExp, hExp, hExp]
      rfl
    have hmf : A.gibbsExpect (Meno.fiberCount f)
        = ∑ d : Λ, (Nat.card {x : X // f x = d} : ℝ)
            * (Real.exp (-E d) / ∑ j : Λ, Real.exp (-E j)) := hExp _
    have hmg : A.gibbsExpect (Meno.fiberCount g)
        = ∑ d : Λ, (Nat.card {y : Y // g y = d} : ℝ)
            * (Real.exp (-E d) / ∑ j : Λ, Real.exp (-E j)) := hExp _
    have hmfg : A.gibbsExpect (Meno.fiberCount f * Meno.fiberCount g)
        = ∑ d : Λ, ((Nat.card {x : X // f x = d} : ℝ) * (Nat.card {y : Y // g y = d} : ℝ))
            * (Real.exp (-E d) / ∑ j : Λ, Real.exp (-E j)) := hExp _
    rw [hdef, hmfg, hmf, hmg] at hlaw
    rw [hdef, hcov] at hiff
    exact ⟨hlaw, hiff⟩

open Classical in
theorem symmetric_choice_and_self_reference :
    (∀ (Γ : Type) {S Y : Type} [Group Γ] [MulAction Γ S] [MulAction Γ Y]
      (p : S → Y), (∀ (g : Γ) x, p (g • x) = g • p x) →
      ((∃ s : Y → S, (∀ y, p (s y) = y) ∧ ∀ (g : Γ) y, s (g • y) = g • s y) ↔
        ∀ y, ∃ x, p x = y ∧ ∀ g ∈ stabilizer Γ y, g • x = x)) ∧
    (∀ (Γ : Type) {S Y : Type} [Group Γ] [MulAction Γ S] [MulAction Γ Y]
      [Fintype S] (p : S → Y) (y : Y) (μ : S → ℝ),
      (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) → (∀ x, μ x ≠ 0 → p x = y) →
      (∀ g ∈ stabilizer Γ y, ∀ x, μ (g • x) = μ x) →
      Real.log (sInf {k : ℕ | ∃ x : S, p x = y ∧
          k = (Finset.univ.filter fun z : S => ∃ g ∈ stabilizer Γ y, g • x = z).card} : ℕ)
        ≤ -∑ x : S, μ x * Real.log (μ x)) ∧
    (∀ (Γ : Type) {S Y : Type} [Group Γ] [MulAction Γ S] [MulAction Γ Y]
      [Fintype S] (p : S → Y), (∀ (g : Γ) x, p (g • x) = g • p x) →
      ∀ (y : Y) (μ : S → ℝ),
      (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) → (∀ x, μ x ≠ 0 → p x = y) →
      let orb : S → Finset S := fun x =>
        Finset.univ.filter fun z : S => ∃ g ∈ stabilizer Γ y, g • x = z
      let avg : S → ℝ := fun x => (∑ z ∈ orb x, μ z) / (orb x).card
      let H : (S → ℝ) → ℝ := fun ν => -∑ x : S, ν x * Real.log (ν x)
      Real.log (sInf {k : ℕ | ∃ x : S, p x = y ∧ k = (orb x).card} : ℕ)
        ≤ H μ + (H avg - H μ)) ∧
    (∀ (A : Type), ¬ ∃ e : A → (A → ZMod 2), Function.Surjective e) ∧
    (∀ (A : Type) [Fintype A] [Nonempty A],
      Real.log (Nat.card A) < Real.log (Nat.card (A → ZMod 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Γ S Y _ _ _ p hp
    exact Meno.exists_equivariant_section_iff Γ p hp
  · intro Γ S Y _ _ _ _ p y μ hnn hsum hsupp hinv
    have h := Meno.symmetricChoicePrice_le_shannonEntropy (Γ := Γ) (p := p) (y := y)
      ⟨hnn, hsum, hsupp, hinv⟩
    have hset :
        {k : ℕ | ∃ x : S, p x = y ∧
          k = (Finset.univ.filter fun z : S => ∃ g ∈ stabilizer Γ y, g • x = z).card}
        = {k : ℕ | ∃ x : S, p x = y ∧ (Meno.stabOrbit Γ y x).card = k} := by
      ext k
      simp only [Set.mem_ofPred_eq, Meno.stabOrbit, eq_comm]
    simpa only [Meno.symmetricChoicePrice, Meno.orbitFloor, Meno.shannonEntropy, hset] using h
  · intro Γ S Y _ _ _ _ p hp y μ hnn hsum hsupp
    have h := Meno.symmetricChoicePrice_le_entropy_add_asymmetry (Γ := Γ) hp hnn hsum hsupp
    have hset :
        {k : ℕ | ∃ x : S, p x = y ∧
          k = (Finset.univ.filter fun z : S => ∃ g ∈ stabilizer Γ y, g • x = z).card}
        = {k : ℕ | ∃ x : S, p x = y ∧ (Meno.stabOrbit Γ y x).card = k} := by
      ext k
      simp only [Set.mem_ofPred_eq, Meno.stabOrbit, eq_comm]
    simpa only [Meno.symmetricChoicePrice, Meno.orbitFloor, Meno.asymmetry,
      Meno.symmetrize, Meno.shannonEntropy, Meno.stabOrbit, hset] using h
  · intro A
    exact Meno.no_self_enumeration A
  · intro A _ _
    have h := Meno.log_card_lt_descriptionCost (fun _ : A => (0 : ZMod 2))
    rwa [Meno.descriptionCost_eq] at h

theorem decoding_distance_and_newton_zero :
    (∀ {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
      [DecidableEq V] [DecidableEq E]
      (src tgt : E → V) (face : F → (E → ℤ)),
      (∀ i v, ∑ e : E, ((if tgt e = v then (1 : ℤ) else 0)
          - (if src e = v then (1 : ℤ) else 0)) * face i e = 0) →
      ∀ (R : Type) [CommRing R] [DecidableEq R] (t : ℕ),
        let grad : (V → R) → (E → R) := fun φ e => φ (tgt e) - φ (src e)
        let σ : (E → R) → (F → R) := fun ω i => ∑ e : E, ω e * (face i e : R)
        (∃ D : (F → R) → (E → R),
          (∀ c, σ (D (σ c)) = σ c) ∧ D 0 = 0 ∧
          ∀ s : E → R, hammingNorm s ≤ t → ∃ φ : V → R, s - D (σ s) = grad φ) ↔
        (∀ c : E → R, σ c = 0 → (¬ ∃ φ : V → R, c = grad φ) → 2 * t < hammingNorm c)) ∧
    (∀ {f f' : ℂ → ℂ} {z₀ c : ℂ} {ρ q : ℝ}, 0 < ρ → q < 1 → c ≠ 0 →
      (∀ z ∈ closedBall z₀ ρ, HasDerivAt f (f' z) z) →
      (∀ z ∈ closedBall z₀ ρ, ‖f' z - c‖ ≤ q * ‖c‖) →
      ‖f z₀‖ ≤ (1 - q) * ρ * ‖c‖ →
      ∃ z ∈ closedBall z₀ ρ, f z = 0) := by
  refine ⟨?_, ?_⟩
  · intro V E F _ _ _ _ _ src tgt face hface R _ _ t
    let G : Meno.IncidenceGraph := { V := V, E := E, src := src, tgt := tgt }
    let X : Meno.TwoComplex G :=
      { Faces := F, face := face, face_mem := fun i => G.mem_cycleLattice.mpr (hface i) }
    have h0 : (0 : G.E → R) ∈ {s : G.E → R | hammingNorm s ≤ t} := by
      simp [hammingNorm_zero]
    have hsynEq : ∀ ω : E → R, X.syndrome R ω = fun i => ∑ e : E, ω e * (face i e : R) :=
      fun _ => rfl
    have hgradEq : ∀ φ : V → R, G.gradLin R φ = fun e => φ (tgt e) - φ (src e) :=
      fun _ => rfl
    have hlaw := X.decodable_iff R t
    constructor
    · rintro ⟨D, hsyn, hD0, hex⟩
      let dec : X.Decoder R := ⟨D, fun c => by simpa only [hsynEq] using hsyn c, hD0⟩
      have hcl : Meno.StepClosed
          (Meno.noisyStep (LinearMap.id (R := R)) (dec.residualSet {s | hammingNorm s ≤ t}))
          (X.exactR R).mkQ (X.exactR R).mkQ := by
        rw [dec.corrected_closed_iff _ h0]
        intro s hs
        obtain ⟨φ, hφ⟩ := hex s hs
        exact ⟨φ, by simpa only [hgradEq, TwoComplex.Decoder.residual, hsynEq] using hφ.symm⟩
      have hr := hlaw.mp ⟨dec, hcl⟩
      intro c hc hng
      refine hr c (LinearMap.mem_ker.mpr (by simpa only [hsynEq] using hc)) ?_
      rintro ⟨φ, hφ⟩
      exact hng ⟨φ, by simpa only [hgradEq] using hφ.symm⟩
    · intro hd
      have hd' : ∀ c ∈ X.cocyclesR R, c ∉ LinearMap.range (G.gradLin R) →
          2 * t < hammingNorm c := by
        intro c hc hng
        refine hd c (by simpa only [hsynEq] using LinearMap.mem_ker.mp hc) ?_
        rintro ⟨φ, hφ⟩
        exact hng ⟨φ, by simpa only [hgradEq] using hφ.symm⟩
      obtain ⟨dec, hcl⟩ := hlaw.mpr hd'
      have hres := (dec.corrected_closed_iff _ h0).mp hcl
      refine ⟨dec.decode, fun c => by simpa only [hsynEq] using dec.syndrome_decode c,
        dec.decode_zero, fun s hs => ?_⟩
      obtain ⟨φ, hφ⟩ := hres s hs
      exact ⟨φ, by simpa only [hgradEq, TwoComplex.Decoder.residual, hsynEq] using hφ.symm⟩
  · intro f f' z₀ c ρ q hρ hq hc hf hder hval
    exact Meno.exists_zero_of_newton hρ hq hc hf hder hval

end Headline
