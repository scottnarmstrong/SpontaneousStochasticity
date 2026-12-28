module

public import SpontaneousStochasticity.Endpoint.DistributionMollifier
public import SpontaneousStochasticity.Interfaces.Killedgraph
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.MemLocalSobolev
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Viscous.Assembly.Law

/-! # Subcritical flux and endpoint rigidity interfaces -/

public section

namespace SpontaneousStochasticity.Interfaces.Domain

open Filter Homogenization LineDeriv MeasureTheory TemperedDistribution TopologicalSpace
open scoped ComplexInnerProductSpace Distributions SchwartzMap Topology

/-- The domains of the generator: the whole space or a centered triadic cube. -/
@[expose] def isScalarGeneratorDomainSet {d : ℕ} (G : Opens (Vec d)) : Prop :=
  G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M

/-- The generator resolvent is unique. -/
@[expose] def domainResolventExistsUniqueStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d),
    IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L →
    ∀ (j : A) (G : Opens (Vec d)), isScalarGeneratorDomainSet G →
      ∀ f, ∃! u, Killedgraph.isKilledGraphResolvent (L j) G 1 f u

/-- The vector Bessel norm of the distributional gradient, using the sum of the squared
component norms. -/
@[expose] noncomputable def hasDomainGradientSobolevNormLE {d : ℕ} (s : ℝ)
    (w : Vec d → ℝ) (C : ℝ) : Prop :=
  let E := EuclideanSpace ℝ (Fin d)
  let L2 := Lp ℂ 2 (volume : Measure E)
  ∃ (v : L2) (Dv : Fin d → L2),
    (∀ᵐ x ∂(volume : Measure E), v x = Complex.ofReal (w (WithLp.ofLp x))) ∧
    (∀ i, besselPotential E ℂ s
      (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistribution v)) =
        Lp.toTemperedDistribution (Dv i)) ∧
    Real.sqrt (∑ i, ‖Dv i‖ ^ 2) ≤ C

/-- Sobolev pairing of the localized gradient with the transposed stream times
the test. The two Bessel potentials have opposite orders. -/
@[expose] noncomputable def hasDomainFluxPairing {d : ℕ} (theta : ℝ)
    (kappa : Vec d → Mat d) (u zeta : Vec d → ℝ)
    (psi : EuclideanSpace ℝ (Fin d) → Fin d → ℂ) (value : ℂ) : Prop :=
  let E := EuclideanSpace ℝ (Fin d)
  let L2 := Lp ℂ 2 (volume : Measure E)
  ∃ (w : L2) (D b B : Fin d → L2),
    (∀ᵐ x ∂(volume : Measure E), w x =
      Complex.ofReal (zeta (WithLp.ofLp x) * u (WithLp.ofLp x))) ∧
    (∀ i,
      besselPotential E ℂ (-theta)
        (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistribution w)) =
          Lp.toTemperedDistribution (D i) ∧
      (∀ᵐ x ∂(volume : Measure E), b i x =
        ∑ k, Complex.ofReal (kappa (WithLp.ofLp x) k i) * psi x k) ∧
      besselPotential E ℂ theta (Lp.toTemperedDistribution (b i)) = Lp.toTemperedDistribution (B i)) ∧
    value = ∑ i, ⟪D i, B i⟫

/-- The product of the distributional flux with a compact cutoff, in local H⁻ᶿ. -/
@[expose] noncomputable def isLocalizedDomainFlux {d : ℕ} {G : Opens (Vec d)} (theta : ℝ)
    (kappa : Vec d → Mat d) (u : Vec d → ℝ) (eta : 𝓓(G, ℝ))
    (J : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) : Prop :=
  let E := EuclideanSpace ℝ (Fin d)
  (∀ i, ∃ v : Lp ℂ 2 (volume : Measure E),
    besselPotential E ℂ (-theta) (J i) = Lp.toTemperedDistribution v) ∧
  ∀ zeta : 𝓓(G, ℝ), tsupport (⇑eta) ⊆ interior {x | zeta x = 1} →
    ∀ (i : Fin d) (phi : 𝓢(E, ℂ)),
      hasDomainFluxPairing theta kappa u (⇑zeta)
        (fun x k => if k = i then Complex.ofReal (eta (WithLp.ofLp x)) * phi x else 0)
        (J i phi)

/-- Cutoff independence and local negative Sobolev regularity of the flux. -/
@[expose] noncomputable def domainFluxLocalityStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hg0 : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg0.1, hg0.2.trans gamma0.2.2⟩
        ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
          (L : A → Vec d → PathLaw d),
          IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L →
          ∃ (B : Set (ShellSequence d)) (hBA : B ⊆ A),
            SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
            ∀ j, ∀ hj : j ∈ B,
              let k : A := ⟨j, hBA hj⟩
              let kappa := anchoredStream hg ⟨j, hAreg k.2⟩
              ∀ (G : Opens (Vec d)), isScalarGeneratorDomainSet G →
                ∀ f u, Killedgraph.isKilledGraphResolvent (L k) G 1 f u →
                  ∀ theta : ℝ, gamma / 2 < theta → theta < gamma →
                    (∀ psi : 𝓓(G, EuclideanSpace ℝ (Fin d)),
                      ∃ value : ℂ, ∀ zeta : 𝓓(G, ℝ),
                        tsupport (⇑psi) ⊆ interior {x | zeta x = 1} →
                        hasDomainFluxPairing theta kappa (⇑u) (⇑zeta)
                          (fun x i => Complex.ofReal (psi (WithLp.ofLp x) i)) value) ∧
                    ∀ eta : 𝓓(G, ℝ), ∃! J, isLocalizedDomainFlux theta kappa (⇑u) eta J

/-- The localized flux exists and is unique. -/
@[expose] noncomputable def localizedDomainFluxExistsUniqueStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hg0 : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg0.1, hg0.2.trans gamma0.2.2⟩
        ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
          (L : A → Vec d → PathLaw d),
          IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L →
          ∃ (B : Set (ShellSequence d)) (hBA : B ⊆ A),
            SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
            ∀ j, ∀ hj : j ∈ B,
              let k : A := ⟨j, hBA hj⟩
              let kappa := anchoredStream hg ⟨j, hAreg k.2⟩
              ∀ (G : Opens (Vec d)), isScalarGeneratorDomainSet G →
                ∀ f u, Killedgraph.isKilledGraphResolvent (L k) G 1 f u →
                  ∀ theta : ℝ, gamma / 2 < theta → theta < gamma →
                    ∀ eta : 𝓓(G, ℝ), ∃! J, isLocalizedDomainFlux theta kappa (⇑u) eta J

/-- Distributional divergence and subcritical gradient bounds. The cube
constant is random. -/
@[expose] noncomputable def domainIStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hg0 : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg0.1, hg0.2.trans gamma0.2.2⟩
        ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
          (L : A → Vec d → PathLaw d),
          IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L →
          ∃ (B : Set (ShellSequence d)) (hBA : B ⊆ A),
            SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
            ∀ j, ∀ hj : j ∈ B,
              let k : A := ⟨j, hBA hj⟩
              let kappa := anchoredStream hg ⟨j, hAreg k.2⟩
              (∀ (G : Opens (Vec d)), isScalarGeneratorDomainSet G →
                ∀ f u, Killedgraph.isKilledGraphResolvent (L k) G 1 f u →
                  ∀ (theta : ℝ), gamma / 2 < theta → theta < gamma →
                    ∀ (phi zeta : 𝓓(G, ℝ)), tsupport (⇑phi) ⊆ interior {x | zeta x = 1} →
                      hasDomainFluxPairing theta kappa (⇑u) (⇑zeta)
                        (fun x i => Complex.ofReal (fderiv ℝ (⇑phi) (WithLp.ofLp x) (basisVec i)))
                        (Complex.ofReal (-(∫ x in (G : Set (Vec d)), (u x - f x) * phi x)))) ∧
              (∀ s : ℝ, s < 1 - gamma / 2 → ∀ zeta : 𝓓((⊤ : Opens (Vec d)), ℝ),
                ∃ C : ℝ, 0 ≤ C ∧ ∀ G : Opens (Vec d), isScalarGeneratorDomainSet G →
                  tsupport (⇑zeta) ⊆ (G : Set (Vec d)) →
                  ∀ f u, Killedgraph.isKilledGraphResolvent (L k) G 1 f u →
                    hasDomainGradientSobolevNormLE (s - 1) (fun x => zeta x * u x) (C * ‖f‖)) ∧
              ∀ (M : ℕ+) (s : ℝ), s < 1 - gamma / 2 →
                let G := triadicCube d M
                ∃ C : ℝ, 0 ≤ C ∧ ∀ f u, Killedgraph.isKilledGraphResolvent (L k) G 1 f u →
                  hasDomainGradientSobolevNormLE (s - 1)
                    ((G : Set (Vec d)).indicator (⇑u)) (C * ‖f‖)

/-- The commutator integral on a compact test, using cutoffs equal to one near its support. -/
@[expose] noncomputable def domainCommutatorIntegral {d : ℕ}
    (kappa : Vec d → Mat d) (u chi eta : Vec d → ℝ)
    (J : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (n : ℕ) : ℝ :=
  let D := fun x : EuclideanSpace ℝ (Fin d) => fun i =>
    fderiv ℝ (Endpoint.dyadicSmooth n
      (fun y : EuclideanSpace ℝ (Fin d) => eta (WithLp.ofLp y) * u (WithLp.ofLp y))) x
      (EuclideanSpace.single (𝕜 := ℝ) i 1)
  ∫ x : EuclideanSpace ℝ (Fin d), chi (WithLp.ofLp x) *
    vecDot ((fun i => (Endpoint.dyadicSmoothDistribution n (J i) x).re) -
      matVecMul (kappa (WithLp.ofLp x)) (D x)) (D x)

/-- Endpoint commutator vanishing and the resulting distributional rigidity. -/
@[expose] noncomputable def domainIiStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hg0 : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg0.1, hg0.2.trans gamma0.2.2⟩
        ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
          (L : A → Vec d → PathLaw d),
          IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L →
          ∃ (B : Set (ShellSequence d)) (hBA : B ⊆ A),
            SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
            ∀ j, ∀ hj : j ∈ B,
              let k : A := ⟨j, hBA hj⟩
              let kappa := anchoredStream hg ⟨j, hAreg k.2⟩
              ∀ (G : Opens (Vec d)), isScalarGeneratorDomainSet G →
                ∀ f u, Killedgraph.isKilledGraphResolvent (L k) G 1 f u → ∀ U : Opens (Vec d), U ≤ G →
                  let vanishes :=
                    ∀ (chi : 𝓓(U, ℝ)), (∀ x, 0 ≤ chi x) →
                      ∀ (eta : 𝓓(G, ℝ)), tsupport (⇑chi) ⊆ interior {x | eta x = 1} →
                        ∀ J, isLocalizedDomainFlux (3 * gamma / 4) kappa (⇑u) eta J →
                          Tendsto (domainCommutatorIntegral kappa (⇑u) (⇑chi) (⇑eta) J) atTop (𝓝 0)
                  (MemLocalSobolev (1 - gamma / 2) U (⇑u) → vanishes) ∧
                  (vanishes →
                    ∀ psi : 𝓓(U, EuclideanSpace ℝ (Fin d)),
                      (∫ x in (U : Set (Vec d)), u x *
                        (∑ i, (fderiv ℝ (⇑psi) x (basisVec i)) i)) = 0)

end SpontaneousStochasticity.Interfaces.Domain
