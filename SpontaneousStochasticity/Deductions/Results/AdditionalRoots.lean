module

public import SpontaneousStochasticity.Deductions.Results.Yaglom
public import SpontaneousStochasticity.Deductions.Results.Gaussian
public import SpontaneousStochasticity.Deductions.Angular.Main
public import SpontaneousStochasticity.Deductions.Mass.Main
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianCstar
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianZeroShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsGaussianZeroShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Statements.Defs.Yaglom.DilatedWindow
public import SpontaneousStochasticity.Statements.Defs.Yaglom.HasWeakDivergence
public import SpontaneousStochasticity.Statements.Defs.Yaglom.HolderExponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsBalance
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsCurrentPair
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsFluxLimit
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsLocalDissipation
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsLocalField
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsWholeSpaceWeakResolvent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.NonconstantOnComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.NormalComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.OccupationVariance
public import SpontaneousStochasticity.Statements.Defs.Yaglom.OddNormalComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.RightZero
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SphereMean
public import SpontaneousStochasticity.Statements.Defs.Yaglom.TotalDissipation
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WindowBuffer
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WindowSup

/-! # Gaussian shell and Yaglom statements -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity.Deductions.Results

section Gaussian

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open SpontaneousStochasticity.Gaussian
open scoped ContDiff

/-- Existence and uniqueness of the Gaussian zero-shell law. -/
theorem existsUnique_gaussianZeroShellLaw {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    ∃! mu : ProbabilityMeasure (ShellField d), IsGaussianZeroShellLaw d a psi mu :=
  gaussianUnique hpsi a

/-- Characterization of `gaussianZeroShellLaw`. -/
theorem isGaussianZeroShellLaw_gaussianZeroShellLaw {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    IsGaussianZeroShellLaw d a psi (gaussianZeroShellLaw d a psi) :=
  gaussianCharacterization hpsi a

/-- The Gaussian example: for every admissible profile and every small amplitude, the Gaussian shells satisfy the
standing shell-law assumptions, with `c* = gaussianCstar d a psi`, for every `gamma ∈ (0, 1/4]`. -/
theorem shellLaw_gaussianShellLaw (d : ℕ) (hd : 2 ≤ d) (psi : Vec d → ℝ)
    (hpsi : IsShellProfile d psi) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a : ℝ, 0 < a → a ≤ a0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ (1 : ℝ) / 4 →
        ShellLaw d gamma (gaussianCstar d a psi) (gaussianShellLaw d gamma a psi) :=
  gaussianShell d hd psi hpsi

/-- Non-vacuity of the standing shell-law assumptions: in every dimension `d ≥ 2` there is `c0 > 0` such that
every `c* ∈ (0, c0]` and every `gamma ∈ (0, 1/4]` admit a shell law. -/
theorem exists_shellLaw (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ (1 : ℝ) / 4 →
        ∃ P : ProbabilityMeasure (ShellSequence d), ShellLaw d gamma cstar P :=
  shellLawExists d hd

end Gaussian

section Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution SpontaneousStochasticity.Yaglom
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The value of the current on a test supported in a compact set does not depend on the Sobolev order or on the cutoff used
to compute it. -/
theorem isCurrentPair_unique {d : ℕ} {G : Opens (Vec d)} (gamma : ℝ) (k : Vec d → Mat d)
    (u : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) (K : Set (Vec d)) (_hK : IsCompact K)
    (psi : Vec d → Vec d) (a a' : ℝ) :
    IsCurrentPair gamma k u K psi a → IsCurrentPair gamma k u K psi a' → a = a' :=
  SpontaneousStochasticity.Yaglom.isCurrentPair_unique_proof gamma k u K _hK psi a a'

/-- The two-point balance for the stationary scalar of a smooth stream and of the model (Lemma
12.1). -/
theorem twoPointBalance (d : ℕ) (_hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (lam nu : PosReal) (f : WholeL2 d) :
    (∀ h : SmoothStream d, ∃! w : H1Pair d, IsSmoothResolvent h nu lam f w) ∧
    (∀ h w, IsSmoothResolvent h nu lam f w → ∀ r : PosReal,
      (∀ e : UnitSphere d, Integrable (smoothFluxDensity h w.1 r e)) ∧
      Integrable (fun e : UnitSphere d => ∫ x, smoothFluxDensity h w.1 r e x) (directionMeasure d) ∧
      IsBalance nu lam f w r (smoothFlux h w.1 r)) ∧
    ∃ Y : OmegaReg d gamma → PosReal → ℝ,
      (∀ r, Measurable (fun j => Y j r)) ∧
      ∀ j : OmegaReg d gamma, ∃! w : H1Pair d,
        IsWholeSpaceWeakResolvent hg j nu lam.1 f w ∧
        let k := fun x => -anchoredStream hg j x
        (∀ h : ℕ → SmoothStream d, Approximates h k →
          ∃ wSeq : ℕ → H1Pair d, (∀ n, IsSmoothResolvent (h n) nu lam f (wSeq n)) ∧
            Tendsto wSeq atTop (𝓝 w)) ∧
        (∀ r, IsFluxLimit k nu lam f r (Y j r) ∧ IsBalance nu lam f w r (Y j r)) ∧
        Tendsto (fun r : PosReal => Y j r / r.1) rightZero (𝓝 0) :=
  Balance.twoPointBalance smoothBalance dissResolvent d _hd gamma hg lam nu f

/-- Yaglom's law for the damped stationary scalar (Theorem 12.2). -/
theorem yaglomGlobal (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → PosReal → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ (B : Set (ShellSequence d)), B ⊆ A ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ k : A, (k.1 = j ∨ k.1 = ShellField.negateSequence j) →
          ∀ lam : PosReal, ∀ f : WholeL2 d, f ≠ 0 →
          ∃ (u : WholeL2 d) (w : PosReal → H1Pair d) (Y : PosReal → PosReal → ℝ),
            HasPathGeneratorValue (L k) ⊤ u (lam.1 • u - f) ∧
            (∀ u' : WholeL2 d, HasPathGeneratorValue (L k) ⊤ u' (lam.1 • u' - f) → u' = u) ∧
            (∀ nu, IsWholeSpaceWeakResolvent hg ⟨k.1, hAreg k.2⟩ nu lam.1 f (w nu)) ∧
            (∀ nu r, IsFluxLimit (fun x => -anchoredStream hg ⟨k.1, hAreg k.2⟩ x) nu lam f r (Y nu r)) ∧
            let D := totalDissipation u (lam.1 • u - f)
            let V := occupationVariance (L k) lam f
            Integrable (fun x => f x * u x) ∧ Integrable (fun x => u x * (lam.1 • u - f) x) ∧
            (∀ᵐ x ∂volume,
              (∀ᵐ p : ContinuousPath (Vec d) ∂(L k x).toMeasure,
                IntegrableOn (fun t : ℝ => Real.exp (-lam.1 * t) * f (p t.toNNReal)) (Set.Ici 0)) ∧
              Integrable (occupationIntegral Set.univ lam.1 (⇑f)) (L k x).toMeasure ∧
              Integrable (fun p => (occupationIntegral Set.univ lam.1 (⇑f) p)^2)
                (L k x).toMeasure) ∧
            Integrable V ∧ D = scalarProduct (⇑f) (⇑u) - lam.1 * ‖u‖^2 ∧
            Tendsto (fun nu => nu.1 * ‖(w nu).2‖^2) rightZero (𝓝 D) ∧
            D = lam.1 * (∫ x, V x) ∧ 0 < D ∧
            (∃ Y0 : PosReal → ℝ, (∀ r, Tendsto (fun nu => Y nu r) rightZero (𝓝 (Y0 r))) ∧
              Tendsto (fun r => Y0 r / r.1) rightZero (𝓝 (-(4 / (d : ℝ)) * D))) ∧
            ∀ R : PosReal → PosReal, Tendsto R rightZero rightZero →
              Tendsto (fun nu => (R nu).1 / Real.sqrt nu.1) rightZero atTop →
              Tendsto (fun nu => Y nu (R nu) / (R nu).1) rightZero (𝓝 (-(4 / (d : ℝ)) * D)) :=
  Balance.yaglomGlobal smoothBalance dissResolvent resolventDissipation d _hd cstar _hcstar
    dissInvarianceIi dissipationIi twoPointBalanceTranslated

/-- Yaglom's law in a window at zero viscosity (Theorem 12.3). -/
theorem yaglomLocal (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → PosReal → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ (B : Set (ShellSequence d)), B ⊆ A ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ k : A, (k.1 = j ∨ k.1 = ShellField.negateSequence j) →
          let K := anchoredStream hg ⟨k.1, hAreg k.2⟩
          ∀ G : Opens (Vec d), (G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M) →
          ∀ u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d))), HasPathGeneratorValue (L k) G u v →
          ∀ chi : 𝓓(G, ℝ), (∀ x, 0 ≤ chi x) → ∀ r0 : PosReal, WindowBuffer chi r0 →
          ∃ (D : ℝ) (F : SepBall d r0 → EVec d) (g : SepBall d r0 → ℝ),
            IsLocalDissipation gamma K u v chi D ∧ IsLocalField gamma K u v chi r0 F g ∧
            HasWeakDivergence F g ∧
            (∀ beta : ℝ, 0 < beta → beta < 1 - gamma → HolderExponent F beta ∧ HolderExponent g beta) ∧
            (let z : SepBall d r0 := ⟨0, by simpa [SepBall] using r0.2⟩
             F z = 0 ∧ g z = D ∧ 0 ≤ D) ∧
            (∀ eps : ℝ, 0 < eps → ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : PosReal) (hr : r.1 < r0.1),
              Integrable (normalComponent hr F) (directionMeasure d) ∧
              Integrable (oddNormalComponent hr F) (directionMeasure d) ∧
              |sphereMean (normalComponent hr F) - (r.1 / (d : ℝ)) * D| ≤
                C * Real.rpow r.1 (2 - gamma - eps) ∧
              |sphereMean (oddNormalComponent hr F) + (4 * r.1 / (d : ℝ)) * D| ≤
                4 * C * Real.rpow r.1 (2 - gamma - eps)) ∧
            (NonconstantOnComponent u chi → 0 < D) :=
  Angular.yaglomLocal localDissipation angularFlux d _hd cstar _hcstar

/-- The total mass of the local dissipation (Proposition 12.5). -/
theorem yaglomMass (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → PosReal → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ (B : Set (ShellSequence d)), B ⊆ A ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ k : A, (k.1 = j ∨ k.1 = ShellField.negateSequence j) →
          let K := anchoredStream hg ⟨k.1, hAreg k.2⟩
          ∀ u v : WholeL2 d, HasPathGeneratorValue (L k) ⊤ u v →
          Integrable (fun x => u x * v x) ∧
          ∀ chi : 𝓓((⊤ : Opens (Vec d)), ℝ), (∀ x, 0 ≤ chi x) →
          ∃ D : ℝ, IsLocalDissipation gamma K u v chi D ∧
            0 ≤ D ∧ D ≤ windowSup chi * totalDissipation u v ∧
            ((∀ x, chi x ≤ 1) → (∀ᶠ x in 𝓝 0, chi x = 1) →
              ∃ DR JR : PosReal → ℝ,
                (∀ R : PosReal,
                  let chiR := dilatedWindow chi R
                  IsLocalDissipation (G := ⊤) gamma K u v chiR (DR R) ∧
                  IsCurrentPair (G := ⊤) gamma K u (tsupport (⇑chiR))
                    (windowGrad chiR (⇑u)) (JR R)) ∧
                Tendsto DR (Filter.comap Subtype.val atTop) (𝓝 (totalDissipation u v)) ∧
                Tendsto JR (Filter.comap Subtype.val atTop) (𝓝 0)) :=
  Mass.yaglomMass localDissipation dissResolvent streamBounds.2 d _hd cstar _hcstar

end Yaglom

end SpontaneousStochasticity.Deductions.Results
