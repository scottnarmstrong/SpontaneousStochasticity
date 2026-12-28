module

public import SpontaneousStochasticity.PathResults.Interfaces.Cubes
public import SpontaneousStochasticity.Sharp.Flip.Density

/-! # The complex first variation of the displacement characteristic function -/

public section

namespace SpontaneousStochasticity.PathResults

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

/-- Samples on which both viscous laws in Lemma 9.8 are defined. -/
@[expose] def regularPair (d : ℕ) (γ : ℝ) : Set (ShellSequence d) :=
  OmegaReg d γ ∩ flipZero ⁻¹' OmegaReg d γ

/-- Characteristic value of the displacement, with the starting point subtracted. -/
@[expose] def characteristic (i : Fin d) (n R : ℝ) (t : ℝ≥0)
    (L : Vec d → PathLaw d) (x : Vec d) : ℂ :=
  ∫ w, Complex.exp (Complex.I * ↑(n * (w t i - x i) / R)) ∂(L x).toMeasure

/-- The spatial integrand averaged on the left of Lemma 9.8. -/
@[expose] def responseData (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (i : Fin d) (n R : ℝ) (t : ℝ≥0) (ν : Ioi (0 : ℝ))
    (j : regularPair d γ) (x : Vec d) : ℂ :=
  let Z := characteristic i n R t
  let L := livePathLawFor hd hg ⟨j.1, j.2.1⟩ ν
  let L' := livePathLawFor hd hg ⟨flipZero j.1, j.2.2⟩ ν
  (Flip.density (R^2) x : ℂ) * (Z L x - Z L' x)

/-- The integrand in the order time, terminal point, initial point. -/
@[expose] def variationKernel (i : Fin d) (n R t : ℝ) (j : ShellSequence d)
    (s : ℝ) (y x : Vec d) : ℂ :=
  (↑(Real.exp (-(n^2) * (1-s/t)) * Flip.density (R^2) x *
    Flip.density (s * (R^2/t)) (y-x)) : ℂ) *
    Complex.exp (Complex.I * ↑(n * (y i - x i) / R)) * ↑(drift j y i)

/-- The complex linear response of Lemma 9.8. Only positive heat times
enter the integral, so the kernel at time zero is immaterial. -/
@[expose] def firstVariation (i : Fin d) (n R t : ℝ) (j : ShellSequence d) : ℂ :=
  2 * Complex.I * (n : ℂ) / R *
    ∫ s in Ioc 0 t, ∫ y, ∫ x, variationKernel i n R t j s y x

/-- Absolute integrability at all three levels of the response formula. -/
@[expose] def variationIntegrable (i : Fin d) (n R t : ℝ) (j : ShellSequence d) : Prop :=
  let K := variationKernel i n R t j
  Integrable (fun p : ℝ × Vec d × Vec d => K p.1 p.2.1 p.2.2)
    ((volume.restrict (Ioc 0 t)).prod (volume.prod volume)) ∧
  (∀ᵐ s ∂volume.restrict (Ioc 0 t), (∀ᵐ y, Integrable (K s y)) ∧
    Integrable (fun y => ∫ x, K s y x)) ∧
  IntegrableOn (fun s => ∫ y, ∫ x, K s y x) (Ioc 0 t)

/-- First-order integrand of the killed pairing in Step 2 of Lemma 9.8. -/
@[expose] def killedVariation (j : ShellSequence d) (l a t : ℝ) (f g : Wave d)
    (s : ℝ) (x : Vec d) : ℂ :=
  let H := dirichletHeat 0 l a
  H g s x * fderiv ℝ (H f (t-s)) x (drift j x)

/-- Smooth functions vanishing on the faces, with unit bounds on the data
used in the elliptic variation. Their support may meet the faces. -/
@[expose] def boundaryWave (Q : Set (Vec d)) (f : Wave d) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ x ∈ closure Q, x ∉ Q → f x = 0) ∧
  ∀ x ∈ Q, ‖f x‖ ≤ 1 ∧ ‖fderiv ℝ f x‖ ≤ 1 ∧ ‖lap f x‖ ≤ 1

/-- Step 2 of Lemma 9.8. The difference of Green pairings has a linear
velocity term, with an error uniform in both smooth Dirichlet tests. -/
@[expose] def greenVariationStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ) (hc : 0 < cstar) (A : ℝ), 1 ≤ A →
    ∃ (g : Ioc (0 : ℝ) (1/32)) (C : ℝ), 0 < C ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ cstar P →
      let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
      ∀ t : ℝ≥0, 0 < t →
        let R := inviscidSpreadingLength hg hc t
        Interfaces.Gauss.isGaussianTimeScale R 0 →
        let a := R^2 / (t : ℝ)
        ∀ ν : Ioi (0 : ℝ), ν.1 ≤ 1 → ∀ M : ℤ, diffusiveSide γ A a t M →
          let Q := openCube (0 : Vec d) ((3 : ℝ)^M)
          let ℓ := gaussianLogScale γ
          ∃ E : Set (ShellSequence d), MeasurableSet E ∧
            P.toMeasure Eᶜ ≤ ENNReal.ofReal (C * γ^4) ∧
            ∀ j : regularPair d γ, j.1 ∈ E →
              (∀ x ∈ Q, euclideanNorm (drift j.1 x) ≤ C * Real.sqrt ℓ) ∧
              ∀ G G', greenDifference Q ν a (anchoredStream hg ⟨j.1, j.2.1⟩) G →
                greenDifference Q ν a (anchoredStream hg ⟨flipZero j.1, j.2.2⟩) G' →
              ∀ f g : Wave d, boundaryWave Q f → boundaryWave Q g →
                let B := fun x => lap g x * (G (lap f) x - G' (lap f) x)
                let D := fun x => g x * fderiv ℝ f x (drift j.1 x)
                IntegrableOn B Q ∧ IntegrableOn D Q ∧
                ‖(a : ℂ)^2 * (∫ x in Q, B x) - 2 * ∫ x in Q, D x‖ ≤
                  C * Real.sqrt γ * ℓ ^ (((d : ℝ)+11)/2)

/-- The comparison with the killed heat integral at the end of Step 2 of
Lemma 9.8, including the spatial tail and derivative bounds for Step 3. -/
@[expose] def localizedResponseStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar),
    ∃ (g₀ : Ioc (0 : ℝ) (1/32)) (A C : ℝ), 1 ≤ A ∧ 0 < C ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g₀.1) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ cstar P →
      let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g₀.2.2⟩
      ∀ t : ℝ≥0, 0 < t →
        let R := inviscidSpreadingLength hg hc t
        Interfaces.Gauss.isGaussianTimeScale R 0 →
        ∀ ν : Ioi (0 : ℝ), ν.1 ≤ 1 → ∀ i : Fin d, ∀ n ∈ ({1, 2} : Set ℝ),
          let a := R^2 / (t : ℝ)
          let ℓ := gaussianLogScale γ
          ∃ (M : ℤ) (χ : Vec d → ℝ), diffusiveSide γ A a t M ∧
            let l := (3 : ℝ)^M
            let Q := openCube (0 : Vec d) l
            let f := fun x : Vec d => (χ x : ℂ) * Complex.exp (Complex.I * ↑(n*x i/R))
            let g := fun x : Vec d => (↑(χ x * Flip.density (R^2) x) : ℂ) *
              Complex.exp (-Complex.I * ↑(n*x i/R))
            interiorTest Q χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
            (∀ x ∈ openCube 0 (l/3), χ x = 1) ∧ (∀ x, ‖fderiv ℝ χ x‖ ≤ C/l) ∧
            (∀ σ : ℝ≥0, 0 < σ → (σ : ℝ) ≤ 2*R^2 →
              Spectrum.heatLaw d σ (openCube 0 (l/9))ᶜ ≤ ENNReal.ofReal (γ^4)) ∧
            ∃ E : Set (ShellSequence d), MeasurableSet E ∧
              P.toMeasure Eᶜ ≤ ENNReal.ofReal (C * γ^4) ∧
              ∀ j : regularPair d γ, j.1 ∈ E →
                let B := killedVariation j.1 l a t f g
                Integrable (responseData hd hg i n R t ν j) ∧
                (∀ x ∈ Q, euclideanNorm (drift j.1 x) ≤ C * Real.sqrt ℓ) ∧
                (∀ s ∈ Icc 0 (t : ℝ), IntegrableOn (B s) Q) ∧
                IntegrableOn (fun s => ∫ x in Q, B s x) (Ioc 0 (t : ℝ)) ∧
                ‖(∫ x, responseData hd hg i n R t ν j x) -
                  2 * ∫ s in Ioc 0 (t : ℝ), ∫ x in Q, B s x‖ ≤
                    C * γ * ℓ ^ (9 + (d : ℝ)/2)

/-- Lemma 9.8. The mean modulus of the full complex error, separately at
frequencies one and two, with Gaussian weight at the squared spreading length. -/
@[expose] def flipResponseStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar),
    ∃ (g : Ioc (0 : ℝ) (1/32)) (C : ℝ), 0 < C ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ cstar P →
      let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
      let S := regularPair d γ
      let μ := P.toMeasure.comap ((↑) : S → ShellSequence d)
      MeasurableSet S ∧ P.toMeasure S = 1 ∧
      ∀ t : ℝ≥0, 0 < t →
        let R := inviscidSpreadingLength hg hc t
        Interfaces.Gauss.isGaussianTimeScale R 0 →
        ∀ ν : Ioi (0 : ℝ), ν.1 ≤ 1 → ∀ i : Fin d, ∀ n ∈ ({1, 2} : Set ℝ),
          let Z := responseData hd hg i n R t ν
          let I := firstVariation i n R t
          let err := fun j : S => ‖(∫ x, Z j x) - I j.1‖
          Measurable I ∧ (∀ᵐ j ∂P.toMeasure, variationIntegrable i n R t j) ∧
          (∀ j, Integrable (Z j)) ∧ Integrable err μ ∧
          (∫ j, err j ∂μ) ≤ C * γ * gaussianLogScale γ ^ (9 + (d : ℝ)/2)

end

end SpontaneousStochasticity.PathResults
