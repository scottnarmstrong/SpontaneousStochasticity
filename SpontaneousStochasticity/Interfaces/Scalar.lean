module

public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Statements.Defs.IsViscousScalar

/-! # The finite-time scalar equation and the dissipation interfaces -/

public section

namespace SpontaneousStochasticity.Interfaces.Scalar

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
open TopologicalSpace
open scoped Distributions NNReal Topology

/-- The spatial gradient in the finite-time energy class. -/
@[expose] def isScalarSpatialGradientOn {d : ℕ} (T : ℝ≥0)
    (theta : ℝ≥0 → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (D : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) : Prop :=
  MemLp D 2 (volume.restrict (Set.Ioo (0 : ℝ) (T : ℝ))) ∧
  ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) (T : ℝ)),
    HasWeakGradientOn Set.univ (⇑(theta t.toNNReal)) (fun x => WithLp.ofLp (D t x))

/-- The energy class and integrated weak equation on a single horizon.
The coefficient has the sign of the law. -/
@[expose] noncomputable def isViscousScalarOn {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (T : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (theta : ℝ≥0 → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (D : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) : Prop :=
  ContinuousOn theta (Set.Icc 0 T) ∧ theta 0 = f ∧
  isScalarSpatialGradientOn T theta D ∧
  ∀ (t : ℝ≥0), t ≤ T → ∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
    (∫ x, theta t x * phi x) = (∫ x, f x * phi x) -
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ x,
        vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (WithLp.ofLp (D s x)))
          (fun i => fderiv ℝ (⇑phi) x (basisVec i))

/-- Energy of the viscous path orbit. -/
@[expose] noncomputable def energyIdentityStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (T : ℝ≥0), 0 < T →
    ∀ (nu : {v : ℝ // 0 < v}) theta,
      IsL2PathOrbit (Viscous.livePathLawFor hd hg j nu) ⊤ f theta →
      ∃ D, isScalarSpatialGradientOn T theta D ∧
        ‖f‖ ^ 2 - ‖theta T‖ ^ 2 = 2 * nu.1 * (∫ t in (0 : ℝ)..(T : ℝ), ‖D t‖ ^ 2)

/-- The viscous orbit is in the energy class and satisfies the weak equation and the energy
identity. -/
@[expose] noncomputable def dissipationOrbitsStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (T : ℝ≥0), 0 < T →
    ∀ nu : {v : ℝ // 0 < v},
      ∃ theta D, IsL2PathOrbit (Viscous.livePathLawFor hd hg j nu) ⊤ f theta ∧
        isViscousScalarOn hg j nu T f theta D ∧
        ‖f‖ ^ 2 - ‖theta T‖ ^ 2 = 2 * nu.1 * (∫ t in (0 : ℝ)..(T : ℝ), ‖D t‖ ^ 2)

/-- The time primitive of a zero-data solution has an H¹ gradient and vanishes
together with the solution. -/
@[expose] noncomputable def dissipationUniquenessStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
      (T : ℝ≥0), 0 < T →
      ∀ (nu : {v : ℝ // 0 < v}) w D, isViscousScalarOn hg j nu T 0 w D →
        let J := Set.Icc (0 : ℝ) (T : ℝ)
        let W := fun t : ℝ => ∫ s in (0 : ℝ)..t, w s.toNNReal
        let DW := fun t : ℝ => ∫ s in (0 : ℝ)..t, D s
        ContinuousOn DW J ∧ W 0 = 0 ∧
        ∀ t ∈ J,
          HasDerivWithinAt W (w t.toNNReal) J t ∧
          HasWeakGradientOn Set.univ (⇑(W t)) (fun x => WithLp.ofLp (DW t x)) ∧
          (∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
            (∫ x, w t.toNNReal x * phi x) =
              -(∫ x, vecDot
                (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (WithLp.ofLp (DW t x)))
                (fun i => fderiv ℝ (⇑phi) x (basisVec i)))) ∧
          W t = 0 ∧ w t.toNNReal = 0

/-- Unique energy-class solution and exact dissipation. -/
@[expose] noncomputable def dissipationIStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (T : ℝ≥0), 0 < T →
    ∀ nu : {v : ℝ // 0 < v},
      ∃ theta D, IsL2PathOrbit (Viscous.livePathLawFor hd hg j nu) ⊤ f theta ∧
        isViscousScalarOn hg j nu T f theta D ∧
        (∀ theta' D', isViscousScalarOn hg j nu T f theta' D' →
          Set.EqOn theta' theta (Set.Icc 0 T)) ∧
        ‖f‖ ^ 2 - ‖theta T‖ ^ 2 = 2 * nu.1 * (∫ t in (0 : ℝ)..(T : ℝ), ‖D t‖ ^ 2)

/-- Strong convergence and integrated variance on the selected event for both signs. -/
@[expose] noncomputable def dissipationIiStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d)),
    let viscous := Viscous.livePathLawFor hd hg
    ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
      (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      let L2 := Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))
      ∀ (j : A) (f : L2) (T : ℝ≥0), 0 < T →
        ∀ thetaStar : ℝ≥0 → L2, IsL2PathOrbit (L j) ⊤ f thetaStar →
          (∀ thetaNu : {v : ℝ // 0 < v} → ℝ≥0 → L2,
            (∀ nu, IsL2PathOrbit (viscous ⟨j.1, hAreg j.2⟩ nu) ⊤ f (thetaNu nu)) →
            Tendsto (fun nu => thetaNu nu T) (Filter.comap Subtype.val (𝓝[Set.Ioi 0] 0))
              (𝓝 (thetaStar T))) ∧
          ∀ g : Vec d → ℝ, Measurable g → (∀ᵐ x ∂volume, g x = f x) →
            let sample := fun w : ContinuousPath (Vec d) => g (w T)
            let variance := fun x : Vec d =>
              (∫ w, (sample w) ^ 2 ∂(L j x).toMeasure) -
                (∫ w, sample w ∂(L j x).toMeasure) ^ 2
            (∀ᵐ x ∂volume, Integrable (fun w => (sample w) ^ 2) (L j x).toMeasure) ∧
            Integrable variance volume ∧ ‖f‖ ^ 2 - ‖thetaStar T‖ ^ 2 = ∫ x, variance x

/-- Both clauses of the energy proposition. -/
@[expose] def dissipationStmt : Prop := dissipationIStmt ∧ dissipationIiStmt

/-- The viscous and limiting scalars are the path orbits for the reversed
stream. -/
@[expose] noncomputable def scalarStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
    let viscous := Viscous.livePathLawFor hd hg
    let L2 := Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))
    (∀ (j rev : OmegaReg d gamma), rev.1 = ShellField.negateSequence j.1 →
      ∀ (f : L2) (nu : {v : ℝ // 0 < v}),
        (∃ theta D, IsViscousScalar hg j nu f theta D) ∧
        ∀ theta D, IsViscousScalar hg j nu f theta D →
          IsL2PathOrbit (viscous rev nu) ⊤ f theta) ∧
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (A : Set (ShellSequence d))
      (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d),
      IsInviscidLimitFamily P viscous A hAreg L →
      ∀ (j rev : A), rev.1 = ShellField.negateSequence j.1 →
        ∀ f : L2, ∃! thetaStar, IsL2PathOrbit (L rev) ⊤ f thetaStar

end SpontaneousStochasticity.Interfaces.Scalar
