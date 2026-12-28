module

public import SpontaneousStochasticity.Interfaces.Invariance
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Whole-space viscous weak resolvent and cutoff interfaces -/

public section

namespace SpontaneousStochasticity.Interfaces.Energyform

open Homogenization Homogenization.Book.Ch02 MeasureTheory TopologicalSpace
open scoped Distributions NNReal

/-- The spatial dilation of the cutoff. -/
@[expose] noncomputable def dissipationCutoff {d : ℕ} (chi : Vec d → ℝ) (r : ℝ) (x : Vec d) : ℝ :=
  chi (r⁻¹ • x)

/-- The error in the localized energy test. -/
@[expose] noncomputable def dissCutoffStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ chi : 𝓓((⊤ : Opens (Vec d)), ℝ),
      tsupport (⇑chi) ⊆ {x | vecNorm x < 2} →
      (∀ x, 0 ≤ chi x ∧ chi x ≤ 1) →
      (∀ x, vecNorm x < 1 → chi x = 1) →
      ∃ C : ℝ, 0 < C ∧
        ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
          (j : OmegaReg d gamma) (Cj : ℝ), 0 ≤ Cj →
          (∀ x, matrixOperatorNorm (anchoredStream hg j x) ≤ Cj * Real.sqrt (1 + vecNorm x)) →
          ∀ (nu : {v : ℝ // 0 < v}) (u : H1Function (Set.univ : Set (Vec d)))
            (r : ℝ), 1 ≤ r →
            let chir := dissipationCutoff (⇑chi) r
            let gradTest := fun x => chir x ^ 2 • u.grad x +
              (2 * chir x * u x) • (fun i => fderiv ℝ chir x (basisVec i))
            let gradNorm := fun D : Vec d → Vec d =>
              lpNorm (fun x => WithLp.toLp 2 (D x) : Vec d → EuclideanSpace ℝ (Fin d)) 2 volume
            |(∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x)
                (u.grad x)) (gradTest x)) -
                nu.1 * gradNorm (fun x => chir x • u.grad x) ^ 2| ≤
              C * (nu.1 + Cj) * Real.rpow r (-(1 : ℝ) / 2) *
                lpNorm u.toFun 2 volume * gradNorm u.grad

/-- The compact smooth test equation, with the gradient recorded in its L² class. -/
@[expose] noncomputable def isWholeSpaceWeakResolvent {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (lam : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) : Prop :=
  HasWeakGradientOn Set.univ (⇑u.1) (fun x => WithLp.ofLp (u.2 x)) ∧
    ∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
      lam * (∫ x, u.1 x * phi x) +
        (∫ x, vecDot
          (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (WithLp.ofLp (u.2 x)))
          (fun i => fderiv ℝ (⇑phi) x (basisVec i))) =
        ∫ x, f x * phi x

/-- The defining equation of a weak solution. -/
@[expose] noncomputable def dissWeakResolventStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
      (nu : {v : ℝ // 0 < v}) (lam : ℝ), 0 < lam →
      ∀ (f u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
        (Du : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
        HasWeakGradientOn Set.univ (⇑u) (fun x => WithLp.ofLp (Du x)) →
        (isWholeSpaceWeakResolvent hg j nu lam f (u, Du) ↔
          ∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
            lam * (∫ x, u x * phi x) +
              (∫ x, vecDot
                (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (WithLp.ofLp (Du x)))
                (fun i => fderiv ℝ (⇑phi) x (basisVec i))) =
              ∫ x, f x * phi x)

/-- The energy of a weak solution. -/
@[expose] noncomputable def dissResolventEnergyStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
      (nu : {v : ℝ // 0 < v}) (lam : ℝ), 0 < lam →
      ∀ f u, isWholeSpaceWeakResolvent hg j nu lam f u →
        lam * ‖u.1‖ ^ 2 + nu.1 * ‖u.2‖ ^ 2 = ∫ x, f x * u.1 x

/-- The weak equation determines a unique whole-space Sobolev class. -/
@[expose] noncomputable def wholeSpaceWeakResolventExistsUniqueStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
      (nu : {v : ℝ // 0 < v}) (lam : ℝ), 0 < lam →
      ∀ f, ∃! u, isWholeSpaceWeakResolvent hg j nu lam f u

/-- Uniqueness, Laplace representation and energy for the whole-space resolvent. -/
@[expose] noncomputable def dissResolventStmt : Prop :=
  wholeSpaceWeakResolventExistsUniqueStmt ∧
  (∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (lam : ℝ), 0 < lam →
    ∀ f u, isWholeSpaceWeakResolvent hg j nu lam f u →
      ∀ S, Invariance.isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg j nu) S →
        let F := fun t : ℝ => Real.exp (-lam * t) • S t.toNNReal f
        IntegrableOn F (Set.Ioi 0) volume ∧ u.1 = ∫ t in Set.Ioi (0 : ℝ), F t) ∧
  dissResolventEnergyStmt

/-- Extend a local weak identity to compact H¹ tests. -/
@[expose] noncomputable def dissTestExtensionStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (G : Opens (Vec d)) (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
      (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})
      (u g : Vec d → ℝ) (Du : Vec d → Vec d),
      HasWeakGradientOn G u Du →
      (∀ K : Set (Vec d), IsCompact K → K ⊆ (G : Set (Vec d)) →
        MemL2On K u ∧ MemL2On K g ∧ GradMemL2On K Du) →
      let a := fun x => nu.1 • (1 : Mat d) + anchoredStream hg j x
      (∀ phi : 𝓓(G, ℝ),
        (∫ x in (G : Set (Vec d)), g x * phi x) =
          ∫ x in (G : Set (Vec d)), vecDot (matVecMul (a x) (Du x))
            (fun i => fderiv ℝ (⇑phi) x (basisVec i))) →
      ∀ phi : H1Function (G : Set (Vec d)),
        HasCompactSupport (⇑phi) → tsupport (⇑phi) ⊆ (G : Set (Vec d)) →
        (∫ x in (G : Set (Vec d)), g x * phi x) =
          ∫ x in (G : Set (Vec d)), vecDot (matVecMul (a x) (Du x)) (phi.grad x)

end SpontaneousStochasticity.Interfaces.Energyform
