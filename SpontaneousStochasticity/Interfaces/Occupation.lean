module

public import SpontaneousStochasticity.Interfaces.Event

/-! # Killed occupation and null-set occupation on the selected events -/

public section

namespace SpontaneousStochasticity.Interfaces.Occupation

open DivergenceFormProcess.Form Filter Homogenization MarkovProcess MeasureTheory Resolvent TopologicalSpace
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open SpontaneousStochasticity.CutoffRegularity
open Event Gridselect
open scoped ENNReal NNReal Topology

/-- The positive-viscosity operator on real L², specified by its Sobolev
resolvent. -/
@[expose] def isViscousKilledOperator {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (M : ℕ+) (lam : ℝ) (hlam : 0 ≤ lam) (nu : {r : ℝ // 0 < r})
    (R : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ]
      ScalarL2 (triadicCube d M : Set (Vec d))) : Prop :=
  ∀ f, R f = ZeroTraceSobolev.toL2
    (killedResolvent hg j 0 ((3 : ℝ) ^ (M : ℕ)) nu.property hlam f)

/-- The uniform limit is the killed occupation. -/
@[expose] def killedIdentificationStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (A : Set (ShellSequence d)) (hA : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d), selectedOnEvent hd hg hA L →
    ∀ (j : A) (x : Vec d) (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
    ∀ (lam : ℝ) (hlam : 0 < lam) (f : C(Vec d, ℝ)),
      (∀ y ∉ (triadicCube d M : Set (Vec d)), f y = 0) →
      ∀ u, isZeroKilledResolvent hd hg ⟨j.1, hA j.2⟩ 0 (pow_pos zero_lt_three M.val)
          ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u →
        u x = ∫ w, Viscous.occupationIntegral (triadicCube d M : Set (Vec d)) lam f w
            ∂(L j x).toMeasure

/-- The killed resolvent identity in part (i). -/
@[expose] def occupationModulusIStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d)),
    ∀ (Acc Astar : Set (ShellSequence d)) (hA : Astar ⊆ OmegaReg d gamma)
      (L : Astar → Vec d → PathLaw d), selectedOnEvent hd hg hA L →
      Closed.isClosedCubeEvent hd hg P Acc → Astar ⊆ Acc →
    ∀ (j : Astar) (x : Vec d) (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
      ∀ (lam : ℝ) (hlam : 0 < lam) (f : C(Vec d, ℝ)),
        (∀ y ∉ (triadicCube d M : Set (Vec d)), f y = 0) →
        ∃! u, isZeroKilledResolvent hd hg ⟨j.1, hA j.2⟩ 0 (pow_pos zero_lt_three M.val)
          ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u ∧
          u x = ∫ w, Viscous.occupationIntegral (triadicCube d M : Set (Vec d)) lam f w
            ∂(L j x).toMeasure

end SpontaneousStochasticity.Interfaces.Occupation
