module

public import SpontaneousStochasticity.BlockExpansion.FirstMoment.Mean

/-! # Simultaneous cell estimates from the affine matrices and local scores -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.FirstMoment

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing PairingScaling
open Interfaces.Common Interfaces.Contract Interfaces.Dirmean Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The matrix and score estimates hold for the same cells. The real version
of the score has a second norm bounded by the common fourth moment. -/
theorem cells (matrix : matrixSumStmt) (pair : pairingStmt)
    (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d) [NeZero d]
    (R : ℝ) (hR : isCutoffPairingRegularityConstant d cstar R)
    (B : ℝ) (hB : 0 < B) :
    ∃ A γ₀ : ℝ, 0 < A ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (χ : Vec d → ℝ), isDirichletCellBump (m+0) B χ →
      let ρ := localPairingFourthMoment hP R m ν
      ρ < ∞ ∧ ∃ (N : Vec d → ShellSequence d → Mat d) (K X : Vec d → ShellSequence d → ℝ),
        (∀ y, (∀ ω, 0 ≤ K y ω) ∧ Moment P 16 A (K y)) ∧
        (∀ y, (∀ ω, 0 ≤ X y ω) ∧ Bound P 2 (X y) ρ.toReal) ∧
        (∀ y, ∀ᵐ ω ∂P.toMeasure, CellData ν m ω (R * Real.sqrt γ)
          (effectiveDiffusivity P hP m ν) χ y (N y ω) (K y ω) (X y ω)) ∧
        ∀ G : Finset (Vec d), (∀ y ∈ G, OnGrid (m-1) y) →
          Majorant P (fun ω => matrixOperatorNorm (∑ y ∈ G, N y ω))
            ((3 : ℝ) ^ (-(d : ℤ)) * G.card * cutoffSensitivity P hP m ν +
              A * (Real.sqrt γ * G.card + Real.sqrt G.card) * ρ.toReal) := by
  obtain ⟨A,γ₁,hA,hγ₁,_,hm⟩ := matrix d cstar hcstar hd R hR B hB
  obtain ⟨_,γ₂,_,hγ₂,_,_,hp⟩ := pair d cstar hcstar hd R hR
  refine ⟨A,min γ₁ γ₂,hA,lt_min hγ₁ hγ₂,?_⟩
  intro γ hg hg' P hP ν m χ hχ ρ
  obtain ⟨hρ,hK,hid,_,_,hsum⟩ :=
    hm γ hg (le_min_iff.mp hg').1 P hP ν m χ hχ
  choose K hk hk' hk'' using hK
  let X := localPairingRandomScore hP R m ν
  let N := fun y ω => LocalBlock.localBlock_cellMatrix m 0 ν (effectiveDiffusivity P hP m ν)
    B χ hχ (ShellField.translateSequence y ω)
  have hpair := hp γ hg (le_min_iff.mp hg').2 P hP m ν
  refine ⟨hρ,N,K,fun y ω => (X y ω).toReal,fun y => ⟨hk y,hk' y⟩,?_,?_,?_⟩
  · intro y
    have hmeas : Measurable (X y) := (hpair y).1.mono
      (Shell.restrictionSigma_le_ambient _ _) le_rfl
    exact ⟨fun _ => ENNReal.toReal_nonneg, Bound.score hmeas hρ (hpair y).2.2.1⟩
  · intro y
    filter_upwards [hk'' y, hid y, (hpair y).2.2.2.2] with ω ha hb hc
    exact ⟨pairBound_of_score (effectiveDiffusivity P hP m ν).2 hc.1 hc.2, ha, hb⟩
  · intro G hG
    exact ⟨fun _ => matrixOperatorNorm_nonneg _, (hsum G hG).1, (hsum G hG).2⟩

end SpontaneousStochasticity.BlockExpansion.FirstMoment
