module

public import SpontaneousStochasticity.Deductions.Trace.Entries
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Rows
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
public import SpontaneousStochasticity.Interfaces.Contract
import SpontaneousStochasticity.BlockExpansion.Matrix.Main
import SpontaneousStochasticity.BlockExpansion.Matrix.Basis
import SpontaneousStochasticity.BlockExpansion.Matrix.Norm
import SpontaneousStochasticity.BlockExpansion.Matrix.Sums
import SpontaneousStochasticity.BlockExpansion.FirstMoment.Main
import SpontaneousStochasticity.BlockExpansion.FourthMoment.Main
import SpontaneousStochasticity.BlockExpansion.Assembly

/-! # The cell matrix, the block pairing and the contraction -/

public section

namespace SpontaneousStochasticity.Deductions.Trace

open MeasureTheory Homogenization Homogenization.Book.Ch02
open BlockExpansion Interfaces.Contract Pairing
open scoped ENNReal Matrix.Norms.Elementwise

/-- Proposition 5.3, Step 2. The localized matrix represents every affine pairing,
has almost scalar signed mean, and has square-root fluctuations on finite groups. -/
theorem matrixSum (mixed : MixedAverage) (hf : cutoffFieldsStmt) (hl : localEstimatesStmt)
    (hb : belowCutoffStmt) (hg : mollifiedGradientStmt) (hp : pairingStmt)
    (hs : localSumsStmt) : matrixSumStmt := by
  intro d cstar hc hd
  let : NeZero d := ⟨by omega⟩
  intro R hR B hB
  obtain ⟨L,δ,hL,hδ,hδ',H⟩ := Trace.entry_bounds mixed hf hl hb hg hp hd hc R hR B hB
  obtain ⟨S,hS,Hs⟩ := Matrix.groups hs hd
  let C := max L (max (d * (d * L)) (d * (d * L) * (1+S)))
  have h₁ : L ≤ C := le_max_left _ _
  have h₂ : d * (d * L) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : d * (d * L) * (1+S) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,δ,hL.trans_le h₁,hδ,hδ',?_⟩
  intro γ hγ hsmall P hP ν m χ hχ s M ρ
  obtain ⟨hρ,hK,he⟩ := H γ hγ hsmall P hP ν m χ hχ
  let t := (3 : ℝ)^(-(d : ℤ)) * (signedDerivative hP m ν / s.1)
  have hm (y : Vec d) : @Measurable _ _ (Shell.lowerSigma m (cube y (m+2))) _ (M y) :=
    Matrix.raw_measurable m ν s B χ hχ y
  have hm₀ : Measurable (LocalBlock.localBlock_cellMatrix m 0 ν s B χ hχ) :=
    (LocalBlock.localBlock_cellMatrix_measurable m 0 ν s B χ hχ).mono
      (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hshift := Matrix.shifted hP hm₀ he
  have hsec (y : Vec d) := Matrix.second
    ((hm y).mono (Shell.restrictionSigma_le_ambient _ _) le_rfl)
    (mul_nonneg hL.le ENNReal.toReal_nonneg) (fun i j => (hshift y i j).1)
  refine ⟨hρ,fun y => ?_,Matrix.bilinear hγ hP m ν s B χ hχ,fun y => ?_,?_,?_⟩
  · obtain ⟨K,hpos,hbound,h⟩ := hK y
    exact ⟨K,hpos,le_trans hbound (ENNReal.ofReal_le_ofReal h₁),h⟩
  · refine ⟨hm y,(hsec y).1,?_⟩
    rw [Moment, ENNReal.ofReal_ofNat]
    refine (hsec y).2.norm.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc (d : ℝ) L, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ ENNReal.toReal_nonneg
  · refine (Matrix.mean_norm (hsec 0).1 (scalarMatrix t) (fun i j => (hshift 0 i j).2)).trans ?_
    calc
      _ = (d * (d * L)) * Real.sqrt γ * ρ.toReal := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂
        (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg
  · intro G hG N Z
    obtain ⟨hi,hz⟩ := Hs hP m M L (Real.sqrt γ) ρ.toReal t hL.le
      (Real.sqrt_nonneg _) ENNReal.toReal_nonneg hm hshift G hG
    refine ⟨hi,hz.trans (add_le_add (Matrix.scalar_term hP ν m N).le ?_)⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (by positivity))
      ENNReal.toReal_nonneg

/-- Proposition 5.3 with the weighted stationary identity supplied for the mean. -/
theorem pairingAcrossBlock (mixed : MixedAverage) (hf : cutoffFieldsStmt)
    (hl : localEstimatesStmt) (hb : belowCutoffStmt) (hg : mollifiedGradientStmt)
    (hp : pairingStmt) (hs : localSumsStmt) (hloc : localizationStmt)
    (ha : affineGroupStmt) (hm : shellMomentsStmt) (hk : smoothSkewStmt) : localBlockStmt :=
  localBlock (firstMoment hloc (Trace.matrixSum mixed hf hl hb hg hp hs) ha hm hk hp)
    hloc hs hm hp

/-- Proposition 2.4 from the two block estimates, using the common multiplier
for the affine solutions in Proposition 5.3. -/
theorem contraction (mixed : MixedAverage) (hf : cutoffFieldsStmt)
    (hl : localEstimatesStmt) (hb : belowCutoffStmt) (hg : mollifiedGradientStmt)
    (hp : pairingStmt) (hs : localSumsStmt) (hloc : localizationStmt)
    (ha : affineGroupStmt) (hm : shellMomentsStmt) (hk : smoothSkewStmt)
    (hadd : addingShellsStmt) : Interfaces.Contract.contractionStmt :=
  BlockExpansion.contractionStmt hadd
    (Trace.pairingAcrossBlock mixed hf hl hb hg hp hs hloc ha hm hk)

end SpontaneousStochasticity.Deductions.Trace
