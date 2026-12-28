module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
import SpontaneousStochasticity.UniformRates.Suprema.Modulus
import SpontaneousStochasticity.UniformRates.Suprema.Reduction

/-! # The extended half-Hölder size as a function of point evaluations -/

public section

namespace SpontaneousStochasticity.UniformRates.Suprema

open Homogenization MeasureTheory Pairing Set
open scoped ENNReal

variable {d : ℕ} {Q : Set (Vec d)}

private abbrev Pairs (Q : Set (Vec d)) :=
  {p : closure Q × closure Q | p.1.1 ≠ p.2.1}

private noncomputable def quotient (v : C(closure Q, ℝ)) (p : Pairs Q) : ℝ≥0∞ :=
  ENNReal.ofReal (‖v p.1.1 - v p.1.2‖ / euclideanDist p.1.1.1 p.1.2.1 ^ (1 / 2 : ℝ))

private theorem seminorm_eq (v : C(closure Q, ℝ)) :
    pairingHolderSeminormOn (closure Q) (1 / 2) (pairingClosedMapExtension v) =
      ⨆ p : Pairs Q, quotient v p := by
  unfold pairingHolderSeminormOn
  apply le_antisymm
  · refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
      iSup_le fun hne => ?_
    rw [pairingClosedMapExtension, dite_eq_left hx, pairingClosedMapExtension, dite_eq_left hy]
    exact le_iSup (quotient v) ⟨(⟨x, hx⟩, ⟨y, hy⟩), hne⟩
  · apply iSup_le
    rintro ⟨⟨x, y⟩, hne⟩
    refine le_iSup_of_le x.1 (le_iSup_of_le x.2 (le_iSup_of_le y.1
      (le_iSup_of_le y.2 (le_iSup_of_le hne ?_))))
    rw [pairingClosedMapExtension, dite_eq_left x.2, pairingClosedMapExtension, dite_eq_left y.2]
    exact le_rfl

private theorem quotient_continuous (v : C(closure Q, ℝ)) : Continuous (quotient v) := by
  have hx : Continuous (fun p : Pairs Q => p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hy : Continuous (fun p : Pairs Q => p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hd := continuous_dist (continuous_subtype_val.comp hx) (continuous_subtype_val.comp hy)
  have hc := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp hd
  exact ENNReal.continuous_ofReal.comp
    (((v.continuous.comp hx).sub (v.continuous.comp hy)).norm.div hc
      (fun p => (Real.rpow_pos_of_pos (dist_pos_of_ne p.2) _).ne'))

/-- For a family of continuous functions, pointwise measurability suffices
for measurability of the full size, even if the seminorm is infinite. -/
theorem halfSize_measurable {X : Type*} [MeasurableSpace X] (V : X → C(closure Q, ℝ))
    (hm : ∀ x, Measurable (fun t => V t x)) :
    Measurable (fun t => halfSize (V t)) := by
  simp only [halfSize, seminorm_eq]
  apply Measurable.add
  · refine measurable_sup (fun x => ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (hm x))) fun t => ?_
    exact (ENNReal.continuous_ofReal.comp (V t).continuous.abs).lowerSemicontinuous
  · refine measurable_sup (F := fun t => quotient (V t)) ?_
      (fun t => (quotient_continuous (V t)).lowerSemicontinuous)
    intro p
    exact ENNReal.measurable_ofReal.comp
      (((hm p.1.1).sub (hm p.1.2)).norm.div_const _)

/-- Both terms of the size are lower semicontinuous under pointwise
continuous variation. The two suprema refer to the same function. -/
theorem halfSize_lowerSemicontinuous {T : Type*} [TopologicalSpace T]
    (V : T → C(closure Q, ℝ)) (hc : ∀ x, Continuous (fun t => V t x)) :
    LowerSemicontinuous (fun t => halfSize (V t)) := by
  simp only [halfSize, seminorm_eq]
  apply LowerSemicontinuous.add
  · exact lowerSemicontinuous_iSup fun x =>
      (ENNReal.continuous_ofReal.comp (hc x).abs).lowerSemicontinuous
  · refine lowerSemicontinuous_iSup fun p => ?_
    exact (ENNReal.continuous_ofReal.comp
      (((hc p.1.1).sub (hc p.1.2)).norm.div_const _)).lowerSemicontinuous

end SpontaneousStochasticity.UniformRates.Suprema
