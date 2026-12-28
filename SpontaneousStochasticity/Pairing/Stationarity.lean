module

public import SpontaneousStochasticity.Pairing.Covariance
import SpontaneousStochasticity.Shell.Actions

/-! # The translation law of the random pairing -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem pairing_localCutoff_translate_eq (U V : Set (Vec d)) (v : Vec d)
    (hUV : (fun x => x + v) '' U = V) [CompactSpace (closure U)] [CompactSpace (closure V)]
    (r : ℤ) (j : ShellSequence d) (x : closure U) (y : closure V) (hy : y.1 = x.1 + v) :
    CoarseObservables.localCutoff V r j y =
      CoarseObservables.localCutoff U r (ShellField.translateSequence v j) x := by
  subst V
  have he : y = CoarseObservables.localCutoffTranslateClosure U v x :=
    Subtype.ext (hy.trans (CoarseObservables.localCutoffTranslateClosure_apply U v x).symm)
  rw [he]
  exact CoarseObservables.localCutoff_translate U v r j x

private theorem pairing_localCutoff_extension_translate (r : ℤ) (z v : Vec d)
    (j : ShellSequence d) (x : Vec d) (hx : x ∈ openCube z ((3 : ℝ) ^ (r + 1))) :
    pairingSkewExtension (pairingLocalCutoffField r (z + v) j) (x + v) =
      pairingSkewExtension (pairingLocalCutoffField r z (ShellField.translateSequence v j)) x := by
  classical
  let U := openCube z ((3 : ℝ) ^ (r + 1))
  let V := openCube (z + v) ((3 : ℝ) ^ (r + 1))
  have hUV : (fun y => y + v) '' U = V :=
    CoarseObservables.localCutoff_translate_openCube z v _
  have hxv : x + v ∈ V := hUV ▸ mem_image_of_mem _ hx
  let : CompactSpace (closure U) := compactSpace_pairingCubeClosure z (r + 1)
  let : CompactSpace (closure V) := compactSpace_pairingCubeClosure (z + v) (r + 1)
  rw [pairingSkewExtension, dite_eq_left (subset_closure hxv),
    pairingSkewExtension, dite_eq_left (subset_closure hx), pairingLocalCutoffField_val,
    pairingLocalCutoffField_val]
  exact pairing_localCutoff_translate_eq U V v hUV r j
    ⟨x, subset_closure hx⟩ ⟨x + v, subset_closure hxv⟩ rfl

private theorem pairing_translateSequence_cancel (v : Vec d) (j : ShellSequence d) :
    ShellField.translateSequence (-v) (ShellField.translateSequence v j) = j := by
  funext n
  apply ShellField.ext
  intro x
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc,
    neg_add_cancel, add_zero]

private theorem pairing_score_covariant_le (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (r : ℤ) (ν : {v : ℝ // 0 < v}) (z v : Vec d) (j : ShellSequence d) :
    localPairingRandomScore hP Creg r ν (z + v) j ≤
      localPairingRandomScore hP Creg r ν z (ShellField.translateSequence v j) :=
  localPairingScore_translate_le r _ ν _ z v _ _
    (pairing_localCutoff_extension_translate r z v j)

/-- Pathwise covariance of the score, with no restriction to the regularity event. -/
theorem localPairingRandomScore_translate (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (r : ℤ) (ν : {v : ℝ // 0 < v}) (z v : Vec d) (j : ShellSequence d) :
    localPairingRandomScore hP Creg r ν (z + v) j =
      localPairingRandomScore hP Creg r ν z (ShellField.translateSequence v j) := by
  refine le_antisymm (pairing_score_covariant_le hP Creg r ν z v j) ?_
  simpa only [add_neg_cancel_right, pairing_translateSequence_cancel] using
    pairing_score_covariant_le hP Creg r ν (z + v) (-v) (ShellField.translateSequence v j)

private noncomputable def pairing_shellTranslateEquiv (v : Vec d) : ShellSequence d ≃ᵐ ShellSequence d where
  toFun := ShellField.translateSequence v
  invFun := ShellField.translateSequence (-v)
  left_inv := pairing_translateSequence_cancel v
  right_inv := fun j => by simpa only [neg_neg] using pairing_translateSequence_cancel (-v) j
  measurable_toFun := ShellField.measurable_translateSequence v
  measurable_invFun := ShellField.measurable_translateSequence (-v)

/-- The fourth-root annealed moment is independent of the cube center. -/
theorem localPairingRandomScore_fourthMoment_eq (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (r : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d) :
    (∫⁻ j, localPairingRandomScore hP Creg r ν z j ^ (4 : ℕ) ∂P.toMeasure) ^ (1 / 4 : ℝ) =
      localPairingFourthMoment hP Creg r ν := by
  have h (j : ShellSequence d) := localPairingRandomScore_translate hP Creg r ν 0 z j
  simp only [zero_add] at h
  simp_rw [h]
  have he := (Shell.measurePreserving_translate hP z).lintegral_comp_emb
    (pairing_shellTranslateEquiv z).measurableEmbedding
    (fun j => localPairingRandomScore hP Creg r ν 0 j ^ (4 : ℕ))
  rw [he, localPairingFourthMoment]

end SpontaneousStochasticity.Pairing
