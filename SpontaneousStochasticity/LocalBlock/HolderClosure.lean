module

public import SpontaneousStochasticity.Pairing.Basic
import Mathlib.Topology.DenseEmbedding

/-! # The Hölder seminorm on the closed fine window -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Pairing
open scoped ENNReal

/-- A load that is continuous on the closed window has the same
positive-order seminorm on the open window and its closure, whenever the
open-window seminorm is finite. -/
theorem localBlock_holderSeminorm_closure {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {U : Set (Vec d)} (α : ℝ) (hα : 0 < α) (F : Vec d → E)
    (hF : ContinuousOn F (closure U))
    (hf : pairingHolderSeminormOn U α F < ∞) :
    pairingHolderSeminormOn (closure U) α F ≤ pairingHolderSeminormOn U α F := by
  let K := (pairingHolderSeminormOn U α F).toReal
  let e : U → closure U := Set.inclusion subset_closure
  have he : DenseRange e := (denseRange_inclusion_iff subset_closure).2 subset_rfl
  have hd (x y : Vec d) (hxy : x ≠ y) : 0 < euclideanDist x y ^ α := by
    apply Real.rpow_pos_of_pos
    rw [euclideanDist_eq_norm_sub_ofVec]
    apply norm_pos_iff.mpr
    intro h
    exact hxy ((HilbertVec.continuousLinearEquivVec d).symm.injective (sub_eq_zero.mp h))
  have hpoint (x y : U) : ‖F x.1 - F y.1‖ ≤ K * euclideanDist x.1 y.1 ^ α := by
    by_cases hxy : x.1 = y.1
    · rw [hxy, sub_self, norm_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
    · apply (div_le_iff₀ (hd _ _ hxy)).mp
      have hh : ENNReal.ofReal (‖F x.1 - F y.1‖ / euclideanDist x.1 y.1 ^ α) ≤
          pairingHolderSeminormOn U α F :=
        le_iSup_of_le x.1 (le_iSup_of_le x.2 (le_iSup_of_le y.1 (le_iSup_of_le y.2
          (le_iSup (fun _ : x.1 ≠ y.1 => _) hxy))))
      exact (ENNReal.ofReal_le_iff_le_toReal hf.ne).1 hh
  have hc : Continuous (fun x : closure U => F x.1) :=
    continuousOn_iff_continuous_domRestrict.1 hF
  have hClosed : IsClosed {p : closure U × closure U |
      ‖F p.1.1 - F p.2.1‖ ≤ K * euclideanDist p.1.1 p.2.1 ^ α} := by
    apply isClosed_le (((hc.comp continuous_fst).sub (hc.comp continuous_snd)).norm)
    apply Continuous.const_mul
    apply Continuous.rpow_const
    · simp only [euclideanDist_eq_norm_sub_ofVec]
      exact (((HilbertVec.continuousLinearEquivVec d).symm.continuous.comp
        (continuous_subtype_val.comp continuous_fst)).sub
        ((HilbertVec.continuousLinearEquivVec d).symm.continuous.comp
          (continuous_subtype_val.comp continuous_snd))).norm
    · intro _
      exact Or.inr hα.le
  have hcl (x y : closure U) : ‖F x.1 - F y.1‖ ≤ K * euclideanDist x.1 y.1 ^ α :=
    he.induction_on₂ hClosed hpoint x y
  unfold pairingHolderSeminormOn
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hxy => ?_
  have hxy' := (div_le_iff₀ (hd x y hxy)).mpr (hcl ⟨x, hx⟩ ⟨y, hy⟩)
  exact (ENNReal.ofReal_le_ofReal hxy').trans_eq (ENNReal.ofReal_toReal hf.ne)

end SpontaneousStochasticity.LocalBlock
