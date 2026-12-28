module

public import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Composite.BlockClass
import SpontaneousStochasticity.Shell.Restrictions

/-! # The σ-algebras of the shells entering cutoff and block fields -/

public section

namespace SpontaneousStochasticity.Fixed

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3.Cutoff Homogenization MeasureTheory Blocks

private theorem fixed_shellIndex_shift {d : ℕ} (I : Set ℤ) (y : Vec d) :
    @Measurable (ShellSequence d) (ShellSequence d) (shellIndexSigma I)
      (shellIndexSigma I) (ShellField.translateSequence y) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap _ (Algsuperdiff.Probability.indexSigma id I) ≤ _
  rw [Algsuperdiff.Probability.indexSigma, MeasurableSpace.comap_iSup]
  refine iSup_le fun k => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hk => ?_
  rw [MeasurableSpace.comap_comp]
  exact ((ShellField.measurable_translate y).comp
    (measurable_shellCoordinate_shellIndexSigma hk)).comap_le

private theorem fixed_retained_cutoff_index_measurable {d : ℕ} (r : ℤ)
    (I : Finset ℤ) (x : Vec d) :
    @Measurable (ShellSequence d) (Mat d) (shellIndexSigma (Set.Iic r)) _
      (fun ω => retainedShellSum r ∅ I ω x) := by
  let J : Set ℤ := {k | k ≤ r ∧ k ∉ (∅ : Finset ℤ)}
  have hσ : Shell.restrictionSigma (d := d) J Set.univ ≤ shellIndexSigma (Set.Iic r) := by
    rw [Shell.restrictionSigma_eq_iSup]
    refine iSup_le fun n => iSup_le fun hn => iSup_le fun y => iSup_le fun _ => ?_
    exact ((ShellField.measurable_eval y).comp
      (measurable_shellCoordinate_shellIndexSigma (show n ∈ Set.Iic r from hn.1))).comap_le
  exact ((continuous_eval_const x).measurable.comp (measurable_retainedShellSum r ∅ I)).mono hσ le_rfl

/-- All translations preserve the σ-algebra of the entering shells, and
the coefficient value is measurable in that σ-algebra in either orientation. -/
theorem fixed_field_entering_shells {d : ℕ} {γ : ℝ} {m r : ℤ}
    {κ : ShellSequence d → Vec d → Mat d} {G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}}
    (h : Interfaces.Fixed.isFixedCutoffField γ m r κ G) :
    (∀ y : Vec d, @Measurable _ _ G.1 G.1 (ShellField.translateSequence y)) ∧
      ∀ x : Vec d, @Measurable _ _ G.1 _ (fun ω => κ ω x) := by
  let : MeasurableSMul ℝ (Mat d) :=
    inferInstanceAs (MeasurableSMul ℝ (Fin d → Fin d → ℝ))
  obtain ⟨adjoint, h⟩ := h
  dsimp only at h
  let sign : ℝ := if adjoint then -1 else 1
  rcases h with ⟨rfl, hG, rfl⟩ | ⟨c₁, _, _, hh, rfl, h₀, hh₀, hh₀₄, h⟩
  · rw [hG]
    exact ⟨fixed_shellIndex_shift _, fun x => (fixed_retained_cutoff_index_measurable _ ∅ x).const_smul sign⟩
  · rcases h with ⟨hG, rfl⟩ | ⟨hG, hκ | hκ⟩
    · rw [hG]
      have hm := Composite.composite_neutralBlock_measurable (d := d) m (blockWidth c₁ γ) h₀
        (by omega) (by omega)
      exact ⟨fixed_shellIndex_shift _, fun x => ((measurable_pi_apply x).comp hm).const_smul sign⟩
    · subst κ
      rw [hG]
      exact ⟨fixed_shellIndex_shift _, fun x => (fixed_retained_cutoff_index_measurable _ ∅ x).const_smul sign⟩
    · subst κ
      rw [hG]
      exact ⟨fixed_shellIndex_shift _, fun x =>
        (fixed_retained_cutoff_index_measurable _ (Finset.Ioc m (m + h₀)) x).const_smul sign⟩

end SpontaneousStochasticity.Fixed
