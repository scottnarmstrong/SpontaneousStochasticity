module

public import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Regularity
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Primitive
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Recovery
import SpontaneousStochasticity.Shell.SampleSpace
import SpontaneousStochasticity.Grad.Realization
import Algsuperdiff.Assumptions.ShellField.TranslationAction
import Homogenization.Sobolev.Foundations.MeanZero

/-! # Lower-shell measurable potentials pinned at zero -/

public section

namespace SpontaneousStochasticity.BlockExpansion.BelowCutoff

open Homogenization MeasureTheory Filter Interfaces.Common
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ} {γ cstar R : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Grad

private theorem lower_shift (r : ℤ) :
    let _ : MeasurableSpace (ShellSequence d) := Shell.lowerSigma r Set.univ
    Measurable (fun p : ShellSequence d × Vec d => ShellField.translateSequence p.2 p.1) := by
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma r Set.univ
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  rintro ⟨⟨n, hn⟩, ⟨x, _⟩⟩
  have hn' : Measurable (fun ω : ShellSequence d => ω n) := by
    apply Shell.measurable_shellField_iff_eval.mpr
    intro y
    apply Measurable.of_comap_le
    change _ ≤ Shell.restrictionSigma (Set.Iic r) Set.univ
    rw [Shell.restrictionSigma_eq_iSup]
    exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le y (le_iSup_of_le trivial le_rfl)))
  have hm : Measurable (fun p : ShellSequence d × Vec d =>
      p.2 +ᵥ ShellField.valuePath (p.1 n)) :=
    ShellField.measurable_vadd_joint.comp
      (measurable_snd.prodMk (ShellField.measurable_valuePath.comp (hn'.comp measurable_fst)))
  exact (continuous_eval_const x).measurable.comp hm

private theorem old_recovery (r : ℤ) {G : ShellSequence d → HilbertVec d}
    (hG : @Measurable _ _ (Shell.lowerSigma r Set.univ) _ G) :
    ∃ f : ShellSequence d → Vec d → ℝ, Measurable (Function.uncurry f) ∧
    (∀ x, @Measurable _ _ (Shell.lowerSigma r Set.univ) _ (fun ω => f ω x)) ∧
    ∀ ω (g' : Vec d → Vec d) (v : Vec d → ℝ),
      (fun x => (shellRealization G ω x).toVec) =ᵐ[volume] g' →
      Continuous v → Primitive g' v → ∀ x, f ω x = v x - v 0 := by
  have hle := Shell.restrictionSigma_le_ambient (d := d) (Set.Iic r) Set.univ
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma r Set.univ
  let g := fun ω x => (shellRealization G ω x).toVec
  have hm : Measurable (Function.uncurry (fun ω x => HilbertVec.ofVec (g ω x))) := by
    simp only [g, HilbertVec.ofVec_toVec]
    exact hG.comp (lower_shift r)
  obtain ⟨f, hf, he⟩ := recover hm
  refine ⟨f, ?_, fun _ => hf.comp measurable_prodMk_right, he⟩
  exact hf.comp ((measurable_fst.mono le_rfl hle).prodMk measurable_snd)

private theorem subtract_origin {v : Vec d → ℝ} {g : Vec d → Vec d} (h : Primitive g v) :
    Primitive g (fun x => v x - v 0) := by
  intro z n
  let : IsFiniteMeasure (volumeMeasureOn (cube z n)) := (cube_domain z n).isFiniteMeasure_restrict_volume
  obtain ⟨w, hw, hg⟩ := h z n
  refine ⟨w.addConst (-v 0), ?_, ?_⟩
  · filter_upwards [hw] with x hx
    rw [H1Function.addConst_apply, hx, sub_eq_add_neg]
  · filter_upwards [hg] with x hx
    rw [H1Function.grad_addConst, hx]

/-- Existence in Lemma 4.14. The same recovered potential works on the entire
exhaustion and its point values are measurable before completing the σ-field. -/
theorem exists_pinned (hs : stationaryGradientsStmt) (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d) {b : ℝ}
    (h : ∀ z : Vec d, ∀ᵐ ω ∂P.toMeasure, ∃ X, Interior R b ν r z X ω) :
    ∃ v, Pinned hP ν r adj e v := by
  obtain ⟨G, hG, he⟩ := ((hs d γ cstar P hP r ν adj).2 e).2.2.2.1
  obtain ⟨f, hf, hfm, hrec⟩ := old_recovery r hG.measurable
  refine ⟨f, hf, hfm, ?_⟩
  filter_upwards [continuous_primitive hs hP ν r adj e h, harmonic hs hP ν r adj e,
    ae_ae_shellRealization_congr hP he.symm] with ω hv ha hω
  obtain ⟨v, hc, hv⟩ := hv
  have hg : (fun x => (shellRealization G ω x).toVec) =ᵐ[volume] gradient hP ν r adj e ω := by
    filter_upwards [hω] with x hx
    rw [hx]
    rfl
  have heq : f ω = fun x => v x - v 0 := funext (hrec ω _ _ hg hc hv)
  rw [heq]
  refine ⟨hc.sub continuous_const, sub_self _, fun N => ?_⟩
  rw [triadic_eq]
  obtain ⟨w, hw, hwg⟩ := subtract_origin hv 0 N.val
  exact ⟨w, hw, hwg, ha _ _ _ hwg⟩

end SpontaneousStochasticity.BlockExpansion.BelowCutoff
