module

public import SpontaneousStochasticity.Goodexit.PercolationTail
public import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Algsuperdiff.Section3.Cutoff.Symmetry

/-!
# Signed exit depth and its translated law

On the regular event, take the maximum of the positive and negative cutoff
depths, then translate the sample. The depth is infinite off the regular event.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section5.Support Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The simultaneous depth at the origin on the two signed shell samples. -/
@[expose] noncomputable def centeredExitDepth
    (M : ABKModel d) (Creg C0 ep : ℝ) (m : ℤ) (j : ShellSequence d) : ℕ∞ :=
  Function.extend (Subtype.val : OmegaReg d M.gamma → ShellSequence d)
    (fun j =>
      let ω := Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos j
      max (cutoffExitDepth M Creg C0 ep m ω)
        (cutoffExitDepth M Creg C0 ep m (negateCutoffSample ω))) (fun _ => ⊤) j

/-- At each translated cube, apply the centered depth to the translated shell
sequence. This equality holds on the whole sample space. -/
@[expose] noncomputable def translatedExitDepth
    (M : ABKModel d) (Creg C0 ep : ℝ) (m : ℤ) (z : Vec d) (j : ShellSequence d) : ℕ∞ :=
  centeredExitDepth M Creg C0 ep m (ShellField.translateSequence z j)

theorem centeredExitDepth_on_regular
    (M : ABKModel d) (Creg C0 ep : ℝ) (m : ℤ) (j : OmegaReg d M.gamma) :
    let ω := Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos j
    centeredExitDepth M Creg C0 ep m j.1 =
      max (cutoffExitDepth M Creg C0 ep m ω)
        (cutoffExitDepth M Creg C0 ep m (negateCutoffSample ω)) :=
  Subtype.val_injective.extend_apply _ _ _

theorem centeredExitDepth_of_not_regular
    (M : ABKModel d) (Creg C0 ep : ℝ) (m : ℤ) {j : ShellSequence d}
    (hj : j ∉ OmegaReg d M.gamma) : centeredExitDepth M Creg C0 ep m j = ⊤ := by
  unfold centeredExitDepth
  apply Function.extend_apply'
  rintro ⟨j', rfl⟩
  exact hj j'.2

theorem centeredExitDepth_measurable
    (M : ABKModel d) (Creg C0 ep : ℝ) (m : ℤ) :
    Measurable (centeredExitDepth M Creg C0 ep m) := by
  have hc : Measurable (Gauge.cutoffSampleOfOmegaReg (d := d) M.shellPrefix.gamma_pos) :=
    measurable_subtype_coe.subtype_mk
  have hpos := (cutoffExitDepth_measurable M Creg C0 ep m).comp hc
  have hneg := (cutoffExitDepth_measurable M Creg C0 ep m).comp
    (measurable_negateCutoffSample.comp hc)
  have hmax : Measurable (fun p : ℕ∞ × ℕ∞ => max p.1 p.2) := Measurable.of_discrete
  exact (MeasurableEmbedding.subtype_coe (Model.omegaReg_measurableSet M.gamma)).measurable_extend
    (hmax.comp (hpos.prodMk hneg)) measurable_const

theorem translatedExitDepth_measurable
    (M : ABKModel d) (Creg C0 ep : ℝ) (m : ℤ) (z : Vec d) :
    Measurable (translatedExitDepth M Creg C0 ep m z) :=
  (centeredExitDepth_measurable M Creg C0 ep m).comp (ShellField.measurable_translateSequence z)

private theorem map_shell_translate (M : ABKModel d) (z : Vec d) :
    Measure.map (ShellField.translateSequence z) M.P.toMeasure = M.P.toMeasure := by
  rw [← map_cutoffSampleLaw_val M, Measure.map_map
    (ShellField.measurable_translateSequence z) measurable_subtype_coe]
  change Measure.map ((Subtype.val : CutoffSample d → ShellSequence d) ∘ translateCutoffSample z)
    (cutoffSampleLaw M).toMeasure = _
  rw [← Measure.map_map measurable_subtype_coe (measurable_translateCutoffSample z),
    map_translateCutoffSample_cutoffSampleLaw]

/-- Stationarity transports the tail of the centered signed depth to any
center, with one simultaneous witness for both signs. -/
theorem translatedExitDepth_tail (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Creg : ℝ, 0 < Creg ∧
      ∀ Cinj : ℝ, 0 < Cinj →
        ∃ gamma0 c C : ℝ, 0 < gamma0 ∧ 0 < c ∧ 0 < C ∧
          ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ gamma0 →
          ∀ ep : ℝ, ep ∈ Icc (C * Real.sqrt M.gamma *
            Real.rpow |Real.log M.gamma| (7 / 2)) (1 / 4) →
          ∀ (m : ℤ) (z : Vec d) (N : ℕ), 1 ≤ N →
            M.P.toMeasure {j | (N : ℕ∞) < translatedExitDepth M Creg (siteThresholdConst Cinj) ep m z j}
              ≤ ENNReal.ofReal (2 * Real.exp (-(c * ep ^ (2 : ℕ) * M.gamma⁻¹ *
                |Real.log M.gamma| ^ (-6 : ℤ) * (3 : ℝ) ^ N))) := by
  obtain ⟨Creg, hCreg, hmain⟩ := cutoffExitDepth_tail d cstar hcstar
  refine ⟨Creg, hCreg, fun Cinj hCinj => ?_⟩
  obtain ⟨gamma0, c, C, hg0, hc, hC, htail⟩ := hmain Cinj hCinj
  refine ⟨gamma0, c, C, hg0, hc, hC, ?_⟩
  intro M hcs hgamma ep hep m z N hN
  let C0 := siteThresholdConst Cinj
  let D := cutoffExitDepth M Creg C0 ep m
  let S : Set (ShellSequence d) := {j | (N : ℕ∞) < centeredExitDepth M Creg C0 ep m j}
  let A : Set (CutoffSample d) := {ω | (N : ℕ∞) < D ω}
  have hmD := cutoffExitDepth_measurable M Creg C0 ep m
  have hmA : MeasurableSet A := hmD (t := Ioi (N : ℕ∞)) MeasurableSet.of_discrete
  have hmS : MeasurableSet S := (centeredExitDepth_measurable M Creg C0 ep m)
    (t := Ioi (N : ℕ∞)) MeasurableSet.of_discrete
  let μ := (cutoffSampleLaw M).toMeasure
  have hNtail := htail M hcs hgamma ep hep m N hN
  change μ A ≤ _ at hNtail
  have hneg : μ (negateCutoffSample ⁻¹' A) = μ A := by
    rw [← Measure.map_apply measurable_negateCutoffSample hmA,
      map_negateCutoffSample_cutoffSampleLaw]
  have hP : ShellLaw d M.gamma cstar M.P :=
    ⟨M.shellPrefix, M.J1, M.J2, M.J3, M.J4, by
      exact hcs⟩
  have hreg := (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet M.gamma)).2
    (Model.omegaReg_measure_eq_one M.P hP)
  have hreg' : ∀ᵐ ω ∂μ, ω.1 ∈ OmegaReg d M.gamma := by
    change ∀ᵐ ω ∂μ, (Subtype.val : CutoffSample d → ShellSequence d) ω ∈ OmegaReg d M.gamma
    apply (ae_map_iff (f := (Subtype.val : CutoffSample d → ShellSequence d))
      measurable_subtype_coe.aemeasurable (Model.omegaReg_measurableSet M.gamma)).1
    rw [show μ = (cutoffSampleLaw M).toMeasure from rfl, map_cutoffSampleLaw_val]
    exact hreg
  have hsub : (Subtype.val : CutoffSample d → ShellSequence d) ⁻¹' S
      ≤ᵐ[μ] A ∪ (negateCutoffSample ⁻¹' A) := by
    filter_upwards [hreg'] with ω hω hmem
    have hωeq : Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos ⟨ω.1, hω⟩ = ω :=
      Subtype.ext rfl
    change (N : ℕ∞) < centeredExitDepth M Creg C0 ep m ω.1 at hmem
    rw [centeredExitDepth_on_regular M Creg C0 ep m ⟨ω.1, hω⟩, hωeq, lt_max_iff] at hmem
    exact hmem
  change M.P.toMeasure (ShellField.translateSequence z ⁻¹' S) ≤ _
  rw [← Measure.map_apply (ShellField.measurable_translateSequence z) hmS,
    map_shell_translate, ← map_cutoffSampleLaw_val M,
    Measure.map_apply measurable_subtype_coe hmS]
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hneg, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, two_mul]
  exact add_le_add hNtail hNtail

end SpontaneousStochasticity.Goodexit
