module

public import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.TailsTheorem.Carrier
import SpontaneousStochasticity.Closed.EventSupport

/-! # Restriction and dilation on a common full sample event -/

public section

namespace SpontaneousStochasticity.Deductions.Invariance

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MeasureTheory Set
open Interfaces.Event Interfaces.Gridselect
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {γ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The sign and dilation hull of the given full locus can be realized as
a selection event by choosing zero thresholds and unrestricted exit sets. -/
theorem full_dilation_hull {A : Set (ShellSequence d)}
    (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
    (hDil : ∀ m : ℤ, MeasurePreserving (Shell.dilate γ m) P.toMeasure P.toMeasure)
    (hNeg : MeasurePreserving ShellField.negateSequence P.toMeasure P.toMeasure) :
    let B := omegaStar γ 0 A (fun _ _ _ => 0) (fun _ _ => univ)
    MeasurableSet B ∧ P.toMeasure B = 1 ∧ B ⊆ A := by
  dsimp only
  have hlog (j : ShellSequence d) :
      limitThresholdLogBound 0 (fun _ _ _ => 0) j := by
    refine ⟨1, fun m _ => ?_⟩
    simp [limitThresholdLiminf]
  have he : omegaStar γ 0 A (fun _ _ _ => 0) (fun _ _ => univ) =
      selectionSymmetryHull γ A := by
    unfold omegaStar
    simp only [show {j : ShellSequence d | limitThresholdLogBound 0 (fun _ _ _ => 0) j} = univ
      from eq_univ_of_forall hlog, iInter_univ, inter_univ]
  rw [he]
  have hp (m : ℤ) (b : Bool) : MeasurePreserving
      (fun j => if b then ShellField.negateSequence (Shell.dilate γ m j) else Shell.dilate γ m j)
      P.toMeasure P.toMeasure := by
    cases b
    · simpa only [Bool.false_eq_true, ite_false] using hDil m
    · simpa only [ite_true, Function.comp_def] using hNeg.comp (hDil m)
  have hm : MeasurableSet (selectionSymmetryHull γ A) :=
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun b => hA.preimage (hp m b).measurable
  have hAe := (mem_ae_iff_prob_eq_one hA).mpr hfull
  refine ⟨hm, (mem_ae_iff_prob_eq_one hm).mp ?_, ?_⟩
  · have hh (m : ℤ) (b : Bool) := (hp m b).quasiMeasurePreserving.ae hAe
    filter_upwards [ae_all_iff.mpr (fun m => ae_all_iff.mpr (hh m))] with j hj
    exact mem_iInter.mpr fun m => mem_iInter.mpr fun b => hj m b
  · intro j hj
    have hh := mem_iInter.mp (mem_iInter.mp hj (0 : ℤ)) false
    simpa [Shell.dilate_zero] using hh

/-- A measure-preserving map of samples restricts to a measure-preserving
map between full subtypes whenever its image lies in the target subtype. -/
theorem preserving_full_subtypes {A B : Set (ShellSequence d)}
    (hA : MeasurableSet A) (hAf : P.toMeasure A = 1)
    (hB : MeasurableSet B) (hBf : P.toMeasure B = 1)
    {φ : ShellSequence d → ShellSequence d} (hφ : MeasurePreserving φ P.toMeasure P.toMeasure)
    (F : B → A) (hF : ∀ j, (F j).1 = φ j.1) :
    MeasurePreserving F (P.toMeasure.comap Subtype.val) (P.toMeasure.comap Subtype.val) := by
  have he : (Subtype.val : A → ShellSequence d) ∘ F = φ ∘ (Subtype.val : B → ShellSequence d) :=
    funext hF
  have hEmb := MeasurableEmbedding.subtype_coe hA
  have hm : Measurable F := hEmb.measurable_comp_iff.mp
    (he.symm ▸ hφ.measurable.comp measurable_subtype_coe)
  refine ⟨hm, hEmb.map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hm, he,
    ← Measure.map_map hφ.measurable measurable_subtype_coe,
    TailsTheorem.tails_full_subtype_map P hB hBf, hφ.map_eq,
    TailsTheorem.tails_full_subtype_map P hA hAf]

/-- At every start of the supplied locus the limit is also the fixed-start
weak limit of the canonical viscous laws. -/
theorem canonical_selected (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32)
    {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d γ} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hreg L) :
    selectedOnEvent hd hg hreg L := by
  intro j x
  let : MetricSpace (MarkovProcess.ContinuousPath (Vec d)) :=
    TopologicalSpace.metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := MarkovProcess.ContinuousPath (Vec d))
  apply e.isInducing.tendsto_nhds_iff.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := hL.2.2.2 j {x} isCompact_singleton ε hε
  have hsmall : ∀ᶠ ν : Ioi (0 : ℝ) in comap Subtype.val (𝓝[>] (0 : ℝ)), (ν : ℝ) < δ :=
    preimage_mem_comap (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))
  filter_upwards [hsmall] with ν hν
  exact hclose ν hν x (mem_singleton x)

end

end SpontaneousStochasticity.Deductions.Invariance
