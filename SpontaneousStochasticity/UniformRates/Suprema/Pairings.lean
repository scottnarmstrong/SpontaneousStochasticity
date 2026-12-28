module

public import SpontaneousStochasticity.UniformRates.Interfaces.Rates
import SpontaneousStochasticity.UniformRates.Suprema.Reduction
import SpontaneousStochasticity.UniformRates.FixedData
import SpontaneousStochasticity.Resolvent.Killed.ContinuousClass
import SpontaneousStochasticity.Resolvent.Killed.SampleExtension
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Measurability of the two pairing suprema in Proposition 2.5 -/

public section

namespace SpontaneousStochasticity.UniformRates.Suprema

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} {Q : Set (Vec d)}

/-- The bounded unit ball is second countable in the relative L² topology. -/
theorem unitLoad_secondCountable (Q : Set (Vec d)) : SecondCountableTopology (UnitLoad Q) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology (ScalarL2 Q) := Lp.SecondCountableTopology
  let : SecondCountableTopology (KilledBoundedLoad Q) :=
    TopologicalSpace.Subtype.secondCountableTopology
      {f : ScalarL2 Q | MemLp f ∞ (volume.restrict Q)}
  exact TopologicalSpace.Subtype.secondCountableTopology
    {f : KilledBoundedLoad Q | eLpNorm f.1 ∞ (volume.restrict Q) ≤ 1}

theorem continuous_load : Continuous (fun f : UnitLoad Q => f.1.1) :=
  continuous_subtype_val.comp continuous_subtype_val

variable [NeZero d] {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)

private theorem continuous_solution (j : ShellSequence d) (r : ℝ) (lam : Ioi (0 : ℝ)) :
    Continuous (fun p : Ioi (0 : ℝ) × UnitLoad (openCube (0 : Vec d) r) =>
      killedResolventOnSamples hg j 0 r p.1.2 lam.2.le p.2.1.1) := by
  by_cases hj : j ∈ OmegaReg d γ
  · simp only [killedResolventOnSamples, dite_eq_left hj]
    let Q := openCube (0 : Vec d) r
    have hc : Continuous (fun p : Ioi (0 : ℝ) × UnitLoad Q => (p.1, p.2.1.1)) :=
      continuous_fst.prodMk ((continuous_load (Q := Q)).comp continuous_snd)
    let R (p : Ioi (0 : ℝ) × ScalarL2 Q) :=
      killedResolvent hg ⟨j, hj⟩ 0 r p.1.2 lam.2.le p.2
    have hR : Continuous R := killedResolvent_continuous_class hg ⟨j, hj⟩ 0 r lam.2.le
    change Continuous (R ∘ fun p : Ioi (0 : ℝ) × UnitLoad Q => (p.1, p.2.1.1))
    exact hR.comp hc
  · simp only [killedResolventOnSamples, dite_eq_right hj]
    exact continuous_const

private theorem gradient_test (r : ℝ) (lam : Ioi (0 : ℝ))
    (f g : UnitLoad (openCube (0 : Vec d) r)) :
    Measurable (fun p : ShellSequence d × Ioi (0 : ℝ) => ENNReal.ofReal
      |p.2.1 * inner ℝ
        (gradient (killedResolventOnSamples hg (ShellField.negateSequence p.1)
          0 r p.2.2 lam.2.le g.1.1))
        (gradient (killedResolventOnSamples hg p.1 0 r p.2.2 lam.2.le f.1.1))|) := by
  have hf := (killedResolventOnSamples_measurable hg (0 : Vec d) r lam.2.le).comp
    (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := f.1.1))))
  have ha := (killedResolventOnSamples_adjoint_measurable hg (0 : Vec d) r lam.2.le).comp
    (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := g.1.1))))
  have hi := (continuous_inner (𝕜 := ℝ)).measurable.comp
    ((gradient.continuous.measurable.comp ha).prodMk (gradient.continuous.measurable.comp hf))
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    ((measurable_subtype_coe.comp measurable_snd).mul hi))

private theorem gradient_continuous (j : ShellSequence d) (r : ℝ) (lam t : Ioi (0 : ℝ)) :
    Continuous (fun f : UnitLoad (openCube (0 : Vec d) r) =>
      gradient (killedResolventOnSamples hg j 0 r t.2 lam.2.le f.1.1)) := by
  let Q := openCube (0 : Vec d) r
  have ht : Continuous (fun f : UnitLoad Q => (t, f)) := continuous_const.prodMk continuous_id
  have hc := (continuous_solution hg j r lam).comp ht
  exact gradient.continuous.comp hc

/-- The supremum over both loads is jointly measurable in sample and viscosity. -/
theorem gradientSup_measurable (M : ℕ+) (lam : Ioi (0 : ℝ)) :
    Measurable (fun p : ShellSequence d × Ioi (0 : ℝ) => gradientSup hg M lam p.2 p.1) := by
  let r := (3 : ℝ) ^ (M : ℕ)
  let Q := openCube (0 : Vec d) r
  let : SecondCountableTopology (UnitLoad Q) := unitLoad_secondCountable Q
  have hc (j : ShellSequence d) (t : Ioi (0 : ℝ)) := gradient_continuous hg j r lam t
  unfold gradientSup
  dsimp only
  apply measurable_sup
  · intro f
    apply measurable_sup
    · exact gradient_test hg r lam f
    · intro p
      exact (ENNReal.continuous_ofReal.comp (continuous_const.mul
        ((hc (ShellField.negateSequence p.1) p.2).inner (𝕜 := ℝ) continuous_const)).abs).lowerSemicontinuous
  · intro p
    refine lowerSemicontinuous_iSup fun g => ?_
    exact (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (continuous_const.inner (𝕜 := ℝ) (hc p.1 p.2))).abs).lowerSemicontinuous

omit [NeZero d] in
/-- The L¹ norm is a supremum of continuous L² tests on a finite cube. -/
private theorem oscillation_measurable [IsFiniteMeasure (volume.restrict Q)]
    {X : Type*} [MeasurableSpace X] (F : X → UnitLoad Q → ScalarL2 Q)
    (hm : ∀ f, Measurable (fun x => F x f)) (hc : ∀ x, Continuous (F x)) :
    Measurable (fun x => ⨆ f, eLpNorm (F x f) 1 (volume.restrict Q)) := by
  let : SecondCountableTopology (UnitLoad Q) := unitLoad_secondCountable Q
  simp_rw [l1_eq_sup_inner]
  apply measurable_sup
  · intro f
    apply measurable_sup
    · intro g
      exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((continuous_inner (𝕜 := ℝ)).measurable.comp (measurable_const.prodMk (hm f))))
    · intro x
      exact (ENNReal.continuous_ofReal.comp (continuous_load.inner (𝕜 := ℝ)
        continuous_const).abs).lowerSemicontinuous
  · intro x
    exact lowerSemicontinuous_iSup fun g =>
      (ENNReal.continuous_ofReal.comp (continuous_const.inner (𝕜 := ℝ) (hc x)).abs).lowerSemicontinuous

private theorem sample_measurable (r : ℝ) (lam t : Ioi (0 : ℝ))
    (f : UnitLoad (openCube (0 : Vec d) r)) :
    Measurable (fun j : ShellSequence d =>
      toL2 (killedResolventOnSamples hg j 0 r t.2 lam.2.le f.1.1)) := by
  have h : Measurable (fun j : ShellSequence d => (j, t, f.1.1)) :=
    measurable_id.prodMk measurable_const
  have hc := (killedResolventOnSamples_measurable hg (0 : Vec d) r lam.2.le).comp h
  exact toL2.continuous.measurable.comp hc

omit [NeZero d] in
private theorem l1_square [IsFiniteMeasure (volume.restrict Q)] {X : Type*} [MeasurableSpace X]
    (ν : Ioi (0 : ℝ)) (R : X → Ioi (0 : ℝ) → UnitLoad Q → ScalarL2 Q)
    (hm : ∀ t f, Measurable (fun j => R j t f))
    (hc : ∀ j, Continuous (fun p : Ioi (0 : ℝ) × UnitLoad Q => R j p.1 p.2)) :
    Measurable (fun j => ⨆ s, ⨆ t, ⨆ _ : s ≤ ν, ⨆ _ : t ≤ ν,
      ⨆ f, eLpNorm (R j s f - R j t f : ScalarL2 Q) 1 (volume.restrict Q)) := by
  refine measurable_square (· ≤ ν) (fun j s t =>
    ⨆ f, eLpNorm (R j s f - R j t f : ScalarL2 Q) 1 (volume.restrict Q)) ?_ ?_
  · intro s t
    refine oscillation_measurable (fun j f => R j s f - R j t f)
      (fun f => (hm s f).sub (hm t f)) fun j => ?_
    have h (u : Ioi (0 : ℝ)) : Continuous (fun f => R j u f) :=
      (hc j).comp (show Continuous (fun f : UnitLoad Q => (u, f)) from
        continuous_const.prodMk continuous_id)
    exact (h s).sub (h t)
  · intro j
    simp_rw [l1_eq_sup_inner]
    refine lowerSemicontinuous_iSup fun f => lowerSemicontinuous_iSup fun g => ?_
    have h : Continuous (fun t => R j t f) :=
      (hc j).comp (show Continuous (fun t : Ioi (0 : ℝ) => (t, f)) from
        continuous_id.prodMk continuous_const)
    exact (ENNReal.continuous_ofReal.comp (continuous_const.inner (𝕜 := ℝ)
      ((h.comp continuous_fst).sub (h.comp continuous_snd))).abs).lowerSemicontinuous

/-- The operator oscillation is measurable on the whole square of positive
viscosities up to the prescribed endpoint. -/
theorem resolventSup_measurable (M : ℕ+) (lam ν : Ioi (0 : ℝ)) :
    Measurable (resolventSup (d := d) hg M lam ν) := by
  let r := (3 : ℝ) ^ (M : ℕ)
  let Q := openCube (0 : Vec d) r
  let : IsFiniteMeasure (volume.restrict Q) :=
    (killed_openCube_domain (0 : Vec d) r).isFiniteMeasure_restrict_volume
  let R (j : ShellSequence d) (t : Ioi (0 : ℝ)) (f : UnitLoad Q) :=
    toL2 (killedResolventOnSamples hg j 0 r t.2 lam.2.le f.1.1)
  have hm (t : Ioi (0 : ℝ)) (f : UnitLoad Q) : Measurable (fun j => R j t f) :=
    sample_measurable hg r lam t f
  have hc (j : ShellSequence d) :
      Continuous (fun p : Ioi (0 : ℝ) × UnitLoad Q => R j p.1 p.2) :=
    toL2.continuous.comp (continuous_solution hg j r lam)
  unfold resolventSup
  dsimp only
  exact l1_square ν R hm hc

end SpontaneousStochasticity.UniformRates.Suprema
