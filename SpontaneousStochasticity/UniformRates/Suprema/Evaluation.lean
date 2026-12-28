module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.UniformRates.Suprema.Modulus
import SpontaneousStochasticity.UniformRates.Suprema.Pairings
import SpontaneousStochasticity.Resolvent.Killed.LocalUniformLimit
import SpontaneousStochasticity.Resolvent.Killed.ContinuousClass
import SpontaneousStochasticity.Resolvent.Killed.SampleExtension

/-! # Evaluation of both signed representatives at unit discount -/

public section

namespace SpontaneousStochasticity.UniformRates.Suprema

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set Pairing
open DivergenceFormProcess.Form ZeroTraceSobolev Filter Topology
open scoped ENNReal

variable {d : ℕ} [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)

private theorem continuous_class (j : OmegaReg d γ) :
    let Q := openCube (0 : Vec d) 3
    Continuous (fun p : Ioi (0 : ℝ) × UnitLoad Q =>
      toL2 (killedResolvent hg j 0 3 p.1.2 zero_le_one p.2.1.1)) := by
  intro Q
  let R (p : Ioi (0 : ℝ) × ScalarL2 Q) := killedResolvent hg j 0 3 p.1.2 zero_le_one p.2
  have hR : Continuous R := killedResolvent_continuous_class hg j 0 3 zero_le_one
  let F (p : Ioi (0 : ℝ) × UnitLoad Q) := (p.1, p.2.1.1)
  have hF : Continuous F :=
    continuous_fst.prodMk ((continuous_load (Q := Q)).comp continuous_snd)
  change Continuous (toL2 (U := Q) ∘ R ∘ F)
  exact toL2.continuous.comp (hR.comp hF)

private theorem regular_continuous (h : cubeHolderStmt) (j : OmegaReg d γ) :
    let Q := openCube (0 : Vec d) 3
    Continuous (fun p : (Ioi (0 : ℝ) × UnitLoad Q) × closure Q =>
      killedResolventRep hd hg j 0 zero_lt_three p.1.1.2 zero_le_one p.1.2.1.1 p.1.2.1.2 p.2) := by
  intro Q
  let P := Ioi (0 : ℝ) × UnitLoad Q
  let U (p : P) := toL2 (killedResolvent hg j 0 3 p.1.2 zero_le_one p.2.1.1)
  let V (p : P) := killedResolventRep hd hg j 0 zero_lt_three p.1.2 zero_le_one p.2.1.1 p.2.1.2
  have hae (p : P) : ∀ᵐ y ∂volume.restrict Q, ∀ hy : y ∈ closure Q, U p y = V p ⟨y, hy⟩ :=
    ((killedResolventRep_spec hd hg j 0 zero_lt_three p.1.2 zero_le_one
      p.2.1.1 p.2.1.2 _).mpr rfl).2
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨p, x⟩
  apply killed_continuousAt_rep_eval (killed_openCube_domain 0 3) hae p x
    (continuous_class hg j).continuousAt
  intro ε he
  obtain ⟨α, C, ha, hC, hv⟩ := uniform_holder hg j hd h (half_pos p.1.2)
  obtain ⟨r, hr, hmod⟩ := common_radius x ha hC he
  have ht : Continuous (fun q : P => q.1.1) := continuous_subtype_val.comp continuous_fst
  refine ⟨r, hr, ?_⟩
  filter_upwards [(tendsto_order.mp (ht.continuousAt (x := p))).1 _ (half_lt_self p.1.2)]
    with q hq
  exact hmod (V q) (hv q.1 hq.le q.2)

/-- For each sample and sign, evaluation is jointly continuous in positive
viscosity, the load in the relative L² topology and the closed-cube point. -/
theorem unitRep_continuous (h : cubeHolderStmt) (j : ShellSequence d) (b : Bool) :
    let Q := openCube (0 : Vec d) 3
    Continuous (fun p : (Ioi (0 : ℝ) × UnitLoad Q) × closure Q =>
      unitRep hd hg j b p.1.1 p.1.2 p.2) := by
  intro Q
  by_cases hj : j ∈ OmegaReg d γ
  · simp only [unitRep, killedExtendRegular, dite_eq_left hj]
    exact regular_continuous hd hg h (if b then killedNegateSample ⟨j, hj⟩ else ⟨j, hj⟩)
  · simp only [unitRep, killedExtendRegular, dite_eq_right hj, ContinuousMap.zero_apply]
    exact continuous_const

private theorem unitRep_eval (j : ShellSequence d) (b : Bool) (ν : Ioi (0 : ℝ))
    (f : UnitLoad (openCube (0 : Vec d) 3)) (x : closure (openCube (0 : Vec d) 3)) :
    unitRep hd hg j b ν f x = killedResolventRepOnSamples hd hg
      (if b then ShellField.negateSequence j else j) 0 zero_lt_three ν zero_le_one f.1 x := by
  cases b
  · by_cases hj : j ∈ OmegaReg d γ <;>
      simp [unitRep, killedExtendRegular, killedResolventRepOnSamples, hj]
  · have hn : ShellField.negateSequence j ∈ OmegaReg d γ ↔ j ∈ OmegaReg d γ :=
      Model.omegaReg_signInvariant j
    by_cases hj : j ∈ OmegaReg d γ
    · simp [unitRep, killedExtendRegular, killedResolventRepOnSamples, hj, hn.mpr hj,
        killedNegateSample]
    · simp [unitRep, killedExtendRegular, killedResolventRepOnSamples, hj, mt hn.mp hj]

/-- Joint sample and viscosity measurability for each point and load,
including the adjoint and the zero extension away from regular samples. -/
theorem unitRep_measurable (b : Bool) (f : UnitLoad (openCube (0 : Vec d) 3))
    (x : closure (openCube (0 : Vec d) 3)) :
    Measurable (fun p : ShellSequence d × Ioi (0 : ℝ) => unitRep hd hg p.1 b p.2 f x) := by
  simp_rw [unitRep_eval]
  let S (j : ShellSequence d) := if b then ShellField.negateSequence j else j
  have hS : Measurable S := by
    cases b
    · exact measurable_id
    · exact ShellField.measurable_negateSequence
  let Q := openCube (0 : Vec d) 3
  let F (p : ShellSequence d × Ioi (0 : ℝ)) := (S p.1, (p.2, f.1), x)
  let R (p : ShellSequence d × (Ioi (0 : ℝ) × KilledBoundedLoad Q) × closure Q) :=
    killedResolventRepOnSamples hd hg p.1 0 zero_lt_three p.2.1.1 zero_le_one p.2.1.2 p.2.2
  have hp : Measurable F :=
    (hS.comp measurable_fst).prodMk ((measurable_snd.prodMk measurable_const).prodMk
      measurable_const)
  have hR : Measurable R :=
    killedResolventRepOnSamples_measurable_eval hd hg 0 zero_lt_three zero_le_one
  change Measurable (R ∘ F)
  exact hR.comp hp

end SpontaneousStochasticity.UniformRates.Suprema
