module

public import SpontaneousStochasticity.Viscous.Tests.Basic
public import SpontaneousStochasticity.Viscous.Tests.Cube
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.Cubes
public import SpontaneousStochasticity.Statements.Defs.OpenCube

public import SpontaneousStochasticity.Viscous.Assembly.Law
import SpontaneousStochasticity.Deductions.Viscosity.Selection

/-! # Uniqueness by smooth occupations on centered cubes -/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Homogenization MarkovProcess.Semigroup MeasureTheory Filter Topology
open scoped BoundedContinuousFunction Distributions
open PathResults Deductions.Viscosity

variable {d : ℕ} {gamma : ℝ} {hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32}
  {j : OmegaReg d gamma} {nu : {v : ℝ // 0 < v}}

private theorem eventually_mem_viscous_exhaustion (x : Vec d) :
    ∀ᶠ m : ℕ in atTop, x ∈ wholeSpaceCube d m := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)
  filter_upwards [hp.eventually_gt_atTop ‖x‖] with m hm
  refine mem_wholeSpaceCube_iff.mpr fun i ↦ abs_lt.mp ?_
  exact (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans_lt hm

/-- Every family satisfying the cube characterization agrees with the selected
law on account of the smooth centered tests. -/
theorem eq_livePathLawFor (hd : 2 ≤ d) {L : Vec d → PathLaw d}
    (hL : IsViscousPathFamily hgamma j nu L) : L = livePathLawFor hd hgamma j nu := by
  obtain ⟨K, hK⟩ := hL.1
  have hm := strong_markov hK
  apply (((livePathLawFor_constructed hd hgamma).2 j).2 nu).2.2 L hm
  intro M a ha f Q
  let : NeZero d := ⟨by omega⟩
  have hr : 0 < (3 : ℝ) ^ M.val := by positivity
  let g := restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) ⟨⇑f, f.continuous⟩
  have he : extendCubeDatum (openCube 0 ((3 : ℝ) ^ M.val)) g = ⇑f := by
    classical
    funext x
    rw [extendCubeDatum_apply]
    split
    · rfl
    · rename_i hx
      exact (image_eq_zero_of_notMem_tsupport fun h => hx (f.tsupport_subset h)).symm
  let v := viscousCubeRep hgamma j nu hd 0 hr a ha.le _
    (measurable_extendCubeDatum _ _ g) (abs_extendCubeDatum_le_norm _ _ g)
  obtain ⟨hz, u, hu, hw⟩ := viscousCubeRep_spec hgamma j nu hd 0 hr a ha.le _
    (measurable_extendCubeDatum _ _ g) (abs_extendCubeDatum_le_norm _ _ g)
  rw [he] at hw
  refine ⟨v, ⟨v.continuous, hz, u, hu, hw⟩, ?_⟩
  intro x hx
  have h := viscousCubeRep_eq_competitor_occupation hd hL 0 hr a ha.le g hx
  apply h.trans
  unfold cubeOccupation
  rw [he]
  rfl

/-- The occupation tests determine the path family at every start. -/
theorem isViscousPathFamily_unique (hd : 2 ≤ d) {L L' : Vec d → PathLaw d}
    (hL : IsViscousPathFamily hgamma j nu L)
    (hL' : IsViscousPathFamily hgamma j nu L') : L = L' :=
  (eq_livePathLawFor hd hL).trans (eq_livePathLawFor hd hL').symm

end SpontaneousStochasticity.Viscous
