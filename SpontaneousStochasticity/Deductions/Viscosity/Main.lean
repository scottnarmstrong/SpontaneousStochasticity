module

public import SpontaneousStochasticity.Deductions.Viscosity.AllCubes
public import SpontaneousStochasticity.Deductions.Viscosity.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Construction of the viscous path laws by smooth approximation -/

public section

namespace SpontaneousStochasticity.Deductions.Viscosity

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set TopologicalSpace
open scoped Topology

/-- Proposition 7.8. Smooth approximations select a continuous family of
viscous laws with the all-cube occupation identity and centered uniqueness. -/
theorem construction (happrox : smoothApproximationStmt) (hdiff : smoothDiffusionsStmt)
    (hkilled : smoothKilledStmt) (hdata : smoothSelectionDataStmt)
    (hsel : PathResults.selectionStmt) (hm : occupationMartingaleStmt)
    (hu : stoppedUniquenessStmt) : constructionStmt := by
  intro d hd γ hg
  let : NeZero d := ⟨by omega⟩
  obtain ⟨H, hmeas, hH⟩ := happrox d hd γ hg
  have hD (ν : Ioi (0 : ℝ)) (n : ℕ) := hdiff d hd (OmegaReg d γ) (H n) (hmeas n) ν
  choose V hVm hV using hD
  have hVk (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (n : ℕ) :
      markovFamily (V ν n j) ∧ SmoothOccupations (H n j) ν (V ν n j) :=
    ⟨(hV ν n j).1, hkilled d hd (H n j) ν (V ν n j) (hV ν n j).1 (hV ν n j).2⟩
  have hS (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) :=
    select hd hdata hsel hm hu (fun n => H n j) (hH j) (fun _ => ν) tendsto_const_nhds
      (fun n => V ν n j) (hVk j ν)
  choose L hL using hS
  refine ⟨L, ?_, ?_⟩
  · intro ν
    let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
    let : BorelSpace (PathLaw d) := ⟨rfl⟩
    apply measurable_of_tendsto_metrizable (fun n => hVm ν n)
    apply tendsto_pi_nhds.mpr
    intro p
    exact (hL p.1 ν).2.1 (fun _ => p.2) p.2 tendsto_const_nhds
  · intro j
    refine ⟨joint_continuous hd hdata hsel hm hu (hH j) (hVk j) (hL j), fun ν => ?_⟩
    exact ⟨all_cubes hd (hL j ν), (hL j ν).1, (hL j ν).2.2.2⟩

end SpontaneousStochasticity.Deductions.Viscosity
