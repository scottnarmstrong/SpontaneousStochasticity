module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.Deductions.Interior.Representative
import SpontaneousStochasticity.Deductions.Interior.CubeStop
import SpontaneousStochasticity.Deductions.Interior.TimeLimit
import SpontaneousStochasticity.Deductions.Interior.InteriorStop

/-! # Smooth killed resolvents and discounted occupations -/

public section

namespace SpontaneousStochasticity.Deductions.Interior

open Filter Homogenization MarkovProcess MeasureTheory PathResults Resolvent Set UniformRates
open scoped ENNReal Topology

/-- Proposition 7.8, Step 1. The continuous Dirichlet resolvent for a
smooth stream equals the expected discounted occupation of the diffusion
up to its first exit from the cube, including at a boundary start. -/
theorem smoothKilled (dyn : dynkinStmt) (holder : cubeHolderStmt) : smoothKilledStmt := by
  intro d hd h ν L hL hX z r hr a ha f
  let Q := openCube z r
  have hQ := (killed_openCube_domain z r).isOpen
  obtain ⟨u, hu⟩ := exists_represents holder hd h ν ha.le z hr f
  have hQc := (killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
  have huc : HasCompactSupport u :=
    hQc.of_isClosed_subset isClosed_closure (closure_mono fun y hy =>
      by_contra fun hn => hy (hu.2.1 y hn))
  obtain ⟨A, hA⟩ := huc.exists_bound_of_continuous hu.1
  obtain ⟨B, hB⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  refine ⟨u, hu, fun x _ => ?_⟩
  by_cases hx : x ∈ Q
  · have he := payoff_tendsto_occupation hQ ha hu.1 f.continuous hu.2.1 hA hB (L x).toMeasure
    exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun t =>
      weak_stop_cube dyn hd hL hX z hr ha hu f.continuous f.hasCompactSupport ⟨x, hx⟩ t)) he
  · rw [hu.2.1 x hx]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [start_ae hL x] with w hw
    have hzero : ContinuousPath.exitTime (openCube z r) w = 0 := by
      apply le_zero_iff.mp
      simpa only [ENNReal.coe_zero] using
        ContinuousPath.exitTime_le_of_notMem Q w 0 (hw.symm ▸ hx)
    simp [Viscous.occupationIntegral, hzero]

end SpontaneousStochasticity.Deductions.Interior
