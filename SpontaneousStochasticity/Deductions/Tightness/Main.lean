module

public import SpontaneousStochasticity.Deductions.Tightness.Grid
public import SpontaneousStochasticity.Deductions.Tightness.Omega

/-! # Tightness of the viscous path laws from compact starting sets -/

public section

namespace SpontaneousStochasticity.Deductions.Tightness

open Filter MeasureTheory PathResults Set
open Interfaces.Tight

/-- Proposition 2.6. For sufficiently small scaling exponent, compact-start
tightness holds for both signs on one full event of regular samples. -/
theorem tightnessIi (hv : viscousLawsStmt) (he : exitGridStmt) : tightnessIiStmt := by
  refine ⟨tightnessOnOmegaTight hv, ?_⟩
  intro d hd cstar hcstar
  obtain ⟨g, hg⟩ := he d hd cstar hcstar
  refine ⟨⟨g.1, g.2⟩, fun γ hγ P hP => ?_⟩
  obtain ⟨c, k, hc, hk, hgrid⟩ := hg γ hγ
  obtain ⟨B, A, hB, hA, hm, hfull, hb⟩ := hgrid P hP
  filter_upwards [(mem_ae_iff_prob_eq_one hm).mpr hfull] with j hj
  have hreg : j ∈ OmegaReg d γ := hB.2.2.1 hj.1
  exact ⟨hreg, fun neg => gridTight hv d hd γ ⟨hγ.1, hγ.2.trans g.2.2⟩
    c k hc hk ⟨j, hreg⟩ (hb ⟨j, hreg⟩ hj) neg⟩

end SpontaneousStochasticity.Deductions.Tightness
