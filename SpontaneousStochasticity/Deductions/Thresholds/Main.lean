module

public import SpontaneousStochasticity.Deductions.Thresholds.Limit

import all SpontaneousStochasticity.Deductions.InterfacesSteps

/-! # The common exit threshold from cube estimates to the inviscid limit -/

public section

namespace SpontaneousStochasticity.Deductions.Thresholds

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support Algsuperdiff.Section4.Support
open Homogenization MarkovProcess MeasureTheory Set PathResults Gauss Viscous
open scoped ENNReal NNReal

noncomputable section

/-- Propositions 3.10 and 7.10 and Lemmas 7.11, 9.3 and 9.4. One signed
depth controls the translated exits, diffusive test and centered lower limit. -/
theorem thresholds (hExit : cubeExitsStmt) (hGreen : greenCubeStmt)
    (hLive : viscousLawsStmt) (hScale : Interfaces.Tailroot.tailsIiStmt) : thresholdsStmt := by
  intro d hd cstar hc
  obtain ⟨g, p, c, C, A, H, hc', hC, hA, hH, h⟩ := common hExit hGreen hLive d hd cstar hc
  obtain ⟨g', hs⟩ := hScale d hd cstar hc
  let g₀ : Ioc (0 : ℝ) (1/32) :=
    ⟨min g.1 g'.1, lt_min g.2.1 g'.2.1, (min_le_left _ _).trans g.2.2⟩
  refine ⟨g₀, p, c, C, A, H, hc', hC, hA, hH, ?_⟩
  intro γ hγ P hP hg ℓ u₀ S
  obtain ⟨hx, hv, hdif⟩ := h γ ⟨hγ.1, hγ.2.trans (min_le_left _ _)⟩ P hP
  exact ⟨hx, hv, limit hv hLive (hs γ ⟨hγ.1, hγ.2.trans (min_le_right _ _)⟩ P hP), hdif⟩

end

end SpontaneousStochasticity.Deductions.Thresholds
