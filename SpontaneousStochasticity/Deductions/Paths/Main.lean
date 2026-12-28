module

public import SpontaneousStochasticity.Deductions.InterfacesRemarks
import SpontaneousStochasticity.PathModulus.HolderFromLog
import SpontaneousStochasticity.PathModulus.QuadraticVariation

/-! # Sample paths of the selected laws after Theorem 1.1 -/

public section

namespace SpontaneousStochasticity.Deductions.Paths

open Filter Homogenization Homogenization.Book.Ch02 MarkovProcess MeasureTheory Set Viscous
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Tight PathResults PathModulus
open scoped NNReal

/-- After Theorem 1.1, the logarithmic modulus of Proposition 2.9(iii) gives
local Hölder continuity and vanishing quadratic variation on one full path event. -/
theorem paths
    (logarithmic_of_grid : ∀ {d : ℕ} (hd : 2 ≤ d) {γ c : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (_hc : 0 < c) (_hc₁ : c ≤ 1),
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ → ℕ),
      (∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N)) →
      ∀ (j : OmegaReg d γ), gridBounds hd hg c k j →
      ∀ (neg : Bool) (L : Family d),
        isSelectedPathLaw hd hg (if neg then Gauge.negateOmegaReg j else j) L →
      ∀ (T : ℝ≥0) (x : Vec d), ∀ᵐ w ∂(L x).toMeasure,
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
          ∀ s t : ℝ≥0, s < t → t ≤ T → (t : ℝ) - (s : ℝ) ≤ δ →
            vecNorm (w t - w s) ≤
              C * δ ^ (1 / (2 - γ)) * (Real.log (2 / δ)) ^ ((1 - γ) / (2 - γ))) :
    pathsStmt := by
  intro d hd γ hg c k hc hk j hj L hL x
  obtain ⟨C, hC, hlog⟩ := logarithmic_of_grid hd hg hc.1 hc.2
  have hNat (N : ℕ) := hlog k hk j hj false L hL (N : ℝ≥0) x
  filter_upwards [eventually_countable_forall.mpr hNat] with w hw
  intro T
  obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
  have hTN : T ≤ (N : ℝ≥0) := by exact_mod_cast hN
  obtain ⟨δ₀, hδ₀, hmod⟩ := hw N
  have holder : ∀ α ∈ Ioo (0 : ℝ) (1 / (2 - γ)), ∃ H ≥ (0 : ℝ),
      ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
        vecNorm (w t - w s) ≤ H * ((t : ℝ) - (s : ℝ)) ^ α := by
    intro α hα
    obtain ⟨H, hH, hbound⟩ :=
      pathModulus_holder_of_logarithmic w _ hC.le hα.1 hα.2 hδ₀ hmod
    exact ⟨H, hH, fun s t hst ht => hbound s t hst (ht.trans hTN)⟩
  refine ⟨holder, ?_⟩
  have hpos : 0 < 2 - γ := by linarith only [hg.2]
  obtain ⟨α, hα, hsub⟩ := exists_between (one_div_lt_one_div_of_lt hpos (sub_lt_self 2 hg.1))
  obtain ⟨H, hH, hbound⟩ := holder α ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hα, hsub⟩
  exact pathModulus_tendsto_sqIncrements_of_holder w hα hH T hbound

end SpontaneousStochasticity.Deductions.Paths
