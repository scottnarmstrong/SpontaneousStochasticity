module

public import SpontaneousStochasticity.Deductions.Tightness.Combine
import SpontaneousStochasticity.Deductions.Tightness.GridDecay

/-! # Proposition 2.6 on the common exit grid -/

public section

namespace SpontaneousStochasticity.Deductions.Tightness

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Viscous
open Interfaces.Tight
open SpontaneousStochasticity.Classical (pathModulus)
open scoped ENNReal NNReal Topology

/-- For any prescribed modulus threshold and failure probability, one
sufficiently large level of the common grid supplies the small-viscosity bound. -/
theorem small_modulus_on_grid {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32)
    {c : ℝ} {k : ℕ → ℕ} (hc : 0 < c)
    (hk : ∀ N : ℕ, 1 ≤ N → Interfaces.Gridselect.isLimitGridGap d c N (k N))
    {j : OmegaReg d γ} (hj : gridBounds hd hg c k j) (neg : Bool) :
    SmallModulus (livePathLawFor hd hg (if neg then Gauge.negateOmegaReg j else j)) := by
  intro K hK T hT η hη ε hε
  have he := (grid_error_tendsto_zero hd hg hc hk T).eventually_lt_const hε
  have hdiam := (grid_diameter_tendsto_zero d).eventually_lt_const hη
  obtain ⟨N, hN, herror, hsize⟩ := ((hj neg).1 K hK T hT |>.and (he.and hdiam)).exists
  obtain ⟨b, hb, h⟩ := hN
  refine ⟨b, hb, (gridTime γ c N (k N)).toNNReal,
    Real.toNNReal_pos.mpr (mesh_pos γ hc N (k N)), fun ν hν x hx => ?_⟩
  apply le_trans _ (herror.le : _ ≤ ε)
  exact (measure_mono (fun w hw => hsize.trans hw)).trans (h ν hν x hx)

/-- Proposition 2.6. Tightness for both signs at each regular sample with
the common grid bounds of Lemma 7.13. -/
theorem gridTight (hv : viscousLawsStmt) : gridTightStmt := by
  intro d hd γ hg c k hc hk j hj neg
  exact tight_of_small_modulus hv hd hg _ (small_modulus_on_grid hd hg hc.1 hk hj neg)

end SpontaneousStochasticity.Deductions.Tightness
