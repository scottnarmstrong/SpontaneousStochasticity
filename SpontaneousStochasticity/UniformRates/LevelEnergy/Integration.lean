module

public import Homogenization.Geometry.ConvexDomain
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Integration of the localized level inequality across the boundary -/

public section

namespace SpontaneousStochasticity.UniformRates.LevelEnergy

open MeasureTheory Homogenization Set

variable {d : ℕ} {I W Q E : Set (Vec d)} {A C D t : ℝ} {w g J : Vec d → ℝ}

/-- Integrate a pointwise inequality on the Dirichlet domain. The test
pairing has zero integral there and the energy vanishes off the domain.
The two errors are measured on the entire outer cube. -/
theorem integrate (hQ : MeasurableSet Q) (hW : IsOpenBoundedConvexDomain W)
    (hI : MeasurableSet I) (hE : MeasurableSet E)
    (hw : MemLp w 2 (volume.restrict W)) (hC : 0 ≤ C)
    (hg : ∀ y, 0 ≤ g y) (hz : ∀ y ∉ Q, g y = 0)
    (hJ : IntegrableOn J Q) (hzero : (∫ y in Q, J y) = 0)
    (h : ∀ᵐ y ∂volume.restrict Q,
      (I ∩ E).indicator g y ≤ 2 * J y + C *
        (D ^ 2 * W.indicator (fun x => (max (w x - t) 0) ^ 2) y +
          (W ∩ E).indicator (fun _ => A ^ 2) y)) :
    (∫ y in I ∩ E, g y) ≤ C * (D ^ 2 * (∫ y in W, (max (w y - t) 0) ^ 2) +
      A ^ 2 * (volume (W ∩ E)).toReal) := by
  classical
  let := hW.isFiniteMeasure_restrict_volume
  have hm := hW.isOpen.measurableSet
  have hWE := hm.inter hE
  let f (y : Vec d) := (max (w y - t) 0) ^ 2
  have hf : Integrable (W.indicator f) := (integrable_indicator_iff hm).2
    ((hw.sub (memLp_const t)).pos_part.integrable_sq)
  have ha : Integrable ((W ∩ E).indicator (fun _ => A ^ 2)) :=
    (integrable_indicator_iff hWE).2 (integrableOn_const
      (measure_ne_top_of_subset inter_subset_left hW.isBoundedDomain.volume_lt_top.ne))
  have hj := (integrable_indicator_iff hQ).2 hJ
  have hb := ((hf.const_mul (D ^ 2)).fun_add ha).const_mul C
  rw [← integral_indicator (hI.inter hE)]
  refine (integral_mono_of_nonneg ?_ ((hj.const_mul 2).fun_add hb) ?_).trans_eq ?_
  · filter_upwards with y
    simp only [Pi.zero_apply, indicator_apply]
    split
    · exact hg y
    · exact le_rfl
  · filter_upwards [(ae_restrict_iff' hQ).mp h] with y hy
    by_cases hq : y ∈ Q
    · simpa only [indicator_of_mem hq] using hy hq
    · simp only [indicator_of_notMem hq, mul_zero, zero_add]
      rw [indicator_apply (I ∩ E) g, hz y hq, ite_self]
      apply mul_nonneg hC
      apply add_nonneg
      · apply mul_nonneg (sq_nonneg _)
        rw [indicator_apply]
        split
        · exact sq_nonneg _
        · exact le_rfl
      · rw [indicator_apply]
        split
        · exact sq_nonneg _
        · exact le_rfl
  · rw [integral_add (hj.const_mul 2) hb, integral_const_mul, integral_indicator hQ, hzero,
      mul_zero, zero_add, integral_const_mul, integral_add (hf.const_mul _) ha,
      integral_const_mul, integral_indicator hm, integral_indicator_const _ hWE,
      smul_eq_mul, mul_comm (volume.real (W ∩ E))]
    rfl

end SpontaneousStochasticity.UniformRates.LevelEnergy
