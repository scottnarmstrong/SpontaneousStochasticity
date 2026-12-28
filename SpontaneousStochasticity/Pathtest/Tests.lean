module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MarkovProcess.Lifetime.ExitTime
import MarkovProcess.Path.ExitTime
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! # Discounted finite-dimensional tests on continuous paths -/

public section

namespace SpontaneousStochasticity.Pathtest

open Homogenization MarkovProcess MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

variable {d k : ℕ}

/-- Observation time for the coordinate indexed by `i`, after gaps through index `i`. -/
@[expose] noncomputable def pathTestTime (s : Fin k → ℝ) (i : Fin k) : ℝ≥0 :=
  Real.toNNReal (∑ j ∈ Finset.univ.filter (· ≤ i), s j)

/-- The exponential weight of the time gaps. -/
@[expose] noncomputable def pathTestWeight (lam s : Fin k → ℝ) : ℝ :=
  Real.exp (-∑ i, lam i * s i)

/-- The product of observations on the whole state space. -/
@[expose] noncomputable def pathTestProduct (f : Fin k → Vec d →ᵇ ℝ)
    (w : ContinuousPath (Vec d)) (s : Fin k → ℝ) : ℝ :=
  ∏ i, f i (ContinuousPath.coordinateProcess (pathTestTime s i) w)

/-- The whole-space test, integrated over nonnegative gaps. -/
@[expose] noncomputable def pathTest (lam : Fin k → ℝ) (f : Fin k → Vec d →ᵇ ℝ)
    (w : ContinuousPath (Vec d)) : ℝ :=
  ∫ s in Ici 0, pathTestWeight lam s * pathTestProduct f w s

/-- The killed test with strict survival at the final observation time.
Data on the open set are evaluated via their zero extensions. -/
@[expose] noncomputable def killedPathTest (U : Set (Vec d)) (lam : Fin k → ℝ)
    (f : Fin k → U →ᵇ ℝ) (w : ContinuousPath (Vec d)) : ℝ := by
  classical
  exact ∫ s in Ici 0,
    if ENNReal.ofReal (∑ i, s i) < ContinuousPath.exitTime U w then
      pathTestWeight lam s * ∏ i,
        let x := ContinuousPath.coordinateProcess (pathTestTime s i) w
        if hx : x ∈ U then f i ⟨x, hx⟩ else 0
    else 0

private theorem pathTestTime_le_total (s : Fin k → ℝ) (hs : s ∈ Ici 0) (i : Fin k) :
    (pathTestTime s i : ℝ≥0∞) ≤ ENNReal.ofReal (∑ j, s j) := by
  change ENNReal.ofReal (∑ j ∈ Finset.univ.filter (· ≤ i), s j) ≤ _
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun j _ _ ↦ hs j)

/-- On strict survival every subtype evaluation is defined, including at zero gaps. -/
theorem pathTest_observation_mem {U : Set (Vec d)} (w : ContinuousPath (Vec d))
    (s : Fin k → ℝ) (hs : s ∈ Ici 0)
    (h : ENNReal.ofReal (∑ i, s i) < ContinuousPath.exitTime U w) (i : Fin k) :
    ContinuousPath.coordinateProcess (pathTestTime s i) w ∈ U :=
  ContinuousPath.mem_of_lt_exitTime U w _ ((pathTestTime_le_total s hs i).trans_lt h)

private theorem measurable_pathTestExit {U : Set (Vec d)} (hU : IsOpen U) :
    Measurable (ContinuousPath.exitTime U) := by
  apply measurable_of_Iic
  intro t
  by_cases ht : t = ⊤
  · simp [ht]
  · rw [← ENNReal.coe_toNNReal ht]
    exact ContinuousPath.canonicalFiltration.le _ _ <|
      ContinuousPath.isStoppingTime_exitTime U hU t.toNNReal

private theorem continuous_pathTestCoordinate (i : Fin k) :
    Continuous (fun p : ContinuousPath (Vec d) × (Fin k → ℝ) ↦
      ContinuousPath.coordinateProcess (pathTestTime p.2 i) p.1) := by
  change Continuous (fun p : ContinuousPath (Vec d) × (Fin k → ℝ) ↦ p.1 (pathTestTime p.2 i))
  refine continuous_fst.eval ?_
  unfold pathTestTime
  fun_prop

theorem continuous_pathTestProduct (f : Fin k → Vec d →ᵇ ℝ) :
    Continuous (fun p : ContinuousPath (Vec d) × (Fin k → ℝ) ↦ pathTestProduct f p.1 p.2) :=
  continuous_finsetProd _ fun i _ ↦ (f i).continuous.comp (continuous_pathTestCoordinate i)

theorem continuous_pathTestWeight (lam : Fin k → ℝ) : Continuous (pathTestWeight lam) := by
  unfold pathTestWeight
  fun_prop

/-- Borel measurability of the killed path test for an arbitrary open set. -/
theorem measurable_killedPathTest {U : Set (Vec d)} (hU : IsOpen U)
    (lam : Fin k → ℝ) (f : Fin k → U →ᵇ ℝ) : Measurable (killedPathTest U lam f) := by
  classical
  let eval (i : Fin k) (p : ContinuousPath (Vec d) × (Fin k → ℝ)) :=
    ContinuousPath.coordinateProcess (pathTestTime p.2 i) p.1
  have heval (i : Fin k) : Measurable (eval i) := (continuous_pathTestCoordinate i).measurable
  have hdata (i : Fin k) :
      Measurable (fun p ↦ if hx : eval i p ∈ U then f i ⟨eval i p, hx⟩ else 0) := by
    refine Measurable.dite (s := eval i ⁻¹' U)
      (f := fun p ↦ f i ⟨eval i p, p.property⟩) (g := fun _ ↦ 0)
      ?_ measurable_const ((heval i) hU.measurableSet)
    exact (f i).continuous.measurable.comp ((heval i).comp measurable_subtype_coe).subtype_mk
  have htotal : Continuous (fun s : Fin k → ℝ ↦ ∑ i, s i) := by fun_prop
  have hsurvival : MeasurableSet
      {p : ContinuousPath (Vec d) × (Fin k → ℝ) |
        ENNReal.ofReal (∑ i, p.2 i) < ContinuousPath.exitTime U p.1} :=
    measurableSet_lt ((ENNReal.measurable_ofReal.comp htotal.measurable).comp measurable_snd)
      ((measurable_pathTestExit hU).comp measurable_fst)
  have hm : Measurable (fun p : ContinuousPath (Vec d) × (Fin k → ℝ) ↦
      if p ∈ {p | ENNReal.ofReal (∑ i, p.2 i) < ContinuousPath.exitTime U p.1}
      then pathTestWeight lam p.2 * ∏ i, (if hx : eval i p ∈ U then f i ⟨eval i p, hx⟩ else 0)
      else 0) :=
    Measurable.ite hsurvival
    (((continuous_pathTestWeight lam).measurable.comp measurable_snd).mul
      (Finset.measurable_fun_prod _ fun i _ ↦ hdata i)) measurable_const
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ici 0))).measurable

private theorem pathTest_orthant_measure :
    (volume : Measure (Fin k → ℝ)).restrict (Ici 0) =
      Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Ici 0)) := by
  rw [show (Ici 0 : Set (Fin k → ℝ)) = univ.pi (fun _ ↦ Ici 0) by
    ext s; simp only [mem_Ici, Pi.le_def, mem_univ_pi, Pi.zero_apply], volume_pi, Measure.restrict_pi_pi]

theorem integrableOn_pathTestWeight (lam : Fin k → ℝ) (hlam : ∀ i, 0 < lam i) :
    IntegrableOn (pathTestWeight lam) (Ici 0) := by
  rw [IntegrableOn, pathTest_orthant_measure]
  have hw : pathTestWeight lam = fun s ↦ ∏ i, Real.exp (-lam i * s i) := by
    funext s
    simp only [pathTestWeight, neg_mul, ← Real.exp_sum, Finset.sum_neg_distrib]
  rw [hw]
  exact Integrable.fintype_prod fun i ↦
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos (hlam i)) 0)

theorem integral_pathTestWeight (lam : Fin k → ℝ) (hlam : ∀ i, 0 < lam i) :
    ∫ s in Ici 0, pathTestWeight lam s = ∏ i, (lam i)⁻¹ := by
  simp_rw [pathTest_orthant_measure, pathTestWeight, ← Finset.sum_neg_distrib,
    Real.exp_sum, ← neg_mul]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) ↦ Real.exp (-lam i * x))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_neg_of_pos (hlam i))]
  simp [one_div]

theorem norm_pathTestProduct_le (f : Fin k → Vec d →ᵇ ℝ)
    (w : ContinuousPath (Vec d)) (s : Fin k → ℝ) :
    ‖pathTestProduct f w s‖ ≤ ∏ i, ‖f i‖ := by
  rw [pathTestProduct, Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
    rw [← Real.norm_eq_abs]
    exact (f i).norm_coe_le_norm _

private theorem norm_pathTestIntegrand_le (lam : Fin k → ℝ) (f : Fin k → Vec d →ᵇ ℝ)
    (w : ContinuousPath (Vec d)) (s : Fin k → ℝ) :
    ‖pathTestWeight lam s * pathTestProduct f w s‖ ≤
      pathTestWeight lam s * ∏ i, ‖f i‖ := by
  rw [norm_mul, Real.norm_eq_abs (pathTestWeight lam s),
    abs_of_nonneg (show 0 ≤ pathTestWeight lam s from (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (norm_pathTestProduct_le f w s) (Real.exp_pos _).le

theorem continuous_pathTest (lam : Fin k → ℝ) (hlam : ∀ i, 0 < lam i)
    (f : Fin k → Vec d →ᵇ ℝ) : Continuous (pathTest lam f) := by
  apply continuous_of_dominated (bound := fun s ↦ pathTestWeight lam s * ∏ i, ‖f i‖)
  · intro w
    exact ((continuous_pathTestWeight lam).mul
      ((continuous_pathTestProduct f).comp (continuous_const.prodMk continuous_id))
      ).aestronglyMeasurable
  · exact fun w ↦ Filter.Eventually.of_forall (norm_pathTestIntegrand_le lam f w)
  · exact (integrableOn_pathTestWeight lam hlam).mul_const _
  · exact Filter.Eventually.of_forall fun s ↦ continuous_const.mul
      ((continuous_pathTestProduct f).comp (continuous_id.prodMk continuous_const))

theorem norm_pathTest_le (lam : Fin k → ℝ) (hlam : ∀ i, 0 < lam i)
    (f : Fin k → Vec d →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
    ‖pathTest lam f w‖ ≤ ∏ i, ‖f i‖ / lam i := by
  unfold pathTest
  calc
    _ ≤ ∫ s in Ici 0, pathTestWeight lam s * ∏ i, ‖f i‖ :=
      norm_integral_le_of_norm_le ((integrableOn_pathTestWeight lam hlam).mul_const _)
        (Filter.Eventually.of_forall (norm_pathTestIntegrand_le lam f w))
    _ = _ := by
      rw [integral_mul_const, integral_pathTestWeight lam hlam, Finset.prod_div_distrib,
        div_eq_mul_inv, Finset.prod_inv_distrib, mul_comm]

end SpontaneousStochasticity.Pathtest
