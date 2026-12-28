module

public import Homogenization.Ambient.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! # The oriented Brownian-sheet kernel and its Lebesgue (L^2) realization -/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization MeasureTheory Set Filter
open scoped InnerProductSpace

/-- The oriented half-open interval indicator between zero and `t`. -/
@[expose] noncomputable def sheetIntervalKernel (t s : ℝ) : ℝ :=
  (if 0 ≤ s ∧ s < t then 1 else 0) - (if t ≤ s ∧ s < 0 then 1 else 0)

/-- The signed indicator of the half-open box from zero to `w`. -/
@[expose] noncomputable def sheetKernel {d : ℕ} (w u : Vec d) : ℝ :=
  ∏ i, sheetIntervalKernel (w i) (u i)

theorem measurable_sheetIntervalKernel : Measurable ↿sheetIntervalKernel := by
  classical
  unfold sheetIntervalKernel
  exact (measurable_const.ite
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)) measurable_const).sub
    (measurable_const.ite
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)) measurable_const)

theorem measurable_sheetKernel {d : ℕ} :
    Measurable ↿(sheetKernel (d := d)) := by
  change Measurable (fun p : Vec d × Vec d => ∏ i, sheetIntervalKernel (p.1 i) (p.2 i))
  apply Finset.measurable_prod
  intro i _
  have hm : Measurable (fun p : Vec d × Vec d => (p.1 i, p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact measurable_sheetIntervalKernel.comp hm

private theorem sheetIntervalKernel_sq (t s : ℝ) :
    sheetIntervalKernel t s ^ 2 = (Ico (min 0 t) (max 0 t)).indicator 1 s := by
  by_cases ht : 0 ≤ t
  · have hn : ¬ (t ≤ s ∧ s < 0) := fun h => (ht.trans h.1).not_gt h.2
    rw [min_eq_left ht, max_eq_right ht]
    by_cases h : s ∈ Ico 0 t
    · simp [sheetIntervalKernel, h, hn, mem_Ico.mp h]
    · rw [sheetIntervalKernel, ite_eq_right (show ¬ (0 ≤ s ∧ s < t) from h), ite_eq_right hn,
        indicator_of_notMem h]
      norm_num
  · have ht' := (lt_of_not_ge ht).le
    have hn : ¬ (0 ≤ s ∧ s < t) := fun h => (h.1.trans_lt h.2).not_ge ht'
    rw [min_eq_right ht', max_eq_left ht']
    by_cases h : s ∈ Ico t 0
    · simp [sheetIntervalKernel, h, hn, mem_Ico.mp h]
    · rw [sheetIntervalKernel, ite_eq_right hn, ite_eq_right (show ¬ (t ≤ s ∧ s < 0) from h),
        indicator_of_notMem h]
      norm_num

private theorem abs_sheetIntervalKernel_le_one (t s : ℝ) :
    |sheetIntervalKernel t s| ≤ 1 := by
  unfold sheetIntervalKernel
  split_ifs <;> norm_num

theorem abs_sheetKernel_le_one {d : ℕ} (w u : Vec d) : |sheetKernel w u| ≤ 1 := by
  unfold sheetKernel
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_sheetIntervalKernel_le_one _ _)

theorem sheetKernel_eq_zero_of_abs_lt {d : ℕ} {w u : Vec d} (i : Fin d)
    (h : |w i| < |u i|) : sheetKernel w u = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  unfold sheetIntervalKernel
  have hp : ¬ (0 ≤ u i ∧ u i < w i) := by
    intro hi
    rw [abs_of_nonneg hi.1] at h
    exact (h.trans hi.2).not_ge (le_abs_self _)
  have hn : ¬ (w i ≤ u i ∧ u i < 0) := by
    intro hi
    rw [abs_of_neg hi.2] at h
    exact h.not_ge ((neg_le_neg hi.1).trans (neg_le_abs _))
  simp [hp, hn]

private theorem integrable_sq_sheetIntervalKernel (t : ℝ) :
    Integrable (fun s => sheetIntervalKernel t s ^ 2) volume := by
  simp_rw [sheetIntervalKernel_sq]
  exact (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))

private theorem integral_sq_sheetIntervalKernel (t : ℝ) :
    ∫ s, sheetIntervalKernel t s ^ 2 = |t| := by
  simp_rw [sheetIntervalKernel_sq]
  rw [integral_indicator_one measurableSet_Ico, Measure.real, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max (a := 0) (b := t)))]
  rcases le_total 0 t with ht | ht
  · simp [min_eq_left ht, max_eq_right ht, abs_of_nonneg ht]
  · simp [min_eq_right ht, max_eq_left ht, abs_of_nonpos ht]

/-- Every oriented box indicator is square integrable. -/
theorem memLp_sheetKernel {d : ℕ} (w : Vec d) : MemLp (sheetKernel w) 2 volume := by
  have hm : Measurable (sheetKernel w) :=
    measurable_sheetKernel.comp (measurable_const.prodMk measurable_id)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  simp_rw [sheetKernel, ← Finset.prod_pow]
  exact Integrable.fintype_prod (fun i => integrable_sq_sheetIntervalKernel (w i))

/-- The oriented kernel regarded as a vector in Lebesgue `L²`. -/
@[expose] noncomputable def sheetKernelLp {d : ℕ} (w : Vec d) :
    Lp ℝ 2 (volume : Measure (Vec d)) :=
  (memLp_sheetKernel w).toLp (sheetKernel w)

theorem sheetKernelLp_coeFn {d : ℕ} (w : Vec d) : sheetKernelLp w =ᵐ[volume] sheetKernel w :=
  (memLp_sheetKernel w).coeFn_toLp

/-- The square norm equals the volume of the box between zero and `w`. -/
theorem norm_sq_sheetKernel {d : ℕ} (w : Vec d) :
    ‖sheetKernelLp w‖ ^ 2 = ∏ i, |w i| := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  calc
    _ = ∫ u, sheetKernel w u ^ 2 := by
      apply integral_congr_ae
      filter_upwards [sheetKernelLp_coeFn w] with u hu
      simp [hu, pow_two]
    _ = _ := by
      simp_rw [sheetKernel, ← Finset.prod_pow]
      exact (integral_fintype_prod_volume_eq_prod (fun i s => sheetIntervalKernel (w i) s ^ 2)).trans
        (Finset.prod_congr rfl fun i _ => integral_sq_sheetIntervalKernel (w i))

/-- Pairing the oriented box with a fixed test vector is measurable in the box endpoint. -/
theorem measurable_inner_sheetKernelLp {d : ℕ} (f : Lp ℝ 2 (volume : Measure (Vec d))) :
    Measurable (fun w : Vec d => ⟪sheetKernelLp w, f⟫_ℝ) := by
  have he (w : Vec d) : ⟪sheetKernelLp w, f⟫_ℝ = ∫ u, sheetKernel w u * f u := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [sheetKernelLp_coeFn w] with u hu
    simp [hu, mul_comm]
  simp_rw [he]
  exact (measurable_sheetKernel.mul ((Lp.stronglyMeasurable f).measurable.comp
    measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

end SpontaneousStochasticity.Gaussian
