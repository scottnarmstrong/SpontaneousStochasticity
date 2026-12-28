module

public import SpontaneousStochasticity.Killedlimit.GoodSides
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Killedlimit.Split
import SpontaneousStochasticity.Classical.CubeGeometry
import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Boundary restart for discounted viscous occupation -/

public section

namespace SpontaneousStochasticity.Killedlimit

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set Viscous
open scoped BoundedContinuousFunction ENNReal NNReal

noncomputable section

variable {d : ℕ}

private theorem norm_integral_probability_le {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] {g : A → ℝ} {C : ℝ}
    (hC : ∀ᵐ w ∂μ, ‖g w‖ ≤ C) : ‖∫ w, g w ∂μ‖ ≤ C := by
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const hC

private theorem restart_weighted {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    (x : Vec d) {U : Set (Vec d)} (hU : IsOpen U)
    (hfin : ∀ᵐ w ∂(L x).toMeasure, ContinuousPath.exitTime U w < ⊤)
    {G : ContinuousPath (Vec d) → ℝ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ w, ‖G w‖ ≤ C) {lam : ℝ} (hlam : 0 ≤ lam) :
    let τ (w : ContinuousPath (Vec d)) := (ContinuousPath.exitTime U w).toNNReal
    (∫ w, Real.exp (-lam * (τ w : ℝ)) * G (ContinuousPath.shift (τ w) w) ∂(L x).toMeasure) =
      ∫ w, Real.exp (-lam * (τ w : ℝ)) * (∫ v, G v ∂(L (w (τ w))).toMeasure) ∂(L x).toMeasure := by
  let τ := ContinuousPath.exitTime U
  let hτ := ContinuousPath.isStoppingTime_exitTime U hU
  let S := {w | τ w < ⊤}
  let σ (w : ContinuousPath (Vec d)) := ContinuousPath.shift ((τ w).untopD 0) w
  let W (w : ContinuousPath (Vec d)) := Real.exp (-lam * (τ w).toReal)
  let Y (w : ContinuousPath (Vec d)) := w ((τ w).untopD 0)
  let μ := (L x).toMeasure
  have hσ : Measurable σ := ContinuousPath.measurable_shift_untopD_stoppingTime τ hτ
  have hY : Measurable[hτ.measurableSpace] Y :=
    ContinuousPath.measurable_eval_untopD_stoppingTime_stopped τ hτ
  have hS : MeasurableSet[hτ.measurableSpace] S := StoppingTime.measurableSet_stoppingTime_lt_top hτ
  have hW : Measurable[hτ.measurableSpace] W :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (ENNReal.measurable_toReal.comp hτ.measurable))
  have hW₁ (w) : ‖W w‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) ENNReal.toReal_nonneg
  let kernel : Kernel (Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun y => (L y).toMeasure, measurable_subtype_coe.comp hM.1⟩
  let : IsMarkovKernel kernel := ⟨fun y => (L y).property⟩
  let κ := Kernel.comap kernel Y (hY.mono hτ.measurableSpace_le le_rfl)
  let g (w) := G (σ w)
  let k (w) := ∫ v, G v ∂κ w
  have hg : Measurable g := hG.comp hσ
  have hk : StronglyMeasurable[hτ.measurableSpace] k := by
    exact (hG.stronglyMeasurable.integral_kernel (κ := kernel)).comp_measurable hY
  have hcond := StoppingTime.condExp_indicator_ae_eq_integral_kernel_of_restrict_map μ κ σ hσ
    hτ.measurableSpace_le S hS (fun A hA => by
      rw [Measure.comp_eq_comp_const_apply, Kernel.comp_apply, Kernel.const_apply]
      exact hM.2.2.2.2 x τ hτ A hA) G hG.stronglyMeasurable hk C hC
  have hgS : S.indicator g =ᵐ[μ] g :=
    hfin.mono fun w hw => indicator_of_mem (show w ∈ S from hw) _
  have hkS : S.indicator k =ᵐ[μ] k :=
    hfin.mono fun w hw => indicator_of_mem (show w ∈ S from hw) _
  have hcond' : μ[g | hτ.measurableSpace] =ᵐ[μ] k :=
    (condExp_congr_ae hgS.symm).trans (hcond.trans hkS)
  have hgI : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun w => hC (σ w))
  have hWgI : Integrable (W * g) μ := hgI.bdd_mul
    (hW.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable (Eventually.of_forall hW₁)
  change (∫ w, (W * g) w ∂μ) = ∫ w, (W * k) w ∂μ
  rw [← integral_condExp hτ.measurableSpace_le (f := W * g) (μ := μ)]
  apply integral_congr_ae
  exact (condExp_mul_of_stronglyMeasurable_left hW.stronglyMeasurable hWgI hgI).trans
    (hcond'.mono fun w hw => congrArg (W w * ·) hw)

private theorem inner_closure_subset {z : Vec d} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    closure (openCube z r) ⊆ openCube z R := by
  rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall z hr,
    SpontaneousStochasticity.Classical.openCube_eq_supBall z (hr.trans hrR)]
  exact Metric.closedBall_subset_ball (by linarith only [hrR])

/-- The viscous boundary restart identity at an inner cube, together with the bound by
any uniform bound of the outer killed resolvent on the inner boundary. -/
theorem killedlimit_boundary_error {gamma : ℝ}
    {hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32} {j : OmegaReg d gamma}
    {nu : {v : ℝ // 0 < v}} {L : Vec d → PathLaw d} (hL : IsViscousPathFamily hg j nu L)
    (z : Vec d) {r R : ℝ} (hr : 0 < r) (hrR : r < R) {x : Vec d} (hx : x ∈ openCube z r)
    {lam : ℝ} (hlam : 0 < lam) (F : Vec d →ᵇ ℝ) :
    let U := openCube z r
    let Q := openCube z R
    let τ (w : ContinuousPath (Vec d)) := (ContinuousPath.exitTime U w).toNNReal
    let V (y : Vec d) := ∫ w, occupationIntegral Q lam F w ∂(L y).toMeasure
    let μ := (L x).toMeasure
    (∀ᵐ w ∂μ, ContinuousPath.exitTime U w < ⊤ ∧ w (τ w) ∈ frontier U) ∧
    (V x - (∫ w, occupationIntegral U lam F w ∂μ) =
      ∫ w, Real.exp (-lam * (τ w : ℝ)) * V (w (τ w)) ∂μ) ∧
    ∀ C : ℝ, (∀ y ∈ frontier U, ‖V y‖ ≤ C) →
      ‖V x - (∫ w, occupationIntegral U lam F w ∂μ)‖ ≤ C := by
  intro U Q τ V μ
  have hU : IsOpen U := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hQ : IsOpen Q := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hsub : closure U ⊆ Q := inner_closure_subset hr hrR
  have hxQ : x ∈ Q := hsub (subset_closure hx)
  obtain ⟨K, hM⟩ := hL.1
  have h0 : ∀ᵐ w ∂μ, w 0 = x :=
    (mem_ae_iff_prob_eq_one ((continuous_eval_const 0).measurable
      (measurableSet_singleton x))).mpr (hM.2.2.1 x)
  have hu : ∀ᵐ w ∂μ, ContinuousPath.exitTime U w < ⊤ :=
    ae_lt_top' (ContinuousPath.measurable_exitTime U hU).aemeasurable ((hL.2 z r hr).1 x hx).ne
  have hq : ∀ᵐ w ∂μ, ContinuousPath.exitTime Q w < ⊤ :=
    ae_lt_top' (ContinuousPath.measurable_exitTime Q hQ).aemeasurable
      ((hL.2 z R (hr.trans hrR)).1 x hxQ).ne
  have hbd : ∀ᵐ w ∂μ, ContinuousPath.exitTime U w < ⊤ ∧ w (τ w) ∈ frontier U := by
    filter_upwards [h0, hu] with w hw hf
    exact ⟨hf, ContinuousPath.coordinate_exitTime_mem_frontier U hU w (hw.symm ▸ hx) hf.ne⟩
  have hsplit : ∀ᵐ w ∂μ, occupationIntegral Q lam F w =
      occupationIntegral U lam F w +
        Real.exp (-lam * (τ w : ℝ)) * occupationIntegral Q lam F (ContinuousPath.shift (τ w) w) := by
    filter_upwards [h0, hbd, hq] with w hstart hw hq
    have hle : ContinuousPath.exitTime U w ≤ ContinuousPath.exitTime Q w :=
      Exitcont.monotone_cube_exitTime z w hrR.le
    have hlt : ContinuousPath.exitTime U w < ContinuousPath.exitTime Q w := by
      refine lt_of_le_of_ne hle fun heq => ?_
      have hfront := ContinuousPath.coordinate_exitTime_mem_frontier Q hQ w
        (hstart.symm ▸ hxQ) hq.ne
      rw [← heq] at hfront
      rw [frontier, hQ.interior_eq] at hfront
      exact hfront.2 (hsub (frontier_subset_closure hw.2))
    exact killedlimit_occupation_split F.toContinuousMap w hq.ne hlt
  have hFU := killedlimit_measurable_occupation U hU lam F
  have hFQ := killedlimit_measurable_occupation Q hQ lam F
  have hIU : Integrable (occupationIntegral U lam F) μ := Integrable.of_bound
    hFU.aestronglyMeasurable _ (Eventually.of_forall (killedlimit_norm_occupation_le U hlam F))
  have hτ := ContinuousPath.isStoppingTime_exitTime U hU
  have hshift := ContinuousPath.measurable_shift_untopD_stoppingTime (ContinuousPath.exitTime U) hτ
  have hIshift : Integrable (fun w => occupationIntegral Q lam F (ContinuousPath.shift (τ w) w)) μ :=
    Integrable.of_bound (hFQ.comp hshift).aestronglyMeasurable _
      (Eventually.of_forall fun w => killedlimit_norm_occupation_le Q hlam F _)
  have hweight : Measurable (fun w => Real.exp (-lam * (τ w : ℝ))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (ENNReal.measurable_toReal.comp (ContinuousPath.measurable_exitTime U hU)))
  have hweight₁ (w) : ‖Real.exp (-lam * (τ w : ℝ))‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) (τ w).coe_nonneg
  have hI : Integrable (fun w => Real.exp (-lam * (τ w : ℝ)) *
      occupationIntegral Q lam F (ContinuousPath.shift (τ w) w)) μ :=
    hIshift.bdd_mul hweight.aestronglyMeasurable (Eventually.of_forall hweight₁)
  have heq : V x - (∫ w, occupationIntegral U lam F w ∂μ) =
      ∫ w, Real.exp (-lam * (τ w : ℝ)) * V (w (τ w)) ∂μ := by
    calc
      _ = ∫ w, Real.exp (-lam * (τ w : ℝ)) *
          occupationIntegral Q lam F (ContinuousPath.shift (τ w) w) ∂μ := by
        change (∫ w, occupationIntegral Q lam F w ∂μ) - _ = _
        rw [integral_congr_ae hsplit, integral_add hIU hI, add_sub_cancel_left]
      _ = _ := restart_weighted hM x hU hu hFQ (killedlimit_norm_occupation_le Q hlam F) hlam.le
  refine ⟨hbd, heq, fun C hC => ?_⟩
  rw [heq]
  apply norm_integral_probability_le
  filter_upwards [hbd] with w hw
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hweight₁ w)).trans (hC _ hw.2)

end

end SpontaneousStochasticity.Killedlimit
