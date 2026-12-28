module

public import SpontaneousStochasticity.Sharp.Green.Operator
import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary
import MarkovProcess.Killed.Kernel
import SpontaneousStochasticity.Invariance.KilledPairing

/-! Stopping occupation at a deterministic time and integrating the survival event. -/

open Homogenization MeasureTheory MarkovProcess Set DivergenceFormProcess.StoppedDirichlet
open scoped BoundedContinuousFunction ENNReal NNReal

namespace SpontaneousStochasticity.Sharp.Green
open Viscous Invariance
public section

variable {d : ℕ} {Q : Set (Vec d)} {L : Vec d → PathLaw d}
  {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)}
  {z x : Vec d} {l : ℝ}

theorem start (hL : IsViscousPathFamily hg j ν L) (x : Vec d) :
    ∀ᵐ w : ContinuousPath (Vec d) ∂(L x).toMeasure, w 0 = x := by
  obtain ⟨K,hK⟩ := hL.1
  exact (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
    (ContinuousPath.continuous_eval (alpha := Vec d) 0).measurable measurable_const)).2
    (hK.2.2.1 x)

theorem killed_congr {f g : Vec d → ℝ} (he : EqOn f g Q) (hQ : IsOpen Q)
    (t : ℝ) (x : Vec d) : killed Q L t f x = killed Q L t g x := by
  apply setIntegral_congr_fun (ContinuousPath.measurableSet_lt_exitTime Q hQ t.toNNReal)
  intro w hw
  exact he (ContinuousPath.mem_of_lt_exitTime Q w _ hw)

theorem killed_zero (hL : IsViscousPathFamily hg j ν L) (hQ : IsOpen Q)
    (hx : x ∈ Q) (f : Vec d → ℝ) : killed Q L 0 f x = f x := by
  simp only [killed, ENNReal.ofReal_zero, Real.toNNReal_zero]
  change (∫ w in survivalEvent Q 0, f (w 0) ∂(L x).toMeasure) = _
  rw [← integral_indicator (measurableSet_survivalEvent hQ 0)]
  refine (integral_congr_ae (g := fun _ => f x) ?_).trans (by simp)
  filter_upwards [start hL x] with w hw
  have hs : w ∈ survivalEvent Q 0 := (ContinuousPath.exitTime_pos_iff Q hQ w).mpr (hw ▸ hx)
  rw [indicator_of_mem hs, hw]

theorem killed_cont (hL : IsViscousPathFamily hg j ν L) (hQ : IsOpen Q)
    (hx : x ∈ Q) (f : Vec d →ᵇ ℝ) (hf : tsupport f ⊆ Q) :
    Continuous (fun t => killed Q L t f x) := by
  exact (continuous_dissipation_path_transition L ⟨Q,hQ⟩ f hf x
    ((start hL x).mono fun _ hw => hw.symm ▸ hx)).comp continuous_real_toNNReal

/-- At or after exit the stopped representative vanishes on the frontier. -/
theorem killed_stopped (hL : IsViscousPathFamily hg j ν L) (hQ : IsOpen Q)
    (hx : x ∈ Q) {v : Vec d → ℝ} (hv : ∀ y ∉ Q, v y = 0) (t : ℝ) :
    killed Q L t v x =
      ∫ w, v (w (ContinuousPath.exitTimeTrunc Q t.toNNReal w)) ∂(L x).toMeasure := by
  change (∫ w in survivalEvent Q t.toNNReal, v (w t.toNNReal) ∂(L x).toMeasure) = _
  rw [← integral_indicator (measurableSet_survivalEvent hQ _)]
  apply integral_congr_ae
  filter_upwards [start hL x] with w hw
  by_cases hs : w ∈ survivalEvent Q t.toNNReal
  · rw [indicator_of_mem hs, exitTimeTrunc_of_mem_survivalEvent hs]
  rw [indicator_of_notMem hs, exitTimeTrunc_of_notMem_survivalEvent hs]
  have hfin : ContinuousPath.exitTime Q w < ⊤ :=
    lt_of_le_of_lt (not_lt.mp hs) ENNReal.coe_lt_top
  have ho := (ContinuousPath.coordinate_exitTime_mem_frontier Q hQ w (hw ▸ hx) hfin.ne).2
  rw [hQ.interior_eq] at ho
  exact (hv _ ho).symm

private theorem stopped_fubini (hQ : IsOpen Q) (t : ℝ≥0)
    (g : Q →ᵇ ℝ) (f : Vec d →ᵇ ℝ) (he : extendCubeDatum Q g = f)
    (L : Vec d → PathLaw d) (x : Vec d) :
    (∫ w, cubeStoppedIntegral Q t g w ∂(L x).toMeasure) =
      ∫ s in (0 : ℝ)..(t : ℝ), killed Q L s f x := by
  let S := {p : ℝ × ContinuousPath (Vec d) | ENNReal.ofReal p.1 < ContinuousPath.exitTime Q p.2}
  let H (s : ℝ) (w : ContinuousPath (Vec d)) :=
    S.indicator (fun p => f (p.2 p.1.toNNReal)) (s,w)
  have hS : MeasurableSet S := measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
    ((ContinuousPath.measurable_exitTime Q hQ).comp measurable_snd)
  have hH : Measurable (Function.uncurry H) := (f.continuous.measurable.comp
    (ContinuousEval.continuous_eval.measurable.comp
      (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst)))).indicator hS
  have hi : Integrable (Function.uncurry H)
      ((volume.restrict (Ico 0 (t : ℝ))).prod (L x).toMeasure) := by
    refine Integrable.of_bound hH.aestronglyMeasurable ‖f‖ (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, H, indicator]
    split
    · exact f.norm_coe_le_norm _
    · simp
  have h1 (s : ℝ) : killed Q L s f x = ∫ w, H s w ∂(L x).toMeasure := by
    unfold killed
    rw [← integral_indicator (measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime Q hQ))]
    rfl
  have h2 (w) : cubeStoppedIntegral Q t g w = ∫ s in Ico (0 : ℝ) t, H s w := by
    let A := {s : ℝ | ENNReal.ofReal s < ContinuousPath.exitTime Q w}
    change _ = ∫ s in Ico (0 : ℝ) t, A.indicator (fun r => f (w r.toNNReal)) s
    rw [setIntegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      cubeStoppedIntegral, he]
    have eq : {s : ℝ | (0 ≤ s ∧ ENNReal.ofReal s < ContinuousPath.exitTime Q w) ∧ s < t}
        = Ico 0 (t : ℝ) ∩ A := by
      ext s
      exact and_right_comm
    rw [eq]
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.2), ← integral_Ico_eq_integral_Ioc]
  simp_rw [h1, h2]
  exact (integral_integral_swap hi).symm

end
end SpontaneousStochasticity.Sharp.Green
