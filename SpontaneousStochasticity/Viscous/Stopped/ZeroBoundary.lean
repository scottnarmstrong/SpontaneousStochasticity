module

public import SpontaneousStochasticity.Viscous.Stopped.OccupationSplit
public import SpontaneousStochasticity.Viscous.Exist.Representative
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Viscous.Tests.Cube
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Regularity.ScalarWeakMaximumPrinciple
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # The stopped Dirichlet identity with zero boundary data -/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form DivergenceFormProcess.StoppedDirichlet
open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ} {gamma : ℝ} {hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32}
  {j : OmegaReg d gamma} {nu : {v : ℝ // 0 < v}} {L : Vec d → PathLaw d}

/-- Every path family with the killed resolvent characterization has finite mean
exit time on every bounded open cube. -/
theorem viscous_mean_exit_finite (hL : IsViscousPathFamily hgamma j nu L)
    (z : Vec d) {r : ℝ} (hr : 0 < r) {x : Vec d} (hx : x ∈ openCube z r) :
    (∫⁻ w, ContinuousPath.exitTime (openCube z r) w ∂(L x).toMeasure) < ⊤ :=
  (hL.2 z r hr).1 x hx

variable [NeZero d]

/-- The continuous zero extension of the variational solution, read under an
arbitrary family with the characterization of viscous path families. -/
theorem viscousCubeRep_eq_integral_of_isViscousPathFamily (hd : 2 ≤ d)
    (hL : IsViscousPathFamily hgamma j nu L) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) (f : openCube z r →ᵇ ℝ) {x : Vec d}
    (hx : x ∈ openCube z r) :
    viscousCubeRep hgamma j nu hd z hr lam hlam (extendCubeDatum (openCube z r) f)
      (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f) x =
      ∫ w, cubeOccupation (openCube z r) lam f w ∂(L x).toMeasure :=
  viscousCubeRep_eq_competitor_occupation hd hL z hr lam hlam f hx

/-- The expected exit time is the continuous zero-boundary solution with source
one, evaluated at the starting point. -/
theorem viscous_mean_exit_eq_cubeRep (hd : 2 ≤ d)
    (hL : IsViscousPathFamily hgamma j nu L) (z : Vec d) {r : ℝ} (hr : 0 < r)
    {x : Vec d} (hx : x ∈ openCube z r) :
    let Q := openCube z r
    let f : Q →ᵇ ℝ := BoundedContinuousFunction.const Q 1
    viscousCubeRep hgamma j nu hd z hr 0 le_rfl (extendCubeDatum Q f)
      (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f) x =
      ∫ w, (ContinuousPath.exitTime Q w).toReal ∂(L x).toMeasure := by
  dsimp only
  rw [viscousCubeRep_eq_integral_of_isViscousPathFamily hd hL z hr _ _ _ hx]
  let Q := openCube z r
  let f : Q →ᵇ ℝ := BoundedContinuousFunction.const Q 1
  let μ := (L x).toMeasure
  refine integral_congr_ae ?_
  filter_upwards [ae_lt_top (μ := μ)
    (ContinuousPath.measurable_exitTime Q (viscousCube_domain z r).isOpen)
    (viscous_mean_exit_finite hL z hr hx).ne] with w hw
  change occupationIntegral Q 0 (extendCubeDatum Q f) w = _
  rw [occupationIntegral]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  let S := {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ContinuousPath.exitTime Q w}
  have hS : S = Ico 0 (ContinuousPath.exitTime Q w).toReal := by
    ext s
    exact and_congr_right (fun hs => ENNReal.ofReal_lt_iff_lt_toReal hs hw.ne)
  calc
    _ = ∫ s in S, (1 : ℝ) := by
      have hmS : MeasurableSet S := by rw [hS]; exact measurableSet_Ico
      refine setIntegral_congr_fun hmS fun s hs => ?_
      have hm := ContinuousPath.mem_of_lt_exitTime Q w (Real.toNNReal s) hs.2
      rw [extendCubeDatum_apply, dite_eq_left hm]
      rfl
    _ = _ := by
      rw [hS, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico,
        sub_zero, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

omit [NeZero d] in
private theorem stopped_zero_of_occupation {K : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily L K) (z : Vec d) (r : ℝ) (t : NNReal)
    (f : openCube z r →ᵇ ℝ) {x : Vec d} (hx : x ∈ openCube z r)
    (hmean : (∫⁻ w, ContinuousPath.exitTime (openCube z r) w ∂(L x).toMeasure) < ⊤)
    (v : Vec d → ℝ) (hv0 : ∀ y ∉ openCube z r, v y = 0)
    (hocc : ∀ y ∈ openCube z r, v y = ∫ w, cubeOccupation (openCube z r) 0 f w
      ∂(L y).toMeasure) :
    (∫ w, v (w (ContinuousPath.exitTimeTrunc (openCube z r) t w)) ∂(L x).toMeasure) =
      v x - ∫ w, cubeStoppedIntegral (openCube z r) t f w ∂(L x).toMeasure := by
  let Q := openCube z r
  let μ := (L x).toMeasure
  let S := survivalEvent Q t
  let F := cubeOccupation Q 0 f
  let G := cubeStoppedIntegral Q t f
  let R (w : ContinuousPath (Vec d)) := S.indicator (fun w => F (ContinuousPath.shift t w)) w
  have hQ : IsOpen Q := (viscousCube_domain z r).isOpen
  have hS : MeasurableSet S := measurableSet_survivalEvent hQ t
  have hF := integrable_occupationIntegral hQ le_rfl (measurable_extendCubeDatum z r f)
    (abs_extendCubeDatum_le_norm z r f) hmean
  have hG := integrable_viscous_cubeStoppedIntegral z r t f μ
  have hfin := ae_lt_top (ContinuousPath.measurable_exitTime Q hQ) hmean.ne
  have hsplit : F =ᵐ[μ] fun w => G w + R w := by
    filter_upwards [hfin] with w hw
    exact cubeOccupation_zero_split z r t f w hw.ne
  have hR : Integrable R μ := by
    refine (hF.sub hG).congr ?_
    filter_upwards [hsplit] with w hw
    exact sub_eq_iff_eq_add'.mpr hw
  have hmeanEq : v x = (∫ w, G w ∂μ) + ∫ w in S, F (ContinuousPath.shift t w) ∂μ := by
    rw [hocc x hx, integral_congr_ae hsplit, integral_add hG hR, integral_indicator hS]
  have hresume := setIntegral_viscous_restart hM x t S
    (measurableSet_survivalEvent_canonicalFiltration hQ t)
    (measurable_viscous_occupationIntegral_zero hQ (measurable_extendCubeDatum z r f))
    (integrable_indicator_iff hS |>.mp hR)
  have hstart : ∀ᵐ w ∂μ, w 0 = x :=
    (mem_ae_iff_prob_eq_one ((ContinuousPath.measurable_coordinateProcess 0)
      (measurableSet_singleton x))).mpr (hM.2.2.1 x)
  have hstop :
      (fun w : ContinuousPath (Vec d) => v (w (ContinuousPath.exitTimeTrunc Q t w))) =ᵐ[μ]
        S.indicator (fun w => v (w t)) := by
    filter_upwards [hstart, hfin] with w hw0 hwfin
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw, exitTimeTrunc_of_mem_survivalEvent hw]
    · rw [indicator_of_notMem hw, exitTimeTrunc_of_notMem_survivalEvent hw]
      have hfront := ContinuousPath.coordinate_exitTime_mem_frontier Q hQ w (hw0 ▸ hx) hwfin.ne
      rw [hQ.frontier_eq] at hfront
      exact hv0 _ hfront.2
  rw [integral_congr_ae hstop, integral_indicator hS, hmeanEq, add_sub_cancel_left, hresume]
  exact setIntegral_congr_fun hS fun w hw =>
    hocc _ (ContinuousPath.mem_of_lt_exitTime Q w t hw)

/-- The canonical zero-boundary representative satisfies the stopped identity. -/
theorem viscousCubeRep_stopped (hd : 2 ≤ d) (hL : IsViscousPathFamily hgamma j nu L)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (f : openCube z r →ᵇ ℝ)
    (t : NNReal) (x : Vec d) (hx : x ∈ openCube z r) :
    let Q := openCube z r
    let v := viscousCubeRep hgamma j nu hd z hr 0 le_rfl (extendCubeDatum Q f)
      (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)
    (∫ w, v (w (ContinuousPath.exitTimeTrunc Q t w)) ∂(L x).toMeasure) =
      v x - ∫ w, cubeStoppedIntegral Q t f w ∂(L x).toMeasure := by
  obtain ⟨_, hM⟩ := hL.1
  obtain ⟨hv0, _⟩ := viscousCubeRep_spec hgamma j nu hd z hr 0 le_rfl
    (extendCubeDatum (openCube z r) f) (measurable_extendCubeDatum z r f)
    (abs_extendCubeDatum_le_norm z r f)
  exact stopped_zero_of_occupation hM z r t f hx (viscous_mean_exit_finite hL z hr hx) _ hv0
    (fun _ hy => viscousCubeRep_eq_integral_of_isViscousPathFamily hd hL z hr 0 le_rfl f hy)

private theorem ae_eq_of_zero_boundary_weak (hd : 2 ≤ d)
    (z : Vec d) (r : ℝ) {F : Vec d → ℝ} {u : H1Function (openCube z r)}
    (hu0 : MemH10 (openCube z r) u.toFun) {w : H10Function (openCube z r)}
    (hu : IsScalarForcedWeakSolution (viscousAnalyticData hgamma j nu hd).a
      (openCube z r) F u)
    (hw : IsScalarForcedWeakSolution (viscousAnalyticData hgamma j nu hd).a
      (openCube z r) F w.toH1Function) :
    u.toFun =ᵐ[volume.restrict (openCube z r)] w.toH1Function.toFun := by
  let Q := openCube z r
  let hQ := viscousCube_domain z r
  let A := viscousAnalyticData hgamma j nu hd
  have hEll := partEllipticity A hQ
  let Y := u - w.toH1Function
  have hY : IsScalarForcedWeakSolution A.a Q (fun _ => 0) Y := by
    refine (hu.sub hEll hw).congr_datum ?_
    exact Filter.Eventually.of_forall fun x => (sub_self (F x)).symm
  have htrace : MemH10 Q (fun x => Y.toFun x - (0 : H1Function Q).toFun x) := by
    simpa only [Y, H1Function.sub_toFun, H1Function.zero_toFun, Pi.zero_apply, sub_zero] using
      memH10_sub hu0 w.memH10
  have habs := ae_abs_le_of_isScalarForcedWeakSolution_zero hQ A.hnu hEll hY htrace
    (M := 0) (fun x => by rw [H1Function.zero_toFun, Pi.zero_apply, abs_zero])
  filter_upwards [habs] with x hx
  rw [abs_nonpos_iff, H1Function.sub_toFun] at hx
  exact sub_eq_zero.mp hx

/-- The Dirichlet solution with zero boundary values, for an arbitrary bounded open cube. -/
theorem viscous_stopped_dirichlet_zero (hd : 2 ≤ d)
    (hL : IsViscousPathFamily hgamma j nu L) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (f : openCube z r →ᵇ ℝ) (u : H1Function (openCube z r))
    (hu0 : MemH10 (openCube z r) u.toFun)
    (hu : IsScalarForcedWeakSolution (viscousAnalyticData hgamma j nu hd).a
      (openCube z r) (extendCubeDatum (openCube z r) f) u) :
    ∃ v : C(Vec d, ℝ),
      (∀ y ∉ openCube z r, v y = 0) ∧
      (u.toFun =ᵐ[volume.restrict (openCube z r)] fun y => v y) ∧
      ∀ (t : NNReal) (x : Vec d), x ∈ openCube z r →
        (∫ w, v (w (ContinuousPath.exitTimeTrunc (openCube z r) t w))
          ∂(L x).toMeasure) =
          v x - ∫ w, cubeStoppedIntegral (openCube z r) t f w ∂(L x).toMeasure := by
  let Q := openCube z r
  let v := viscousCubeRep hgamma j nu hd z hr 0 le_rfl (extendCubeDatum Q f)
    (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)
  obtain ⟨hv0, w, hwv, hw⟩ := viscousCubeRep_spec hgamma j nu hd z hr 0 le_rfl
    (extendCubeDatum Q f) (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)
  simp only [zero_mul, sub_zero] at hw
  exact ⟨v, hv0, (ae_eq_of_zero_boundary_weak hd z r hu0 hu hw).trans hwv,
    viscousCubeRep_stopped hd hL z hr f⟩

end

end SpontaneousStochasticity.Viscous
