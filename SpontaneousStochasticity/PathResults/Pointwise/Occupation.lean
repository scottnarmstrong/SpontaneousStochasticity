module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
public import SpontaneousStochasticity.Sharp.Green.Moving
import SpontaneousStochasticity.Sharp.Green.Duality
import SpontaneousStochasticity.Sharp.Green.Stopped
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary
import MarkovProcess.Killed.Kernel
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Remaining occupation for continuous loads with zero boundary values -/

open Homogenization MeasureTheory MarkovProcess Set Filter Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace SpontaneousStochasticity.PathResults.Pointwise
open Viscous Sharp Sharp.Green
public section
noncomputable section

variable {d : ℕ} {Q : Set (Vec d)} {L : Vec d → PathLaw d}
  {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)}
  {z x : Vec d} {r a h : ℝ}

open DivergenceFormProcess.StoppedDirichlet DivergenceFormProcess.Form

private theorem restrict_load (f : Space d) (hf : ∀ y ∉ Q, f y = 0) :
    ∃ g : Q →ᵇ ℝ, extendCubeDatum Q g = f := by
  let g : Q →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => f y) (f.continuous.comp continuous_subtype_val) ‖f‖ fun y => f.norm_coe_le_norm y
  refine ⟨g, funext fun y => ?_⟩
  rw [extendCubeDatum_apply]
  split
  · rfl
  · exact (hf _ ‹_›).symm

/-- Uniform approximation by functions supported inside the open set gives
time continuity even when the closed support touches the boundary. -/
theorem trans_cont (hL : IsViscousPathFamily hg j ν L) (hQ : IsOpen Q)
    (hx : x ∈ Q) (f : Space d) (hf : ∀ y ∉ Q, f y = 0) :
    Continuous (fun t => trans hQ L x t f) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε, hε, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  obtain ⟨g, hg', hfg⟩ := Metric.mem_closure_iff.mp (closure_tests f hf) ε hε
  refine ⟨fun t => trans hQ L x t g, ?_, fun t => hsub (lt_of_le_of_lt
    (trans_dist hQ L x t f g) hfg)⟩
  simp only [trans_eq]
  exact killed_cont hL hQ hx g hg'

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

/-- Expected remaining occupation equals total occupation less accumulated occupation. -/
theorem stopped_zero [NeZero d] (hd : 2 ≤ d) (hL : IsViscousPathFamily hg j ν L)
    (hl : 0 < r) (hx : x ∈ openCube z r) (f : Vec d →ᵇ ℝ)
    (hf : ∀ y ∉ openCube z r, f y = 0) {t : ℝ} (ht : 0 ≤ t) :
    killed (openCube z r) L t (occ (openCube z r) L f) x =
      occ (openCube z r) L f x - ∫ s in (0 : ℝ)..t, killed (openCube z r) L s f x := by
  obtain ⟨g, he⟩ := restrict_load f hf
  let Q := openCube z r
  let v := viscousCubeRep hg j ν hd z hl 0 le_rfl (extendCubeDatum Q g)
    (measurable_extendCubeDatum z r g) (abs_extendCubeDatum_le_norm z r g)
  have hv := (viscousCubeRep_spec hg j ν hd z hl 0 le_rfl _
    (measurable_extendCubeDatum z r g) (abs_extendCubeDatum_le_norm z r g)).1
  have eq : EqOn (⇑v) (occ Q L f) Q := by
    intro y hy
    rw [← he]
    exact viscousCubeRep_eq_integral_of_isViscousPathFamily hd hL z hl 0 le_rfl g hy
  have hQ := (viscousCube_domain z r).1
  rw [← killed_congr eq hQ, killed_stopped hL hQ hx hv, ← eq hx]
  have hh := viscousCubeRep_stopped hd hL z hl g t.toNNReal x hx
  dsimp only at hh
  rw [stopped_fubini hQ _ g f he, Real.coe_toNNReal t ht] at hh
  exact hh

variable [NeZero d] {B : Space d →L[ℝ] Space d}

/-- A variational representative is the occupation potential whenever the
two loads agree in the open cube. -/
theorem potential_eq (hd : 2 ≤ d) (hL : IsViscousPathFamily hg j ν L)
    (hr : 0 < r) (hB : Represents (openCube z r) L B)
    {F v : Vec d → ℝ} (hv : represents (openCube z r) ν 0 (anchoredStream hg j) F v)
    (f : Space d) (hf : ∀ y ∉ openCube z r, f y = 0) (he : EqOn f F (openCube z r))
    (hx : x ∈ openCube z r) : B f x = v x := by
  obtain ⟨g, he'⟩ := restrict_load f hf
  obtain ⟨hc, hz, u, hu, hw⟩ := hv
  let w : C(Vec d, ℝ) := ⟨v, hc⟩
  have hm := measurable_extendCubeDatum z r g
  have hb := abs_extendCubeDatum_le_norm z r g
  have eq : viscousCubeRep hg j ν hd z hr 0 le_rfl _ hm hb = w := by
    refine (existsUnique_viscousCubeRep hg j ν hd z hr 0 le_rfl _ hm hb).unique
      (viscousCubeRep_spec ..) ⟨hz, u, hu, ?_⟩
    rw [funext (viscousAnalyticData_a hg j ν hd)]
    apply IsScalarForcedWeakSolution.congr_datum hw
    filter_upwards [ae_restrict_mem (viscousCube_domain z r).1.measurableSet] with y hy
    rw [he', he hy]
  rw [hB.inside f hx, ← he']
  exact (viscousCubeRep_eq_integral_of_isViscousPathFamily hd hL z hr 0 le_rfl g hx).symm.trans
    (congrArg (fun u : C(Vec d, ℝ) => u x) eq)

/-- Differentiating the expected remaining occupation with the load held fixed. -/
theorem fixed_deriv (hd : 2 ≤ d) (hL : IsViscousPathFamily hg j ν L)
    (hr : 0 < r) (hx : x ∈ openCube z r) (hB : Represents (openCube z r) L B)
    (f : Space d) (hf : ∀ y ∉ openCube z r, f y = 0) {s : ℝ} (hs : 0 < s) :
    let T := trans (viscousCube_domain z r).1 L x
    HasDerivAt (fun t => T t (B f)) (-(T s f)) s := by
  let hQ := (viscousCube_domain z r).1
  have hc : Continuous (fun t => killed (openCube z r) L t f x) := by
    simpa only [trans_eq] using trans_cont hL hQ hx f hf
  have H := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ := volume) 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simp only [trans_eq]
  apply (H.const_sub (B f x)).congr_of_eventuallyEq
  filter_upwards [le_mem_nhds hs] with t ht
  rw [killed_congr (fun _ hy => hB.inside f hy) hQ, stopped_zero hd hL hr hx f hf ht,
    hB.inside f hx]

end
end
end SpontaneousStochasticity.PathResults.Pointwise
