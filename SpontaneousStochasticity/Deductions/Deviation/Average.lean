module

public import SpontaneousStochasticity.Deductions.Deviation.Moment
public import SpontaneousStochasticity.Sharp.Flip.Scale
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import SpontaneousStochasticity.Sharp.Elliptic.FlipLaw
public import SpontaneousStochasticity.Viscous.Assembly.Law
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
public import SpontaneousStochasticity.Scale.Path
import SpontaneousStochasticity.Gauss.Variance
import SpontaneousStochasticity.Sharp.Flip.HeatEnvelope
import SpontaneousStochasticity.Sharp.Flip.Tails

/-! # Symmetrization with the response density -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Deviation

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp Sharp.Flip PathResults
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

variable {d : ℕ} {γ cstar : ℝ}

open ProbabilityTheory

open Algsuperdiff.Frozen.Assumptions

abbrev Translation (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32) :=
  ∀ (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (z x : Vec d),
    (livePathLawFor hd hg j ν (x + z)).map (Scale.affinePullbackPath z 1 1) =
      livePathLawFor hd hg (Gauge.translateOmegaReg z j) ν x

/-- Translation sends the displacement at a spatial point to the displacement at zero. -/
theorem shift_endpoint {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (tr : Translation hd hg) (j : OmegaReg d γ) (ν : Ioi (0 : ℝ))
    (x : Vec d) (h : ℝ≥0) (k : ℝ) :
    displacementLaw (livePathLawFor hd hg j ν x) x h k =
      displacementLaw (livePathLawFor hd hg (Gauge.translateOmegaReg x j) ν 0) 0 h k := by
  have hc := tr j ν x 0
  rw [zero_add] at hc
  rw [← hc]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [displacementLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map]
  · congr 1
    funext w
    simp [Scale.affinePullbackPath]
  · exact (show Continuous (fun w : ContinuousPath (Vec d) => k • (w h - 0)) from
      ((ContinuousPath.continuous_eval h).sub continuous_const).const_smul k).measurable
  · exact (Scale.continuous_affinePullbackPath x 1 1).measurable

abbrev Dilation (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32) :=
  ∀ (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (m : ℤ) (x : Vec d),
    let s : ℝ := (3 : ℝ) ^ m
    let a : ℝ := (3 : ℝ) ^ ((2 - γ) * (m : ℝ))
    let ν' : Ioi (0 : ℝ) := ⟨(3 : ℝ) ^ (-γ * (m : ℝ)) * ν.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _) ν.2⟩
    (livePathLawFor hd hg j ν (s • x)).map (Scale.affinePullbackPath 0 s a.toNNReal) =
      livePathLawFor hd hg (Gauge.dilateOmegaReg m j) ν' x

/-- Dilation of the normalized one-time observation. -/
theorem dilate_endpoint {d : ℕ} (hd : 2 ≤ d) {γ cstar : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (dil : Dilation hd hg) (hcstar : 0 < cstar)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (m : ℤ)
    (t : ℝ≥0) (ht : 0 < t) :
    let k := (3 : ℝ) ^ m / inviscidSpreadingLength hg hcstar t
    let a := Real.rpow 3 ((2 - γ) * m)
    let ν' : Ioi (0 : ℝ) := ⟨Real.rpow 3 (-γ * m) * ν.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ν.2⟩
    rescaledTimeLaw hg hcstar t ht (livePathLawFor hd hg j ν 0) =
      displacementLaw (livePathLawFor hd hg (Gauge.dilateOmegaReg m j) ν' 0) 0
        ((t : ℝ) / a).toNNReal k := by
  intro k a ν'
  let l := (3 : ℝ) ^ m
  have hl : 0 < l := zpow_pos (by norm_num) _
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hR : 0 < inviscidSpreadingLength hg hcstar t :=
    gaussian_spreadingLength_pos hg hcstar ht
  have hc := dil j ν m 0
  dsimp only at hc
  rw [smul_zero] at hc
  change (livePathLawFor hd hg j ν 0).map (Scale.affinePullbackPath 0 l a.toNNReal) =
    livePathLawFor hd hg (Gauge.dilateOmegaReg m j) ν' 0 at hc
  rw [← hc]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [displacementLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map]
  · change (livePathLawFor hd hg j ν 0).toMeasure.map
      (fun w : ContinuousPath (Vec d) => (inviscidSpreadingLength hg hcstar t)⁻¹ • w t) = _
    congr 1
    funext w
    have hclock : a.toNNReal * ((t : ℝ) / a).toNNReal = t := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, Real.coe_toNNReal a ha.le,
        Real.coe_toNNReal _ (div_nonneg (by positivity) ha.le)]
      field_simp
    change (inviscidSpreadingLength hg hcstar t)⁻¹ • w t =
      k • (l⁻¹ • (w (a.toNNReal * ((t : ℝ) / a).toNNReal) - 0) - 0)
    rw [hclock, sub_zero, sub_zero, smul_smul]
    have hk : k * l⁻¹ = (inviscidSpreadingLength hg hcstar t)⁻¹ := by
      change l / inviscidSpreadingLength hg hcstar t * l⁻¹ = _
      field_simp
    rw [hk]
  · exact (show Continuous (fun w : ContinuousPath (Vec d) =>
      k • (w ((t : ℝ) / a).toNNReal - 0)) from
      ((ContinuousPath.continuous_eval _).sub continuous_const).const_smul k).measurable
  · exact (Scale.continuous_affinePullbackPath 0 l a.toNNReal).measurable

def endpoint (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32) (ν : Ioi (0 : ℝ))
    (t : ℝ≥0) (R : ℝ) (j : OmegaReg d γ) (x : Vec d) :=
  displacementLaw (livePathLawFor hd hg j ν x) x t R⁻¹

variable (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32) (ν : Ioi (0 : ℝ))
  (t : ℝ≥0) (R : ℝ) (i : Fin d)

/-- The normalized displacement law is Borel jointly in the sample and starting point. -/
theorem endpoint_meas [MeasurableSpace (ProbabilityMeasure (Vec d))]
    [BorelSpace (ProbabilityMeasure (Vec d))] :
    Measurable (Function.uncurry (endpoint hd hg ν t R)) := by
  let : MeasurableSpace (PathLaw d) := borel _
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  have hc : Continuous (fun p : PathLaw d × Vec d =>
      displacementLaw p.1 p.2 t R⁻¹) := by
    let f (p : ContinuousPath (Vec d) × Vec d) := R⁻¹ • (p.1 t - p.2)
    have hf : Continuous f :=
      (((ContinuousPath.continuous_eval t).comp continuous_fst).sub continuous_snd).const_smul R⁻¹
    have he : (fun p : PathLaw d × Vec d => displacementLaw p.1 p.2 t R⁻¹) =
        fun p => (p.1.prod (diracProba p.2)).map f := by
      funext p
      apply ProbabilityMeasure.toMeasure_injective
      simp only [displacementLaw, ProbabilityMeasure.toMeasure_map]
      change _ = Measure.map f (p.1.toMeasure.prod (Measure.dirac p.2))
      rw [Measure.prod_dirac, Measure.map_map hf.measurable measurable_prodMk_right]
      rfl
    rw [he]
    exact (ProbabilityMeasure.continuous_map hf).comp
      (ProbabilityMeasure.continuous_prod.comp
        (continuous_fst.prodMk (continuous_diracProba.comp continuous_snd)))
  exact hc.measurable.comp ((measurable_uncurry_viscousPathLaw hd hg ν).prodMk measurable_snd)

/-- The normalized displacement gives exactly the phase used in Lemma 9.8. -/
theorem endpoint_wave (n : ℝ) (j : OmegaReg d γ) (x : Vec d) :
    wave i n (endpoint hd hg ν t R j x) =
      characteristic i n R t (livePathLawFor hd hg j ν) x := by
  rw [wave, endpoint, displacementLaw, ProbabilityMeasure.toMeasure_map, integral_map]
  · apply integral_congr_ae
    apply ae_of_all
    intro w
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [mul_comm _ Complex.I, show n * (R⁻¹ * (w t i - x i)) = n * (w t i - x i) / R by ring]
  · exact (((ContinuousPath.continuous_eval t).sub (continuous_const (y := x))).const_smul R⁻¹).measurable.aemeasurable
  · exact Continuous.aestronglyMeasurable (by fun_prop)

def avgCost (b : Bool) (j : regularPair d γ) :=
  ∫ x, density (R^2) x * cost i (endpoint hd hg ν t R (side b j) x)

variable {P : ProbabilityMeasure (ShellSequence d)}

/-- Averaging with the response density gives the same mean cost on either side of the flip. -/
theorem average_cost (tr : Translation hd hg) (hP : ShellLaw d γ cstar P)
    (hp : MeasurePreserving ((↑) : regularPair d γ → ShellSequence d)
      (pairLaw γ P) P.toMeasure) (hR : 0 < R) (b : Bool) :
    Integrable (avgCost hd hg ν t R i b) (pairLaw γ P) ∧
    (∫ j, avgCost hd hg ν t R i b j ∂pairLaw γ P) =
      ∫ j, cost i (endpoint hd hg ν t R j 0) ∂regLaw γ P := by
  let : MeasurableSpace (ProbabilityMeasure (Vec d)) := borel _
  let : BorelSpace (ProbabilityMeasure (Vec d)) := ⟨rfl⟩
  let : IsProbabilityMeasure (pairLaw γ P) := by
    have : IsProbabilityMeasure ((pairLaw γ P).map ((↑) : regularPair d γ → ShellSequence d)) := by
      rw [hp.map_eq]; infer_instance
    exact Measure.isProbabilityMeasure_of_map hp.measurable.aemeasurable
  let ρ := Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * (R^2).toNNReal))
  let F (j : regularPair d γ) (x : Vec d) := cost i (endpoint hd hg ν t R (side b j) x)
  have hb : Measurable (side (γ := γ) (d := d) b) := by
    cases b
    · exact measurable_subtype_coe.subtype_mk
    · exact ((Elliptic.measurePreserving_flipZero hP).measurable.comp measurable_subtype_coe).subtype_mk
  have hm : Measurable (Function.uncurry F) := (cost_cont i).measurable.comp
    ((endpoint_meas hd hg ν t R).comp
      ((hb.comp measurable_fst).prodMk measurable_snd))
  have hi : Integrable (Function.uncurry F) ((pairLaw γ P).prod ρ) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 25
    apply ae_of_all
    intro p
    change ‖cost i (endpoint hd hg ν t R (side b p.1) p.2)‖ ≤ 25
    rw [Real.norm_eq_abs, abs_of_nonneg (cost_mem i _).1]
    exact (cost_mem i _).2
  have he : avgCost hd hg ν t R i b = fun j => ∫ x, F j x ∂ρ :=
    funext fun j => (integral_density _ (by positivity : 0 < R^2) (F j)).symm
  rw [he]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  have hm0 := (cost_cont i).measurable.comp ((endpoint_meas hd hg ν t R).comp
    (measurable_id.prodMk (measurable_const (a := (0 : Vec d)))))
  have hx (x : Vec d) : (∫ j, F j x ∂pairLaw γ P) =
      ∫ j, cost i (endpoint hd hg ν t R j 0) ∂regLaw γ P := by
    have hs := stationary hP hp b x
    have h := integral_map (μ := pairLaw γ P) hs.measurable.aemeasurable hm0.aestronglyMeasurable
    rw [hs.map_eq] at h
    change (∫ j, cost i (endpoint hd hg ν t R j 0) ∂regLaw γ P) = _ at h
    rw [h]
    apply integral_congr_ae
    apply ae_of_all
    intro j
    exact congrArg (cost i) (shift_endpoint hd hg tr (side b j) ν x t R⁻¹)
  simp_rw [hx]
  simp

end
end SpontaneousStochasticity.Deductions.Deviation
