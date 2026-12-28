module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
public import SpontaneousStochasticity.Sharp.Dyadic.Mass
import SpontaneousStochasticity.PathResults.HeatImages.Time
import SpontaneousStochasticity.PathResults.HeatImages.Tiles
import SpontaneousStochasticity.PathResults.HeatImages.Boundary
import SpontaneousStochasticity.Gauss.Observations
import SpontaneousStochasticity.Sharp.Dyadic.Grid

/-! # Removing the cutoff and the two boundary effects -/

public section

namespace SpontaneousStochasticity.Deductions.Intervals

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp Sharp.Dyadic PathResults Gauss
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ} {L : Vec d → PathLaw d} {z x : Vec d} {l a h r : ℝ}

theorem cube_add {u v : ℝ} {w : Vec d} (hx : x ∈ openCube z u)
    (hw : w ∈ openCube 0 v) : x+w ∈ openCube z (u+v) := by
  intro i hi
  have hx' := hx i hi
  have hw' := hw i hi
  change z i - u/2 < x i ∧ x i < z i + u/2 at hx'
  change 0 - v/2 < w i ∧ w i < 0 + v/2 at hw'
  change z i - (u+v)/2 < x i + w i ∧ x i + w i < z i + (u+v)/2
  constructor <;> linarith

private theorem centered_bound {F : Vec d → ℝ} (hb : ∀ y, |F y| ≤ 1) (y : Vec d) :
    |F y - F z| ≤ 2 := (abs_sub _ _).trans (by linarith [hb y, hb z])

private theorem cutoff_bound {F χ : Vec d → ℝ} (hb : ∀ y, |F y| ≤ 1)
    (hc : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) (y : Vec d) :
    |χ y * (F y - F z)| ≤ 2 := by
  rw [abs_mul, abs_of_nonneg (hc y).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc y).2).trans (centered_bound hb y)

private theorem path_error (hl : 0 < l) {F χ : Vec d → ℝ} {f : Wave d}
    (hm : Measurable F) (hb : ∀ y, |F y| ≤ 1)
    (hf : smoothTest (openCube z l) f)
    (hc : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) (he : ∀ y, f y = ↑(χ y * (F y - F z)))
    (hone : EqOn χ 1 (openCube z (l/3)))
    (hex : (L x).toMeasure (survival (openCube z (l/3)) h)ᶜ ≤ ENNReal.ofReal r)
    (hr : 0 ≤ r) :
    |transition L h F x - F z - (killedAt (openCube z l) L h f x).re| ≤ 2*r := by
  let μ := (L x).toMeasure
  let S := survival (openCube z l) h
  let T := survival (openCube z (l/3)) h
  have hs : MeasurableSet S := measurable_survival (cube_open z hl) h
  have ht : MeasurableSet T := measurable_survival (cube_open z (by positivity)) h
  have hi := obs_integrable (L x) h hm hb
  have hf' : ∀ y, ‖f y‖ ≤ 2 := fun y => by
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact cutoff_bound hb hc y
  have hj : Integrable (fun w : ContinuousPath (Vec d) => f (w h.toNNReal)) μ :=
    Integrable.of_bound (hf.1.continuous.measurable.comp
      (ContinuousPath.continuous_eval _).measurable).aestronglyMeasurable 2
      (ae_of_all _ fun w => hf' _)
  have heq : transition L h F x - F z =
      ∫ w, F (w h.toNNReal) - F z ∂μ := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
    rfl
  rw [heq]
  change |(∫ w, F (w h.toNNReal) - F z ∂μ) -
    (∫ w in S, f (w h.toNNReal) ∂μ).re| ≤ _
  have hre : (∫ w in S, f (w h.toNNReal) ∂μ).re =
      ∫ w in S, (f (w h.toNNReal)).re ∂μ := (integral_re hj.integrableOn).symm
  rw [hre, ← integral_indicator hs]
  have H := gaussian_integral_sub_le_exception μ (F := fun w => F (w h.toNNReal) - F z)
    (G := S.indicator (fun w => (f (w h.toNNReal)).re)) (hi.sub (integrable_const (F z)))
    (hj.re.indicator hs) ht.compl (delta := 0) (b := 2) le_rfl (by norm_num) (by
      intro w hw
      have hw' : w ∈ T := notMem_compl_iff.mp hw
      have hwS : w ∈ S := lt_of_lt_of_le hw'
        (ContinuousPath.exitTime_mono (cube_mono z (by linarith : l/3 ≤ l)) w)
      rw [indicator_of_mem hwS, he, hone (stays hw' le_rfl), Pi.one_apply,
        one_mul, Complex.ofReal_re, sub_self, abs_zero]) (by
      intro w _
      by_cases hw : w ∈ S
      · rw [indicator_of_mem hw, he, Complex.ofReal_re, ← one_sub_mul]
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hc _).2)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hc (w h.toNNReal)).1])).trans
          (centered_bound hb _)
      · rw [indicator_of_notMem hw, sub_zero]
        exact centered_bound hb _)
  exact H.trans (by
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal hr hex) (by norm_num : (0:ℝ) ≤ 2))

private theorem image_error (images : dirichletHeatStmt) (hd : 2 ≤ d) (hl : 0 < l)
    (ha : 0 < a) (hh : 0 < h) {F χ : Vec d → ℝ} {f : Wave d}
    (hm : Measurable F) (hb : ∀ y, |F y| ≤ 1)
    (hf : smoothTest (openCube z l) f)
    (hc : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) (he : ∀ y, f y = ↑(χ y * (F y - F z)))
    (hone : EqOn χ 1 (openCube z (l/3)))
    (hx : x ∈ openCube z (l/9))
    (hex : Spectrum.heatLaw d (a*h).toNNReal (openCube 0 (l/9))ᶜ ≤ ENNReal.ofReal r)
    (hr : 0 ≤ r) :
    |heat (a*h) F x - F z - (dirichletHeat z l a f h x).re| ≤ 4*r := by
  let μ := Spectrum.heatLaw d (a*h).toNNReal
  let T := openCube (0 : Vec d) (l/9)
  have ht : MeasurableSet T := (cube_open _ (by positivity : 0 < l/9)).measurableSet
  have hi : Integrable (fun y => F (x+y)) μ :=
    Integrable.of_bound (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      1 (ae_of_all _ fun _ => hb _)
  have hj := (images d hd z l a hl ha f hf).2.1 h hh.le x
  have hb' : ∀ y, ‖oddExtension z l f y‖ ≤ 2 := by
    rw [HeatImages.odd_eq hl]
    exact HeatImages.images_bound hl hf (fun y => by
      rw [he, Complex.norm_real, Real.norm_eq_abs]
      exact cutoff_bound hb hc y) univ
  have heq : heat (a*h) F x - F z = ∫ y, F (x+y) - F z ∂μ := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
    rfl
  have hre : (∫ y, oddExtension z l f (x+y) ∂μ).re =
      ∫ y, (oddExtension z l f (x+y)).re ∂μ := (integral_re hj).symm
  rw [heq, dirichletHeat]
  change |(∫ y, F (x+y) - F z ∂μ) - (∫ y, oddExtension z l f (x+y) ∂μ).re| ≤ _
  rw [hre]
  have H := gaussian_integral_sub_le_exception μ (F := fun y => F (x+y) - F z)
    (G := fun y => (oddExtension z l f (x+y)).re) (hi.sub (integrable_const (F z))) hj.re
    ht.compl (delta := 0) (b := 4) le_rfl (by norm_num) (by
      intro y hy
      have hx' : x+y ∈ openCube z (l/3) := cube_mono _ (by linarith : l/9+l/9 ≤ l/3)
        (cube_add hx (notMem_compl_iff.mp hy))
      rw [HeatImages.odd_eq hl, HeatImages.images_inside hl _ (cube_mono _ (by linarith : l/3 ≤ l) hx'),
        he, hone hx', Pi.one_apply, one_mul, Complex.ofReal_re, sub_self, abs_zero]) (by
      intro y _
      exact (abs_sub _ _).trans (by linarith [centered_bound (z := z) hb (x+y),
        (Complex.abs_re_le_norm (oddExtension z l f (x+y))).trans (hb' (x+y))]))
  exact H.trans (by
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal hr hex) (by norm_num : (0:ℝ) ≤ 4))

/-- The probability of the two boundary errors bounds the difference
between the unconfined comparison and the killed comparison. -/
theorem remove_boundaries (images : dirichletHeatStmt) (hd : 2 ≤ d) (hl : 0 < l)
    (ha : 0 < a) (hh : 0 < h) {F χ : Vec d → ℝ} {f : Wave d}
    (hm : Measurable F) (hb : ∀ y, |F y| ≤ 1)
    (hf : smoothTest (openCube z l) f)
    (hc : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) (he : ∀ y, f y = ↑(χ y * (F y - F z)))
    (hone : EqOn χ 1 (openCube z (l/3))) (hx : x ∈ openCube z (l/9))
    (hex : (L x).toMeasure (survival (openCube z (l/3)) h)ᶜ ≤ ENNReal.ofReal r)
    (hgauss : Spectrum.heatLaw d (a*h).toNNReal (openCube 0 (l/9))ᶜ ≤ ENNReal.ofReal r)
    (hr : 0 ≤ r) :
    |transition L h F x - heat (a*h) F x| ≤
      ‖killedAt (openCube z l) L h f x - dirichletHeat z l a f h x‖ + 6*r := by
  have hp := path_error hl hm hb hf hc he hone hex hr
  have hg := image_error images hd hl ha hh hm hb hf hc he hone hx hgauss hr
  have hmid := Complex.abs_re_le_norm (killedAt (openCube z l) L h f x - dirichletHeat z l a f h x)
  rw [Complex.sub_re] at hmid
  apply abs_le.mpr
  have hp' := abs_le.mp hp
  have hg' := abs_le.mp hg
  have hc' := abs_le.mp hmid
  constructor <;> linarith

end

end SpontaneousStochasticity.Deductions.Intervals
