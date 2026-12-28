module

public import SpontaneousStochasticity.Newton.Field
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Newton.Radial
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Local integrability and size of the Newtonian field on a cube -/

public section

open Homogenization MeasureTheory WithLp Set Metric
open scoped ENNReal

namespace SpontaneousStochasticity.Newton

variable {d : ℕ} {z : Vec d} {a : ℝ} {b : Vec d → ℝ}

theorem newton_cube_measurable (z : Vec d) (a : ℝ) : MeasurableSet (openCube z a) := by
  unfold openCube
  exact MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioo)

private theorem cube_euclidean_dist_lt (ha : 0 < a) {x y : Vec d}
    (hx : x ∈ closure (openCube z a)) (hy : y ∈ openCube z a) :
    ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ < (d + 1 : ℝ) * a := by
  have hc : ∀ i : Fin d, |x i - y i| ≤ a := by
    have hx' := hx
    rw [Classical.closure_openCube_eq_supClosedBall z ha, Metric.mem_closedBall,
      dist_pi_le_iff (half_pos ha).le] at hx'
    intro i
    have hxi := abs_le.mp (show |x i - z i| ≤ a / 2 from hx' i)
    have hyi := hy i (mem_univ i)
    change z i - a / 2 < y i ∧ y i < z i + a / 2 at hyi
    rw [abs_le]
    constructor <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2]
  have hsum : ∑ i : Fin d, (x i - y i) ^ 2 ≤ d * a ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin d, a ^ 2 := Finset.sum_le_sum fun i _ => sq_le_sq' (abs_le.mp (hc i)).1
        (abs_le.mp (hc i)).2
      _ = _ := by simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt (by positivity) (by positivity)]
  change (∑ i : Fin d, ‖x i - y i‖ ^ 2) < ((d + 1 : ℝ) * a) ^ 2
  simp only [Real.norm_eq_abs, sq_abs]
  refine hsum.trans_lt ?_
  rw [mul_pow]
  exact mul_lt_mul_of_pos_right (by nlinarith only [sq_nonneg (d : ℝ), Nat.cast_nonneg (α := ℝ) d])
    (pow_pos ha _)

/-- The translated radial majorant is integrable on the cube, including at a boundary center. -/
theorem newton_cube_radial_bound (hd : 0 < d) (ha : 0 < a) {s : ℝ} (hs : s < 1)
    {x : Vec d} (hx : x ∈ closure (openCube z a)) :
    let g : Vec d → ℝ := fun y => ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ ^ (1 - d - s)
    IntegrableOn g (openCube z a) ∧
      (∫ y in openCube z a, g y) ≤ newtonSphereArea d * (((d + 1 : ℝ) * a) ^ (1 - s) / (1 - s)) := by
  dsimp only
  have hnorm (y : Vec d) :
      ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ =
        ‖(toLp 2 (y - x) : EuclideanSpace ℝ (Fin d))‖ := by
    change ‖(toLp 2 x : EuclideanSpace ℝ (Fin d)) - toLp 2 y‖ = _
    exact norm_sub_rev _ _
  simp_rw [hnorm]
  let R : ℝ := (d + 1 : ℝ) * a
  have hR : 0 < R := by dsimp [R]; positivity
  let e : Vec d ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (MeasurableEquiv.subRight x).trans (MeasurableEquiv.toLp 2 (Vec d))
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin d)).comp (measurePreserving_sub_right volume x)
  let B : Set (EuclideanSpace ℝ (Fin d)) := ball 0 R
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun w => ‖w‖ ^ (1 - d - s)
  have hB : MeasurableSet B := measurableSet_ball
  have hpre : MeasurableSet (e ⁻¹' B) := e.measurable hB
  have hsB : openCube z a ⊆ e ⁻¹' B := fun y hy =>
    mem_ball_zero_iff.mpr ((hnorm y) ▸ cube_euclidean_dist_lt ha hx hy)
  have hfi : IntegrableOn f B := newton_radial_integrable hd hs
  have hcomp : (e ⁻¹' B).indicator (f ∘ e) = B.indicator f ∘ e := by
    funext y
    rfl
  have hi : IntegrableOn (f ∘ e) (e ⁻¹' B) := by
    rw [← integrable_indicator_iff hpre, hcomp]
    exact he.integrable_comp_of_integrable ((integrable_indicator_iff hB).2 hfi)
  refine ⟨hi.mono_set hsB, ?_⟩
  calc
    (∫ y in openCube z a, f (e y)) ≤ ∫ y in e ⁻¹' B, f (e y) :=
      setIntegral_mono_set hi (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)
        (Filter.Eventually.of_forall hsB)
    _ = ∫ w in B, f w := by
      change (∫ y in e ⁻¹' B, (f ∘ e) y) = _
      rw [← integral_indicator hpre, ← integral_indicator hB]
      exact (congrArg (fun g : Vec d → ℝ => ∫ y, g y) hcomp).trans
        (he.integral_comp e.measurableEmbedding _)
    _ = _ := newton_radial_integral hd hs hR

theorem newton_field_integrand_measurable (x : Vec d)
    (hb : AEStronglyMeasurable b (volume.restrict (openCube z a))) :
    AEStronglyMeasurable (fun y => b y • newtonKernel (toLp 2 (x - y)))
      (volume.restrict (openCube z a)) := by
  have h : Measurable (fun y : Vec d => (toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))) :=
    (MeasurableEquiv.toLp 2 (Vec d)).measurable.comp (measurable_const.sub measurable_id)
  exact hb.smul (newton_kernel_measurable.comp h).aestronglyMeasurable

private theorem field_integrand_norm_bound (hd : 0 < d)
    (hb : MemLp b ∞ (volume.restrict (openCube z a))) (x : Vec d) :
    ∀ᵐ y ∂volume.restrict (openCube z a),
      ‖b y • newtonKernel (toLp 2 (x - y))‖ ≤
        (lpNorm b ∞ (volume.restrict (openCube z a)) * (newtonSphereArea d)⁻¹) *
        ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ ^ ((1 : ℝ) - d) := by
  filter_upwards [ae_le_lpNorm_exponent_top hb] with y hy
  rw [norm_smul, mul_assoc]
  exact mul_le_mul hy (newton_kernel_norm_le hd _) (norm_nonneg _) lpNorm_nonneg

theorem newton_field_integrableOn (hd : 0 < d) (ha : 0 < a)
    (hb : MemLp b ∞ (volume.restrict (openCube z a))) {x : Vec d}
    (hx : x ∈ closure (openCube z a)) :
    IntegrableOn (fun y => b y • newtonKernel (toLp 2 (x - y))) (openCube z a) := by
  have hi := (newton_cube_radial_bound hd ha (s := 0) zero_lt_one hx).1
  simp only [sub_zero] at hi
  exact (hi.const_mul _).mono' (newton_field_integrand_measurable x hb.aestronglyMeasurable)
    (field_integrand_norm_bound hd hb x)

theorem newton_field_aestronglyMeasurable
    (hb : AEStronglyMeasurable b (volume.restrict (openCube z a))) :
    AEStronglyMeasurable (newtonField z a b) (volume.restrict (openCube z a)) := by
  let μ : Measure (Vec d) := volume.restrict (openCube z a)
  have hk : Measurable (fun p : Vec d × Vec d => newtonKernel (toLp 2 (p.1 - p.2))) :=
    newton_kernel_measurable.comp <| (MeasurableEquiv.toLp 2 (Vec d)).measurable.comp
      (measurable_fst.sub measurable_snd)
  have h : AEStronglyMeasurable (fun p : Vec d × Vec d =>
      b p.2 • newtonKernel (toLp 2 (p.1 - p.2))) (μ.prod μ) :=
    hb.comp_snd.smul hk.aestronglyMeasurable
  exact h.integral_prod_right'

/-- A pointwise size bound on the closure, hence also the essential supremum bound. -/
theorem newton_field_norm_le (hd : 0 < d) (ha : 0 < a)
    (hb : MemLp b ∞ (volume.restrict (openCube z a))) {x : Vec d}
    (hx : x ∈ closure (openCube z a)) :
    ‖newtonField z a b x‖ ≤ (d + 1 : ℝ) * a * lpNorm b ∞ (volume.restrict (openCube z a)) := by
  obtain ⟨hi, hI⟩ := newton_cube_radial_bound hd ha (s := 0) zero_lt_one hx
  simp only [sub_zero, Real.rpow_one, div_one] at hi hI
  have hA := newton_sphereArea_pos hd
  calc
    _ ≤ ∫ y in openCube z a, (lpNorm b ∞ (volume.restrict (openCube z a)) *
        (newtonSphereArea d)⁻¹) * ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ ^ ((1 : ℝ) - d) :=
      norm_integral_le_of_norm_le (hi.const_mul _) (field_integrand_norm_bound hd hb x)
    _ ≤ _ := by
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hI (mul_nonneg (lpNorm_nonneg (f := b) (p := ∞) (μ := volume.restrict (openCube z a)))
        (inv_nonneg.mpr hA.le))).trans_eq ?_
      field_simp

/-- The essential supremum of the field is controlled by the side length and load norm. -/
theorem newton_field_lpNorm_le (hd : 0 < d) (ha : 0 < a)
    (hb : MemLp b ∞ (volume.restrict (openCube z a))) :
    lpNorm (newtonField z a b) ∞ (volume.restrict (openCube z a)) ≤
      (d + 1 : ℝ) * a * lpNorm b ∞ (volume.restrict (openCube z a)) := by
  let μ : Measure (Vec d) := volume.restrict (openCube z a)
  have hbdd : ∀ᵐ x ∂μ, ‖newtonField z a b x‖ ≤ (d + 1 : ℝ) * a * lpNorm b ∞ μ := by
    filter_upwards [ae_restrict_mem (newton_cube_measurable z a)] with x hx
    exact newton_field_norm_le hd ha hb (subset_closure hx)
  rw [← toReal_eLpNorm]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) lpNorm_nonneg) ?_
  rw [eLpNorm_exponent_top (newton_field_aestronglyMeasurable hb.aestronglyMeasurable)]
  exact eLpNormEssSup_le_of_ae_bound hbdd

end SpontaneousStochasticity.Newton
