module

public import SpontaneousStochasticity.Deductions.Dynkin.Paths
public import SpontaneousStochasticity.Deductions.Dynkin.Noise
import SpontaneousStochasticity.Deductions.Dynkin.DriftStep
import Mathlib.MeasureTheory.Integral.Prod

/-! # Mean drift replacement and the uniform generator estimate -/

public section

namespace SpontaneousStochasticity.Deductions.Dynkin

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set TopologicalSpace Yaglom
open scoped Distributions ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}
local notation "W" => ContinuousPath (Vec d)
local notation "Test" => 𝓓((⊤ : Opens (Vec d)), ℝ)

variable {h : SmoothStream d} {ν : Ioi (0 : ℝ)} {L : Family d} {X : ContinuousPath (Vec d) → ContinuousPath (Vec d)}

theorem measurable_offset (H : Solution h ν L X) (t : ℝ≥0) :
    Measurable (fun w : W => offset h (X w) t) := by
  have he (w : W) : offset h (X w) t = X w t - w t := by
    rw [H.eqn w t, add_sub_cancel_left]
  simp_rw [he]
  exact ((ContinuousPath.continuous_eval t).measurable.comp H.meas).sub
    (ContinuousPath.continuous_eval t).measurable

/-- After taking expectations the drift freezing error is of order
(t^{3/2}+t^2), uniformly in the initial point. -/
theorem offset_mean_error (H : Solution h ν L X) {B : ℝ}
    (hb : ∀ y, ‖drift h y‖ ≤ B) {K : ℝ≥0} (hk : LipschitzWith K (drift h))
    (x : Vec d) (t : ℝ≥0) :
    Integrable (fun w : W => ‖offset h (X w) t - (t : ℝ) • drift h x‖)
      (Brown.brownianPathLaw ν x).toMeasure ∧
    (∫ w : W, ‖offset h (X w) t - (t : ℝ) • drift h x‖
      ∂(Brown.brownianPathLaw ν x).toMeasure) ≤ K * t * (spread d ν t + B * t) := by
  let μ := (Brown.brownianPathLaw ν x).toMeasure
  let m := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let : IsFiniteMeasure m := ⟨by
    simp only [m, Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top⟩
  let g (w : W) (s : ℝ) := ‖drift h (X w s.toNNReal) - drift h x‖
  have hm : Measurable (Function.uncurry g) := by
    have he : Measurable (fun p : W × ℝ => X p.1 p.2.toNNReal) :=
      ContinuousEval.continuous_eval.measurable.comp
        ((H.meas.comp measurable_fst).prodMk (measurable_real_toNNReal.comp measurable_snd))
    exact (((drift_regular h).1.continuous.measurable.comp he).sub measurable_const).norm
  have hg (w : W) (s : ℝ) : ‖g w s‖ ≤ 2 * B := by
    rw [Real.norm_of_nonneg (norm_nonneg _), two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))
  have hi : Integrable (Function.uncurry g) (μ.prod m) :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun p => hg p.1 p.2)
  have he : Integrable (fun w : W => ‖offset h (X w) t - (t : ℝ) • drift h x‖) μ := by
    apply Integrable.of_bound ((measurable_offset H t).sub measurable_const).norm.aestronglyMeasurable
      (2 * B * (t : ℝ))
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ ‖offset h (X w) t‖ + ‖(t : ℝ) • drift h x‖ := norm_sub_le _ _
      _ ≤ B * t + t * B := by
        rw [norm_smul, Real.norm_of_nonneg t.coe_nonneg]
        exact add_le_add (offset_bound hb (X w) t) (mul_le_mul_of_nonneg_left (hb _) t.coe_nonneg)
      _ = _ := by ring
  refine ⟨he, ?_⟩
  calc
    _ ≤ ∫ w : W, (∫ s, g w s ∂m) ∂μ :=
      integral_mono he hi.integral_prod_left (fun w => offset_error (X w) x t)
    _ = ∫ s, (∫ w, g w s ∂μ) ∂m := integral_integral_swap hi
    _ ≤ ∫ _s, (K : ℝ) * (spread d ν t + B * t) ∂m := by
      apply integral_mono_ae hi.integral_prod_right (integrable_const _)
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
      have hs' : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hB : 0 ≤ B := (norm_nonneg _).trans (hb x)
      have hgi : Integrable (fun w : W => g w s) μ :=
        Integrable.of_bound ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
          _ (ae_of_all _ fun w => hg w s)
      calc
        _ ≤ ∫ w : W, (K : ℝ) * ‖X w s.toNNReal - x‖ ∂μ :=
          integral_mono hgi ((displacement H hb x s.toNNReal).1.const_mul _) (fun w => hk.norm_sub_le _ _)
        _ = (K : ℝ) * (∫ w : W, ‖X w s.toNNReal - x‖ ∂μ) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((displacement H hb x s.toNNReal).2.trans
            (add_le_add (spread_mono d ν hs') (mul_le_mul_of_nonneg_left
              (NNReal.coe_le_coe.mpr hs') hB))) K.coe_nonneg
    _ = _ := by
      change (∫ _s in Ioc (0 : ℝ) (t : ℝ), (K : ℝ) * (spread d ν t + B * t)) = _
      rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def,
        Real.volume_real_Ioc, sub_zero, max_eq_left t.coe_nonneg, smul_eq_mul]
      ring

/-- The expected drift contribution is its left-endpoint linear term plus
a uniform error controlled by the absolute first moment of the noise. -/
theorem drift_mean_step (H : Solution h ν L X) (f : Test) {B M : ℝ}
    (hb : ∀ y, ‖drift h y‖ ≤ B) (hm : ∀ y, ‖fderiv ℝ f y‖ ≤ M)
    {K J : ℝ≥0} (hk : LipschitzWith K (drift h)) (hj : LipschitzWith J (fderiv ℝ f))
    (x : Vec d) (t : ℝ≥0) :
    ‖(∫ w : W, f (X w t) ∂(Brown.brownianPathLaw ν x).toMeasure) -
      (∫ w : W, f (w t) ∂(Brown.brownianPathLaw ν x).toMeasure) -
      (t : ℝ) * fderiv ℝ f x (drift h x)‖ ≤
      ((J : ℝ) * B + M * K) * t * (spread d ν t + B * t) := by
  let μ := (Brown.brownianPathLaw ν x).toMeasure
  let a (w : W) := offset h (X w) t
  let R (w : W) := f (X w t) - f (w t) - (t : ℝ) * fderiv ℝ f x (drift h x)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb x)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm x)
  obtain ⟨C, hC⟩ := f.contDiff.continuous.bounded_above_of_compact_support f.hasCompactSupport
  have hI : Integrable (fun w : W => f (X w t)) μ :=
    Integrable.of_bound (f.contDiff.continuous.measurable.comp
      ((ContinuousPath.continuous_eval t).measurable.comp H.meas)).aestronglyMeasurable C
      (ae_of_all _ fun w => hC _)
  have hI' : Integrable (fun w : W => f (w t)) μ :=
    Integrable.of_bound (f.contDiff.continuous.measurable.comp
      (ContinuousPath.continuous_eval t).measurable).aestronglyMeasurable C (ae_of_all _ fun w => hC _)
  have hO := offset_mean_error H hb hk x t
  have hpt (w : W) : ‖R w‖ ≤
      (J : ℝ) * B * (t : ℝ) * (‖w t - x‖ + B * t) +
        M * ‖a w - (t : ℝ) • drift h x‖ := by
    have ha : ‖a w‖ ≤ B * t := offset_bound hb (X w) t
    have hsplit : R w =
        (f (w t + a w) - f (w t) - fderiv ℝ f x (a w)) +
          fderiv ℝ f x (a w - (t : ℝ) • drift h x) := by
      dsimp [R, a]
      rw [H.eqn w t, map_sub, map_smul, smul_eq_mul]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (shift_error f hj x (w t) (a w)).trans ?_
      calc
        _ ≤ (J : ℝ) * (‖w t - x‖ + B * t) * (B * t) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) ha) J.coe_nonneg) ha
            (norm_nonneg _) (mul_nonneg J.coe_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hB t.coe_nonneg)))
        _ = _ := by ring
    · exact ((fderiv ℝ f x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hm x) (norm_nonneg _))
  have hN := (noise_moment ν x t).1.add (integrable_const (μ := μ) (B * (t : ℝ)))
  have hbound := norm_integral_le_of_norm_le
    ((hN.const_mul ((J : ℝ) * B * (t : ℝ))).add (hO.1.const_mul M)) (ae_of_all _ hpt)
  change ‖∫ w, R w ∂μ‖ ≤ _ at hbound
  have he : (∫ w, R w ∂μ) =
      (∫ w : W, f (X w t) ∂μ) - (∫ w : W, f (w t) ∂μ) -
        (t : ℝ) * fderiv ℝ f x (drift h x) := by
    dsimp only [R]
    have hfirst := integral_sub hI hI'
    have hsecond := integral_sub (hI.sub hI') (integrable_const (μ := μ)
      ((t : ℝ) * fderiv ℝ f x (drift h x)))
    simp only [Pi.sub_apply] at hsecond
    rw [hsecond, hfirst, integral_const, probReal_univ, one_smul]
  rw [← he]
  refine hbound.trans ?_
  have hadd := integral_add (hN.const_mul ((J : ℝ) * B * (t : ℝ))) (hO.1.const_mul M)
  simp only [Pi.add_apply] at hadd ⊢
  rw [hadd, integral_const_mul, integral_const_mul,
    integral_add (noise_moment ν x t).1 (integrable_const _),
    (noise_moment ν x t).2, integral_const, probReal_univ, one_smul]
  calc
    _ ≤ (J : ℝ) * B * (t : ℝ) * (spread d ν t + B * t) +
        M * ((K : ℝ) * t * (spread d ν t + B * t)) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hO.2 hM)
    _ = _ := by ring

end

end SpontaneousStochasticity.Deductions.Dynkin
