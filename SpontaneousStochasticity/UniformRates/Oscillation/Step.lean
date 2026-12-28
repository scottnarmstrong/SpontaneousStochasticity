module

public import SpontaneousStochasticity.UniformRates.Oscillation.Bands
import Homogenization.Sobolev.H1.Algebra.H1Function

/-! # A two-level estimate for each sign of the solution -/

public section

namespace SpontaneousStochasticity.UniformRates.Oscillation

open Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

theorem mass_congr {x : Vec d} {r : ℝ} {w f : Vec d → ℝ}
    (h : w =ᵐ[volume.restrict (openCube x r)] f) (t : ℝ) :
    mass x r w t = mass x r f t := by
  apply measureReal_congr
  rw [Filter.EventuallyEq, ae_restrict_iff' (cube_meas x r)] at h
  filter_upwards [h] with y hy
  by_cases hm : y ∈ openCube x r
  · simp [hm, hy hm]
  · simp [hm]

private theorem truncated_integral (x : Vec d) (R : ℝ) {f : Vec d → ℝ} (hf : Measurable f)
    {t D : ℝ} (hD : 0 ≤ D)
    (hu : ∀ᵐ y ∂volume.restrict (openCube x R), f y ≤ t + D) :
    (∫ y in openCube x R, max (f y - t) 0 ^ 2) ≤ D ^ 2 * mass x R f t := by
  have := (cube_domain x R).isFiniteMeasure_restrict_volume
  have hm : MeasurableSet {y | t < f y} := measurableSet_lt measurable_const hf
  have hi := (integrable_const (μ := volume.restrict (openCube x R)) (D ^ 2)).indicator hm
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
    ?_).trans_eq ?_
  · filter_upwards [hu] with y hy
    by_cases h : t < f y
    · rw [indicator_of_mem (show y ∈ {y | t < f y} from h)]
      exact pow_le_pow_left₀ (le_max_right ..) (max_le (by linarith) hD) 2
    · rw [indicator_of_notMem (show y ∉ {y | t < f y} from h), max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
      norm_num
  · rw [setIntegral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm]
    rfl

private theorem scale_energy {C A h D I J M : ℝ} (hC : 0 < C) (hA : 0 ≤ A)
    (hh : 0 < h) (hm : 0 ≤ M) (ha : h * A ≤ D)
    (hi : I ≤ C * (h⁻¹ ^ 2 * J + A ^ 2 * M)) (hj : J ≤ D ^ 2 * M) :
    h ^ 2 * I ≤ 2 * C * D ^ 2 * M := by
  calc
    _ ≤ h ^ 2 * (C * (h⁻¹ ^ 2 * J + A ^ 2 * M)) :=
      mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    _ = C * (J + (h * A)^2 * M) := by field_simp
    _ ≤ C * (D ^ 2 * M + D ^ 2 * M) := by gcongr
    _ = _ := by ring

/-- The two signs are encoded by reflection about zero. -/
@[expose] def signed (b : Bool) (w : Vec d → ℝ) (y : Vec d) : ℝ :=
  if b then -w y else w y

private theorem signed_restrict {x : Vec d} {r R : ℝ} (hr : r ≤ R)
    (v : H1Function (openCube x R)) (b : Bool) :
    ∃ u : H1Function (openCube x r), u.toFun = signed b v.toFun ∧
      ∀ y, vecNormSq (u.grad y) = vecNormSq (v.grad y) := by
  let u := v.restrict (cube_domain x r).isOpen (nested x hr)
  cases b
  · exact ⟨u,rfl,fun _ => rfl⟩
  · refine ⟨-u, ?_, ?_⟩
    · rw [H1Function.neg_toFun]; rfl
    · intro y
      rw [H1Function.neg_grad]
      change vecNormSq (-v.grad y) = _
      simp [vecNormSq, vecDot]

theorem signed_meas (b : Bool) {w : Vec d → ℝ} (hw : Measurable w) :
    Measurable (signed b w) := by
  cases b
  · exact hw
  · exact hw.neg

/-- Combining the energy bound with the band estimate cancels the inverse
square loss in the distance between the sides of the nested cubes. -/
theorem level_step (hd : 2 ≤ d) {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : Vec d) (w : Vec d → ℝ) (R S : ℝ), 0 < S → S < R →
    ∀ (v : H1Function (openCube x R)) (b : Bool), Measurable v.toFun →
      signed b v.toFun =ᵐ[volume.restrict (openCube x R)] w →
    ∀ t s D A B L : ℝ, t < s → 0 ≤ A → (R - S) * A ≤ D → 0 ≤ B → 0 ≤ L →
      (∀ᵐ y ∂volume.restrict (openCube x R), w y ≤ t + D) →
      (∫ y in openCube x S ∩ {y | t < signed b v.toFun y}, vecNormSq (v.grad y)) ≤
        C * ((R - S)⁻¹ ^ 2 * (∫ y in openCube x R, max (signed b v.toFun y - t) 0 ^ 2) +
          A ^ 2 * mass x R (signed b v.toFun) t) →
      B ^ d ≤ S ^ d - mass x S w t → B ^ d ≤ mass x S w s →
      mass x S w t - mass x S w s ≤ L ^ d →
      (s - t)^2 * (R - S)^2 * B^(d-1) ≤ K * L * D^2 * mass x R w t := by
  obtain ⟨P,hP,hband⟩ := band_estimate hd
  refine ⟨P * (2*C), by positivity,
    fun x w R S hS hR v b hv he t s D A B L ht hA hD hB hL hu hi hlo hhi hl => ?_⟩
  have hh := sub_pos.mpr hR
  have hm := signed_meas b hv
  have hj := truncated_integral x R hm ((mul_nonneg hh.le hA).trans hD)
    (t := t) (by filter_upwards [he,hu] with y hy hz; rwa [hy])
  have hI := scale_energy hC hA hh (show 0 ≤ mass x R (signed b v.toFun) t from
    measureReal_nonneg) hD hi hj
  rw [mass_congr he] at hI
  obtain ⟨u,huf,hug⟩ := signed_restrict hR.le v b
  have hsmall := ae_restrict_of_ae_restrict_of_subset (nested x hR.le) he
  have h := hband x S hS u (by rwa [huf]) t s B L ht hB hL
  simp only [huf, hug, mass_congr hsmall] at h
  specialize h hlo hhi hl
  calc
    _ = (R-S)^2 * ((s-t)^2 * B^(d-1)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
      ((by ring : _ = P * L * ((R-S)^2 *
        ∫ y in openCube x S ∩ {y | t < signed b v.toFun y}, vecNormSq (v.grad y))).trans_le
      ((mul_le_mul_of_nonneg_left hI (mul_nonneg hP.le hL)).trans_eq (by ring)))

end SpontaneousStochasticity.UniformRates.Oscillation
