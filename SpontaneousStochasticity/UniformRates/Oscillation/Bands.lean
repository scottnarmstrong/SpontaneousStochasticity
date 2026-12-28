module

public import SpontaneousStochasticity.UniformRates.Oscillation.Sobolev
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.Truncation.Basic
import Homogenization.Sobolev.Foundations.DifferenceQuotient
import Homogenization.PDE.DirichletRHS
import Mathlib.Algebra.Order.Chebyshev

/-! # Energy and volume of a band between two levels -/

public section

namespace SpontaneousStochasticity.UniformRates.Oscillation

open Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- Volume above a strict level on a concentric cube. -/
@[expose] noncomputable def mass (x : Vec d) (r : ℝ) (w : Vec d → ℝ) (t : ℝ) :=
  volume.real (openCube x r ∩ {y | t < w y})

theorem cube_meas (x : Vec d) (r : ℝ) : MeasurableSet (openCube x r) :=
  (cube_domain x r).isOpen.measurableSet

theorem cube_fin (x : Vec d) (r : ℝ) : volume (openCube x r) ≠ ∞ := by
  have := (cube_domain x r).isFiniteMeasure_restrict_volume
  simpa only [Measure.restrict_apply_univ] using
    (measure_lt_top (volume.restrict (openCube x r)) univ).ne

theorem cube_vol (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume.real (openCube x r) = r ^ d := by
  rw [measureReal_def, Classical.volume_openCube_side x hr, ENNReal.toReal_ofReal (by positivity)]

theorem nested (x : Vec d) {r R : ℝ} (h : r ≤ R) : openCube x r ⊆ openCube x R := by
  intro y hy
  refine mem_univ_pi.mpr fun i => ?_
  have hi := mem_univ_pi.mp hy i
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

theorem mass_mono (x : Vec d) (w : Vec d → ℝ) {r R t s : ℝ}
    (hr : r ≤ R) (ht : t ≤ s) : mass x r w s ≤ mass x R w t :=
  measureReal_mono (inter_subset_inter (nested x hr) (fun _ hy => ht.trans_lt hy))
    (measure_ne_top_of_subset inter_subset_left (cube_fin x R))

theorem mass_le (x : Vec d) {r : ℝ} (hr : 0 < r) (w : Vec d → ℝ) (t : ℝ) :
    mass x r w t ≤ r ^ d :=
  (measureReal_mono inter_subset_left (cube_fin x r)).trans_eq (cube_vol x hr)

theorem low_mass (x : Vec d) {r : ℝ} (hr : 0 < r) {w : Vec d → ℝ} (hw : Measurable w)
    (t : ℝ) : volume.real (openCube x r \ {y | t < w y}) = r ^ d - mass x r w t := by
  rw [eq_sub_iff_add_eq, mass, measureReal_sdiff_add_inter
    (measurableSet_lt measurable_const hw) (cube_fin x r), cube_vol x hr]

private theorem downgrade {S : Set (Vec d)} (hS : volume S ≠ ∞)
    (p : FiniteLpExponent) (hp : p.exponent ≤ 2)
    (he : (1 / p.exponent.toReal - 1 / 2) * 2 = (d : ℝ)⁻¹)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict S)) :
    (eLpNorm f p.exponent (volume.restrict S)).toReal ^ 2 ≤
      (∫ y in S, f y ^ 2) * (volume S).toReal ^ (d : ℝ)⁻¹ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] at h
  have hpos : 0 ≤ 1 / p.exponent.toReal - 1 / 2 := by
    linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) d)]
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne
    (ENNReal.rpow_ne_top_of_nonneg hpos hS)) h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hh
  rw [← he, Real.rpow_mul (by positivity), Real.rpow_two,
    ← toReal_eLpNorm_two_sq_eq_integral_sq hf, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hh 2

private theorem gradient_bound {U S E : Set (Vec d)}
    (hU : volume U ≠ ∞) (hS : MeasurableSet S) (hSE : S ⊆ E) (hEU : E ⊆ U)
    (p : FiniteLpExponent) (hp : p.exponent ≤ 2)
    (he : (1 / p.exponent.toReal - 1 / 2) * 2 = (d : ℝ)⁻¹)
    (u v : H1Function U) (hv : v.grad =ᵐ[volume.restrict U] S.indicator u.grad) :
    (∑ i : Fin d, (eLpNorm (fun y => v.grad y i) p.exponent (volume.restrict U)).toReal) ^ 2 ≤
    (d : ℝ) ^ 2 * ((∫ y in E, vecNormSq (u.grad y)) * volume.real S ^ (d : ℝ)⁻¹) := by
  have hSU := hSE.trans hEU
  have single (i : Fin d) :
      (eLpNorm (fun y => v.grad y i) p.exponent (volume.restrict U)).toReal ^ 2 ≤
        (∫ y in E, vecNormSq (u.grad y)) * volume.real S ^ (d : ℝ)⁻¹ := by
    have hc : (fun y => v.grad y i) =ᵐ[volume.restrict U] S.indicator (fun y => u.grad y i) := by
      filter_upwards [hv] with y hy
      simp only [hy, indicator]
      split <;> rfl
    rw [eLpNorm_congr_ae hc, eLpNorm_indicator_eq_eLpNorm_restrict hS,
      Measure.restrict_restrict_of_subset hSU]
    have hi := (u.gradMemL2 i).mono_measure (Measure.restrict_mono hSU le_rfl)
    refine (downgrade (measure_ne_top_of_subset hSU hU) p hp he hi).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hu := integrableOn_vecNormSq_h1Grad u
    exact (integral_mono hi.integrable_sq (hu.mono_set hSU)
      (fun y => sq_apply_le_vecNormSq (u.grad y) i)).trans
        (setIntegral_mono_set (hu.mono_set hEU)
          (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _) hSE.eventuallyLE)
  refine (sq_sum_le_card_mul_sum_sq ..).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => single i)
    (by positivity)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, sq, mul_assoc]

private theorem cut_band {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (u : H1Function U) {t s : ℝ} (ht : t < s) :
    ∃ v : H1Function U,
      (∀ y, u.toFun y ≤ t → v.toFun y = 0) ∧
      (∀ y, s < u.toFun y → v.toFun y = s - t) ∧
      v.grad =ᵐ[volume.restrict U]
        ((U ∩ {y | t < u.toFun y}) \ (U ∩ {y | s < u.toFun y})).indicator u.grad := by
  obtain ⟨a,ha,ga⟩ := exists_h1_max_sub_const hU u t
  obtain ⟨b,hb,gb⟩ := exists_h1_max_sub_const hU u s
  refine ⟨a - b, ?_, ?_, ?_⟩
  · intro y hy
    simp only [H1Function.sub_toFun, ha, hb, max_eq_right (sub_nonpos.mpr hy),
      max_eq_right (sub_nonpos.mpr (hy.trans ht.le)), sub_self]
  · intro y hy
    simp only [H1Function.sub_toFun, ha, hb, max_eq_left (sub_nonneg.mpr hy.le),
      max_eq_left (sub_nonneg.mpr (ht.trans hy).le)]
    ring
  · filter_upwards [ga,gb,ae_restrict_mem hU.isOpen.measurableSet] with y hy hz h
    rw [H1Function.sub_grad]
    by_cases hys : s < u.toFun y
    · simp [hy, hz, indicator, h, hys, ht.trans hys]
    · simp [hy, hz, indicator, h, hys]

private theorem root_pow {x : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (k : ℕ) :
    (x ^ d) ^ ((k : ℝ) / d) = x ^ k := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_div_cancel₀ _ hd'.ne',
    Real.rpow_natCast]

/-- If both tails contain a cube's worth of volume, the gap between
levels is controlled by the energy and the width in volume of the band. -/
theorem band_estimate (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (r : ℝ), 0 < r →
      ∀ u : H1Function (openCube x r), Measurable u.toFun →
      ∀ t s b l : ℝ, t < s → 0 ≤ b → 0 ≤ l →
        b ^ d ≤ r ^ d - mass x r u.toFun t →
        b ^ d ≤ mass x r u.toFun s →
        mass x r u.toFun t - mass x r u.toFun s ≤ l ^ d →
        (s - t) ^ 2 * b ^ (d - 1) ≤ C * l *
          ∫ y in openCube x r ∩ {y | t < u.toFun y}, vecNormSq (u.grad y) := by
  have hd0 : 0 < d := by omega
  obtain ⟨p,hp,he,C,hC,h⟩ := centered_sobolev hd
  refine ⟨4 * C ^ 2 * d ^ 2, by positivity, fun x r hr u hu t s b l ht hb hl hlow hhigh hband => ?_⟩
  let U := openCube x r
  let E (a : ℝ) := U ∩ {y | a < u.toFun y}
  have hm (a) : MeasurableSet (E a) :=
    (cube_meas x r).inter (measurableSet_lt measurable_const hu)
  have hsub : E s ⊆ E t := inter_subset_inter_right _ (fun _ hy => ht.trans hy)
  obtain ⟨v,hv0,hv1,hvg⟩ := cut_band (cube_domain x r) u ht
  obtain ⟨m,hmv⟩ := h x r hr v
  obtain ⟨T,hT,hTU,hbT,hT'⟩ : ∃ T : Set (Vec d), MeasurableSet T ∧ T ⊆ U ∧
      b ^ d ≤ volume.real T ∧ ∀ y ∈ T, (s-t)/2 ≤ |v.toFun y - m| := by
    rcases le_total m ((s-t)/2) with hle|hle
    · refine ⟨E s, hm s, inter_subset_left, hhigh, fun y hy => ?_⟩
      rw [hv1 y hy.2]
      exact le_trans (by linarith : (s-t)/2 ≤ s-t-m) (le_abs_self _)
    · refine ⟨U \ {y | t < u.toFun y}, (cube_meas x r).diff
        (measurableSet_lt measurable_const hu), sdiff_subset, ?_, fun y hy => ?_⟩
      · rwa [show U = openCube x r from rfl, low_mass x hr hu]
      · rw [hv0 y (le_of_not_gt hy.2), zero_sub, abs_neg]
        exact hle.trans (le_abs_self _)
  have h1 := hmv T hT hTU _ (by linarith : 0 ≤ (s-t)/2) hT'
  have h2 := gradient_bound (cube_fin x r) ((hm t).diff (hm s)) sdiff_subset
    inter_subset_left p hp he u v hvg
  have h3 : b ^ (d-1) ≤ volume.real T ^ (((d - 1 : ℕ) : ℝ) / d) := by
    rw [← root_pow hb hd0 (d-1)]
    exact Real.rpow_le_rpow (by positivity) hbT (by positivity)
  have h4 : volume.real (E t \ E s) ^ (d : ℝ)⁻¹ ≤ l := by
    have hvol : volume.real (E t \ E s) ≤ l ^ d := by
      rwa [measureReal_sdiff hsub (hm s)
        (measure_ne_top_of_subset inter_subset_left (cube_fin x r))]
    refine (Real.rpow_le_rpow measureReal_nonneg hvol (by positivity : 0 ≤ (d : ℝ)⁻¹)).trans_eq ?_
    simpa using root_pow hl hd0 1
  let I := ∫ y in E t, vecNormSq (u.grad y)
  have hI : 0 ≤ I := integral_nonneg fun _ => vecNormSq_nonneg _
  rw [mul_pow] at h1
  have h5 := (mul_le_mul_of_nonneg_left h3 (sq_nonneg ((s-t)/2))).trans h1
  have h6 := h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hI)
    (sq_nonneg (d : ℝ)))
  exact (show (s-t)^2 * b^(d-1) = 4 * (((s-t)/2)^2 * b^(d-1)) by ring).trans_le
    ((mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h6 (sq_nonneg C)))
      (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))

end SpontaneousStochasticity.UniformRates.Oscillation
