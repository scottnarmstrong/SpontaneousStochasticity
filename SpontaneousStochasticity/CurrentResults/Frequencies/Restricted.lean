module

public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WholeL2
import SpontaneousStochasticity.CurrentResults.Frequencies.RealTest
import SpontaneousStochasticity.CurrentResults.Frequencies.Weights

/-! # Restricted duality on a bounded frequency band -/

public section

namespace SpontaneousStochasticity.CurrentResults.Frequencies

open Homogenization MeasureTheory FourierTransform Yaglom

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "H" => Lp ℂ 2 (volume : Measure E)

private theorem multiplier_test (u : H) (m : E → ℝ) (hm : Measurable m)
    (hpos : ∀ x, 0 ≤ m x) {r : ℝ} (hr : 0 < r) (hrm : ∀ x, r * m x ≤ 2) :
    ∃ w : H, (∀ᵐ x ∂(volume : Measure E), 𝓕 w x = Complex.ofReal (m x) * 𝓕 u x) ∧
      Integrable (fun x : E => m x * ‖𝓕 u x‖ ^ 2) ∧
      (∫ x : E, m x * ‖𝓕 u x‖ ^ 2) = inner ℝ w u := by
  let W := fun x : E => Complex.ofReal (m x) * 𝓕 u x
  have hW : MemLp W 2 volume := by
    refine (Lp.memLp (𝓕 u)).of_le_mul (c := 2 / r)
      ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) ?_
    filter_upwards with x
    change ‖Complex.ofReal (m x) * 𝓕 u x‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos x)]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hr).mpr (hrm x)) (norm_nonneg _)
  let w : H := 𝓕⁻ (hW.toLp W)
  have hw : ∀ᵐ x ∂(volume : Measure E), 𝓕 w x = Complex.ofReal (m x) * 𝓕 u x := by
    unfold w
    rw [fourier_fourierInv_eq]
    exact hW.coeFn_toLp
  have he : (fun x : E => inner ℝ (𝓕 w x) (𝓕 u x)) =ᵐ[volume]
      (fun x : E => m x * ‖𝓕 u x‖ ^ 2) := by
    filter_upwards [hw] with x hx
    rw [hx, ← Complex.real_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]
  refine ⟨w, hw, (L2.integrable_inner (𝕜 := ℝ) (𝓕 w) (𝓕 u)).congr he, ?_⟩
  have hsub : 𝓕 (w - u) = 𝓕 w - 𝓕 u := map_sub (Lp.fourierTransformₗᵢ E ℂ) w u
  rw [← integral_congr_ae he, ← L2.inner_def]
  simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    ← hsub, Lp.norm_fourier_eq]

private theorem multiplier_norm (u w : H) (m : E → ℝ) (hpos : ∀ x, 0 ≤ m x)
    {r : ℝ} (hrm : ∀ x, r * m x ≤ 2)
    (hw : ∀ᵐ x ∂(volume : Measure E), 𝓕 w x = Complex.ofReal (m x) * 𝓕 u x)
    (hi : Integrable (fun x : E => m x * ‖𝓕 u x‖ ^ 2)) :
    r * ‖w‖ ^ 2 ≤ 2 * ∫ x : E, m x * ‖𝓕 u x‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq w, ← real_inner_self_eq_norm_sq, L2.inner_def,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) (𝓕 w) (𝓕 w)).const_mul r)
    (hi.const_mul 2)
  filter_upwards [hw] with x hx
  rw [real_inner_self_eq_norm_sq, hx, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hpos x), mul_pow, sq (m x), mul_assoc (m x) (m x) (‖𝓕 u x‖ ^ 2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hrm x) (mul_nonneg (hpos x) (sq_nonneg _))

/-- Lemma 10.7. Test the dual inequality with the inverse transform of
the weighted low frequencies. The pairing is exactly their squared norm. -/
theorem restricted_duality {u : H} {f : Vec d → ℝ} {C t r : ℝ}
    (hu : ∀ᵐ x ∂(volume : Measure E), u x = Complex.ofReal (f (WithLp.ofLp x)))
    (hC : 0 ≤ C) (hr : 0 < r)
    (hdual : ∀ (g : WholeL2 d) (A : ℝ), HasSobolevNormLE (-t) (⇑g) A →
      (∫ x, g x * f x) ^ 2 ≤ C * (A ^ 2 + r * ‖g‖ ^ 2))
    (m : E → ℝ) (hm : Measurable m) (heven : ∀ x, m (-x) = m x)
    (hpos : ∀ x, 0 ≤ m x) (hrm : ∀ x, r * m x ≤ 2)
    (htm : ∀ x, m x ≤ (1 + ‖x‖ ^ 2) ^ t) :
    Integrable (fun x : E => m x * ‖𝓕 u x‖ ^ 2) ∧
      (∫ x : E, m x * ‖𝓕 u x‖ ^ 2) ≤ 3 * C := by
  obtain ⟨w, hw, hi, he⟩ := multiplier_test u m hm hpos hr hrm
  obtain ⟨g, hg, hn, hp⟩ := exists_real_test hu m heven hw
  let B := ∫ x : E, m x * ‖𝓕 u x‖ ^ 2
  have hB : 0 ≤ B := integral_nonneg fun x => mul_nonneg (hpos _) (sq_nonneg _)
  have hneg : HasSobolevNormLE (-t) (⇑g) (Real.sqrt B) := by
    refine sobolev_of_majorant hg hi ?_ (Real.sqrt_nonneg _) (Real.sq_sqrt hB).symm.le
    filter_upwards [hw] with x hx
    have ha : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos x), mul_pow,
      Real.rpow_neg ha.le, inv_mul_le_iff₀ (by positivity), sq (m x), mul_assoc]
    exact mul_le_mul_of_nonneg_right (htm x) (mul_nonneg (hpos _) (sq_nonneg _))
  have h := hdual g _ hneg
  rw [hp, ← he, hn, Real.sq_sqrt hB] at h
  have hw' : r * ‖w‖ ^ 2 ≤ 2 * B := multiplier_norm u w m hpos hrm hw hi
  refine ⟨hi, ?_⟩
  change B ≤ 3 * C
  rcases hB.eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  apply le_of_mul_le_mul_right _ hz
  calc
    B * B = B ^ 2 := (sq _).symm
    _ ≤ C * (B + r * ‖w‖ ^ 2) := h
    _ ≤ C * (B + 2 * B) := mul_le_mul_of_nonneg_left (by gcongr) hC
    _ = _ := by ring

end SpontaneousStochasticity.CurrentResults.Frequencies
