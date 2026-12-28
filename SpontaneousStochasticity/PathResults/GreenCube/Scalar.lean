module

public import SpontaneousStochasticity.PathResults.Interfaces.Cubes
import SpontaneousStochasticity.PathResults.GreenCube.Barrier
import SpontaneousStochasticity.Brown.Forcing

/-! # Real scalar loads and changes of reference diffusivity -/

public section

namespace SpontaneousStochasticity.PathResults.GreenCube

open Homogenization MeasureTheory DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open scoped ENNReal

variable {d : ℕ}

private theorem rescale_reference {Q : Set (Vec d)} {f : Vec d → ℝ} {a σ : ℝ}
    (hσ : 0 < σ) (v : H10Function Q)
    (hv : IsScalarForcedWeakSolution (fun _ => a • (1 : Mat d)) Q f v.toH1Function) :
    IsScalarForcedWeakSolution (fun _ => σ • (1 : Mat d)) Q f
      ((a / σ) • v).toH1Function := by
  refine ⟨hv.1, fun φ => ?_⟩
  rw [← hv.2 φ]
  have he (x : Vec d) : ((a / σ) • v).toH1Function.grad x =
      (a / σ) • v.toH1Function.grad x := rfl
  simp only [he, smul_matVecMul, matVecMul_one, smul_smul, mul_div_cancel₀ _ hσ.ne']

private theorem load_cost {C E σ K L : ℝ} {m : ℤ}
    (hC : 0 < C) (hE : 0 ≤ E) (hσ : 0 < σ) (hL : L ≤ 1)
    (hK : (3 : ℝ) ^ ((m : ℝ) / 2) * K ≤ C * 3 ^ m * L) :
    E * σ⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2) * K ≤ C * E * (3 ^ m) ^ 2 / σ := by
  have he : (3 : ℝ) ^ (3 * (m : ℝ) / 2) = 3 ^ m * (3 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [show 3 * (m : ℝ) / 2 = (m : ℝ) + m / 2 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_intCast]
  rw [he]
  calc
    _ = E * σ⁻¹ * 3 ^ m * ((3 : ℝ) ^ ((m : ℝ) / 2) * K) := by ring
    _ ≤ E * σ⁻¹ * 3 ^ m * (C * 3 ^ m * L) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ ≤ E * σ⁻¹ * 3 ^ m * (C * 3 ^ m * 1) := by gcongr
    _ = _ := by ring

private theorem reference_error {a σ u v r W : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hu : |u - a / σ * v| ≤ W * r ^ 2 / σ)
    (hv : |a * v| ≤ r ^ 2 / 8) :
    |u - v| ≤ (W + |a - σ| / a / 2) * r ^ 2 / σ := by
  calc
    _ = |(u - a / σ * v) + (a - σ) / a / σ * (a * v)| := by
      congr 1
      field_simp
      ring
    _ ≤ |u - a / σ * v| + |(a - σ) / a / σ * (a * v)| := abs_add_le _ _
    _ ≤ W * r ^ 2 / σ + |a - σ| / a / σ * (r ^ 2 / 2) := by
      rw [abs_mul, abs_div, abs_div, abs_of_pos ha, abs_of_pos hσ]
      exact add_le_add hu (mul_le_mul_of_nonneg_left
        (hv.trans (by linarith [sq_nonneg r])) (by positivity))
    _ = _ := by ring

private theorem ae_abs_le {Q : Set (Vec d)} {u v : H10Function Q} {B : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm (fun x => u.toH1Function.toFun x - v.toH1Function.toFun x)
      ∞ (volume.restrict Q) ≤ ENNReal.ofReal B) :
    ∀ᵐ x ∂volume.restrict Q, |u.toH1Function.toFun x - v.toH1Function.toFun x| ≤ B := by
  have hm : AEStronglyMeasurable (fun x => u.toH1Function.toFun x - v.toH1Function.toFun x)
      (volume.restrict Q) := u.toH1Function.memL2.aestronglyMeasurable.sub
    v.toH1Function.memL2.aestronglyMeasurable
  rw [eLpNorm_exponent_top hm] at h
  filter_upwards [ae_le_eLpNormEssSup (f := fun x => u.toH1Function.toFun x -
    v.toH1Function.toFun x) (μ := volume.restrict Q)] with x hx
  rw [Real.enorm_eq_ofReal_abs] at hx
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp (hx.trans h)

/-- The divergence lift and the slab estimate control every real component of a
Green difference. Half the reference error suffices for each component. -/
theorem scalar_comparison (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (m : ℤ) (ν σ a E : ℝ) (k : CoeffField d),
      0 < σ → 0 < a → 0 ≤ E →
      let Q := openCube z ((3 : ℝ) ^ m)
      loadComparison Q ν σ (E * σ⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2)) k →
      ∀ f u v : Vec d → ℝ, MemLp f ∞ (volume.restrict Q) →
        (∀ᵐ x ∂volume.restrict Q, |f x| ≤ 1) →
        represents Q ν 0 k f u → represents Q a 0 0 f v →
        ∀ᵐ x ∂volume.restrict Q,
          |u x - v x| ≤ (C * E + |a - σ| / a / 2) * ((3 : ℝ) ^ m) ^ 2 / σ := by
  obtain ⟨C, hC, hNewton⟩ := Brown.brownian_newton_divergence d hd
  refine ⟨C, hC, ?_⟩
  intro z m ν σ a E k hσ ha hE Q hc f u v hf hb hu hv
  obtain ⟨_, _, U, hU, hw⟩ := hu
  obtain ⟨_, _, V, hV, ht⟩ := hv
  simp only [zero_mul, sub_zero] at hw
  simp only [zero_mul, sub_zero, Pi.zero_apply, add_zero] at ht
  have hL : lpNorm f ∞ (volume.restrict Q) ≤ 1 := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (eLpNormEssSup_le_of_ae_bound (by simpa only [Real.norm_eq_abs] using hb))
  obtain ⟨g, K, hK, hsize, hHolder, hdiv⟩ := hNewton z m f hf
  have hweak {b : CoeffField d} {w : H1Function Q}
      (h : IsScalarForcedWeakSolution b Q f w) : IsDivFormWeakSolutionOn b Q w g :=
    isDivFormWeakSolutionOn_def.2 fun φ => (h.2 φ).trans (by rw [hdiv φ, neg_neg])
  have he := hc g K hK hHolder U ((a / σ) • V) (hweak hw)
    (hweak (rescale_reference hσ V ht))
  have hdiff := ae_abs_le (u := U) (v := (a / σ) • V)
    (B := C * E * ((3 : ℝ) ^ m) ^ 2 / σ) (by positivity)
    (he.trans (ENNReal.ofReal_le_ofReal (load_cost hC hE hσ hL hsize)))
  filter_upwards [hdiff, poisson_bound hd V ht hb, hU, hV] with x hx hy hux hvx
  rw [← hux, ← hvx]
  exact reference_error ha hσ hx hy

end SpontaneousStochasticity.PathResults.GreenCube
