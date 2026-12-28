module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Simple functions for scalar three-lines interpolation

Ported from IsotropicDrift@d432fc42e448244dbb5143eb474c716d49c50ddc: lean/IsotropicDrift/Proofs/GraphNodesB/l_rough_thorin.lean
The vector-specific expansion is specialized to complex scalars and proved for an arbitrary measure and linear operator.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Set Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Hölder's inequality for the bilinear pairing. -/
theorem riesz_norm_integral_mul_le {f g : X → ℂ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal q) μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤
      (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) * (∫ x, ‖g x‖ ^ q ∂μ) ^ (1 / q) := by
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun x => norm_nonneg (f x))
    (Eventually.of_forall fun x => norm_nonneg (g x)) hf.norm hg.norm
  exact (norm_integral_le_integral_norm _).trans (by simpa only [norm_mul] using h1)

/-- The analytic family `a ↦ |a|^w a/|a|`. -/
noncomputable def rieszPow (w : ℂ) (a : ℂ) : ℂ :=
  ((‖a‖ : ℂ) ^ w * (‖a‖ : ℂ)⁻¹) • a

theorem rieszPow_zero (w : ℂ) : rieszPow w 0 = 0 :=
  smul_zero _

theorem norm_rieszPow {w : ℂ} (hw : w.re ≠ 0) (a : ℂ) :
    ‖rieszPow w a‖ = ‖a‖ ^ w.re := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [rieszPow_zero, norm_zero, Real.zero_rpow hw]
  have h0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  unfold rieszPow
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos h0, Complex.norm_real,
    norm_norm, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]

theorem rieszPow_one (a : ℂ) : rieszPow 1 a = a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact rieszPow_zero _
  have h0 : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr ha).ne'
  unfold rieszPow
  rw [Complex.cpow_one, mul_inv_cancel₀ h0, one_smul]

theorem riesz_simple_memLp_map {H : SimpleFunc X ℂ}
    (hH : MemLp H 2 μ) (g : ℂ → ℂ) (hg : g 0 = 0)
    {p : ℝ≥0∞} : MemLp (H.map g) p μ := by
  have h := (SimpleFunc.memLp_iff_finMeasSupp two_ne_zero ENNReal.ofNat_ne_top).mp hH
  have h' : (H.map g).FinMeasSupp μ := h.map hg
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr (H.map g).aestronglyMeasurable
  rcases eq_or_ne p ⊤ with rfl | hpt
  · exact (H.map g).memLp_top μ
  exact (SimpleFunc.memLp_iff_finMeasSupp hp0 hpt).mpr h'

theorem riesz_simple_memLp {H : SimpleFunc X ℂ}
    (hH : MemLp H 2 μ) {p : ℝ≥0∞} : MemLp H p μ := by
  have h := riesz_simple_memLp_map hH id rfl (p := p)
  rwa [show H.map id = H from SimpleFunc.ext fun _ => rfl] at h

/-- The finite expansion of `|H|^w H/|H|` for a simple field `H`. -/
theorem rieszPow_expansion (H : SimpleFunc X ℂ) (w : ℂ)
    (x : X) :
    rieszPow w (H x) = ∑ a ∈ H.range, (‖a‖ : ℂ) ^ w •
      (H ⁻¹' {a}).indicator (fun _ => (‖a‖ : ℂ)⁻¹ • a) x := by
  rw [Finset.sum_eq_single (H x)]
  · rw [indicator_of_mem (show x ∈ H ⁻¹' {H x} from rfl), smul_smul]
    rfl
  · intro a _ ha
    rw [indicator_of_notMem (show x ∉ H ⁻¹' {a} from fun h => ha h.symm), smul_zero]
  · exact fun h => absurd (H.mem_range_self x) h

theorem riesz_piece_memLp {H : SimpleFunc X ℂ}
    (hH : MemLp H 2 μ) (a : ℂ) :
    MemLp ((H ⁻¹' {a}).indicator fun _ => (‖a‖ : ℂ)⁻¹ • a) 2 μ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [smul_zero, indicator_zero]
    exact MemLp.zero
  have h := (SimpleFunc.memLp_iff_finMeasSupp two_ne_zero ENNReal.ofNat_ne_top).mp hH
  exact memLp_indicator_const 2 (H.measurableSet_fiber a) _
    (Or.inr (SimpleFunc.finMeasSupp_iff.mp h a ha).ne)

/-- The interpolating pairing for two simple functions is a finite sum. -/
theorem rieszPow_pairing_expansion (T : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)
    {H K : SimpleFunc X ℂ} (hH : MemLp H 2 μ) (hK : MemLp K 2 μ) (α β : ℂ) :
    let U (a : ℂ) := (riesz_piece_memLp hH a).toLp _
    let v (b : ℂ) := (K ⁻¹' {b}).indicator fun _ => (‖b‖ : ℂ)⁻¹ • b
    let hHz := riesz_simple_memLp_map hH _ (rieszPow_zero α) (p := 2)
    (∫ x, T (hHz.toLp _) x * (K.map (rieszPow β)) x ∂μ) =
      ∑ a ∈ H.range, ∑ b ∈ K.range, (‖a‖ : ℂ) ^ α * (‖b‖ : ℂ) ^ β *
        ∫ x, T (U a) x * v b x ∂μ := by
  dsimp only
  let Hz := H.map (rieszPow α)
  let Kz := K.map (rieszPow β)
  have hHz (r : ℝ≥0∞) : MemLp Hz r μ := riesz_simple_memLp_map hH _ (rieszPow_zero α)
  let U (a : ℂ) : Lp ℂ 2 μ := (riesz_piece_memLp hH a).toLp _
  let v (b : ℂ) : X → ℂ :=
    (K ⁻¹' {b}).indicator fun _ => (‖b‖ : ℂ)⁻¹ • b
  have hv (b : ℂ) : MemLp (v b) 2 μ := riesz_piece_memLp hK b
  let Mab (a b : ℂ) : ℂ :=
    ∫ x, T (U a) x * v b x ∂μ
  have hexp : (∫ x, T ((hHz 2).toLp _) x * Kz x ∂μ) = ∑ a ∈ H.range, ∑ b ∈ K.range,
      (‖a‖ : ℂ) ^ α * (‖b‖ : ℂ) ^ β * Mab a b := by
    have hsum : (hHz 2).toLp _ = ∑ a ∈ H.range, (‖a‖ : ℂ) ^ α • U a := by
      refine Lp.ext ?_
      have h1 : ∀ᵐ x ∂μ,
          (∑ a ∈ H.range, (‖a‖ : ℂ) ^ α • U a : Lp ℂ 2 μ) x =
            ∑ a ∈ H.range, (‖a‖ : ℂ) ^ α •
              (H ⁻¹' {a}).indicator (fun _ => (‖a‖ : ℂ)⁻¹ • a) x := by
        have h2 := Lp.coeFn_finsetSum H.range fun a => (‖a‖ : ℂ) ^ α • U a
        have h3 : ∀ᵐ x ∂μ, ∀ a ∈ H.range,
            ((‖a‖ : ℂ) ^ α • U a : Lp ℂ 2 μ) x = (‖a‖ : ℂ) ^ α •
              (H ⁻¹' {a}).indicator (fun _ => (‖a‖ : ℂ)⁻¹ • a) x := by
          refine (eventually_all_finset H.range).mpr fun a _ => ?_
          filter_upwards [Lp.coeFn_smul ((‖a‖ : ℂ) ^ α) (U a),
            (riesz_piece_memLp hH a).coeFn_toLp] with x e1 e2
          rw [e1, Pi.smul_apply, e2]
        filter_upwards [h2, h3] with x e1 e2
        rw [e1, Finset.sum_apply]
        exact Finset.sum_congr rfl e2
      filter_upwards [h1, (hHz 2).coeFn_toLp] with x e1 e2
      rw [e1, e2]
      exact rieszPow_expansion H (α) x
    have hR : T ((hHz 2).toLp _) =
        ∑ a ∈ H.range, (‖a‖ : ℂ) ^ α • T (U a) := by
      rw [hsum, map_sum]
      exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    have hpt : ∀ᵐ x ∂μ,
        T ((hHz 2).toLp _) x * Kz x =
          ∑ a ∈ H.range, ∑ b ∈ K.range, (‖a‖ : ℂ) ^ α * (‖b‖ : ℂ) ^ β *
            (T (U a) x * v b x) := by
      have h2 := Lp.coeFn_finsetSum H.range fun a =>
        (‖a‖ : ℂ) ^ α • T (U a)
      have h3 : ∀ᵐ x ∂μ, ∀ a ∈ H.range,
          ((‖a‖ : ℂ) ^ α • T (U a) : Lp ℂ 2 μ) x =
            (‖a‖ : ℂ) ^ α • T (U a) x := by
        exact (eventually_all_finset H.range).mpr fun a _ => Lp.coeFn_smul _ _
      filter_upwards [h2, h3] with x e1 e2
      have e3 : T ((hHz 2).toLp _) x =
          ∑ a ∈ H.range, (‖a‖ : ℂ) ^ α • T (U a) x := by
        rw [hR, e1, Finset.sum_apply]
        exact Finset.sum_congr rfl e2
      have e4 : Kz x = ∑ b ∈ K.range, (‖b‖ : ℂ) ^ β • v b x :=
        rieszPow_expansion K (β) x
      rw [e3, e4]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by simp only [smul_eq_mul]; ring
    have hI (a b : ℂ) : Integrable (fun x =>
        (‖a‖ : ℂ) ^ α * (‖b‖ : ℂ) ^ β *
          (T (U a) x * v b x)) μ :=
      (memLp_one_iff_integrable.mp ((Lp.memLp (T (U a))).mul (hv b))).const_mul _
    change ∫ x, T ((hHz 2).toLp _) x * Kz x ∂μ = _
    rw [integral_congr_ae hpt, integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => hI a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hI a b]
    exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
  exact hexp

end SpontaneousStochasticity.Riesz
