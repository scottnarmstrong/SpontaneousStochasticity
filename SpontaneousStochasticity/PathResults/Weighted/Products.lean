module

public import Homogenization.Geometry.ConvexDomain
public import Homogenization.Sobolev.H1.Definitions
import Homogenization.Sobolev.Truncation.Approx
import Homogenization.Sobolev.Truncation.MatchedTrace
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Products of bounded Sobolev functions on bounded open convex domains -/

public section

namespace SpontaneousStochasticity.PathResults.Weighted

open Homogenization MeasureTheory Set
open scoped ENNReal

private theorem abs_ae_le_topNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ∞ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← Real.norm_eq_abs, ← toReal_enorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (by rwa [eLpNorm_exponent_top hf.aestronglyMeasurable])

-- Smoothly truncate the square outside the essential range before applying
-- the Sobolev chain rule, whose proof uses smooth approximation on the cube.
private theorem weakGradient_square {d : ℕ} {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) (u : H1Function Q)
    (hu : MemLp (⇑u) ∞ (volume.restrict Q)) :
    HasWeakGradientOn Q (fun x => (u x)^2) (fun x => (2 * u x) • u.grad x) := by
  let C := (eLpNorm (⇑u) ∞ (volume.restrict Q)).toReal
  let bump : ContDiffBump (0 : ℝ) :=
    ⟨C + 1, C + 2, by positivity, by linarith⟩
  let G (t : ℝ) := bump t * t^2
  have hG : ContDiff ℝ 1 G := bump.contDiff.mul (contDiff_id.pow 2)
  have hc : HasCompactSupport G := bump.hasCompactSupport.mul_right
  obtain ⟨D, hD⟩ := (hG.continuous_deriv le_rfl).bounded_above_of_compact_support hc.deriv
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hweak := hasWeakGradientOn_comp_of_deriv_bounded hQ u hG hD0
    (fun t => (Real.norm_eq_abs _ ▸ hD t))
  have heq (t : ℝ) (ht : |t| ≤ C) : G =ᶠ[nhds t] fun s => s^2 := by
    have hball : t ∈ Metric.ball (0 : ℝ) bump.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact ht.trans_lt (lt_add_one C)
    filter_upwards [bump.eventuallyEq_one_of_mem_ball hball] with s hs
    change bump s * s^2 = s^2
    rw [show bump s = 1 from hs, one_mul]
  have hae := abs_ae_le_topNorm hu
  intro i φ hφ hcφ hsφ
  calc
    _ = ∫ x in Q, G (u x) * fderiv ℝ φ x (basisVec i) := by
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      exact congrArg (fun t => t * fderiv ℝ φ x (basisVec i)) (heq (u x) hx).eq_of_nhds.symm
    _ = -(∫ x in Q, (deriv G (u x) * u.grad x i) * φ x) :=
      hweak i φ hφ hcφ hsφ
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      have hd := (heq (u x) hx).deriv_eq
      rw [deriv_fun_pow differentiableAt_id, deriv_id'', mul_one] at hd
      change (deriv G (u x) * u.grad x i) * φ x = ((2 * u x) * u.grad x i) * φ x
      rw [hd]
      norm_num

theorem h1_square {d : ℕ} {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    (u : H1Function Q) (hu : MemLp (⇑u) ∞ (volume.restrict Q)) :
    ∃ c : H1Function Q, c.toFun = (fun x => (u x)^2) ∧ c.grad = (fun x => (2 * u x) • u.grad x) := by
  have hv : MemLp (fun x => u x * u x) 2 (volume.restrict Q) := hu.fun_mul u.memL2
  have hg (i : Fin d) : MemLp (fun x => (2 * u x) * u.grad x i) 2 (volume.restrict Q) :=
    (hu.const_mul 2).fun_mul (u.gradMemL2 i)
  exact ⟨⟨_, _, by simpa only [pow_two] using hv, hg, weakGradient_square hQ u hu⟩, rfl, rfl⟩

/-- Bounded Sobolev functions are closed under products, with the weak
Leibniz formula. -/
theorem bounded_h1_mul {d : ℕ} {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    (a b : H1Function Q)
    (ha : MemLp (⇑a) ∞ (volume.restrict Q))
    (hb : MemLp (⇑b) ∞ (volume.restrict Q)) :
    ∃ c : H1Function Q,
      (⇑c) =ᵐ[volume.restrict Q] (fun x => a x * b x) ∧
      c.grad =ᵐ[volume.restrict Q] (fun x => a x • b.grad x + b x • a.grad x) ∧
      MemLp (⇑c) ∞ (volume.restrict Q) := by
  have hab : MemLp (⇑(a + b)) ∞ (volume.restrict Q) := ha.add hb
  obtain ⟨s, hsv, hsg⟩ := h1_square hQ (a + b) hab
  obtain ⟨p, hpv, hpg⟩ := h1_square hQ a ha
  obtain ⟨q, hqv, hqg⟩ := h1_square hQ b hb
  let c := (1 / 2 : ℝ) • (s - p - q)
  have hv : c.toFun = fun x => a x * b x := by
    funext x
    simp only [c, H1Function.smul_toFun, H1Function.sub_toFun, hsv, hpv, hqv,
      H1Function.add_toFun]
    ring
  have hg : c.grad = fun x => a x • b.grad x + b x • a.grad x := by
    funext x i
    simp only [c, H1Function.smul_grad, H1Function.sub_grad, hsg, hpg, hqg,
      H1Function.add_grad, H1Function.add_toFun, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul]
    ring
  exact ⟨c, Filter.EventuallyEq.of_eq hv, Filter.EventuallyEq.of_eq hg,
    (ha.fun_mul hb : MemLp (fun x => a x * b x) ∞ _).ae_eq
      (Filter.EventuallyEq.of_eq hv.symm)⟩

private theorem memH10_pos {d : ℕ} {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    (a : H10Function Q) : MemH10 Q (fun x => max (a x) 0) := by
  have ha : MemH10 Q (fun x => a.toH1Function.toFun x - (0 : H1Function Q).toFun x) :=
    ⟨a, by simp only [H1Function.zero_toFun, Pi.zero_apply, sub_zero]⟩
  simpa only [sub_zero, H1Function.zero_toFun, Pi.zero_apply, max_self] using
    memH10_max_sub_matched hQ a.toH1Function 0 ha 0

-- Trace closure under matched truncation implies the order ideal property.
theorem memH10_of_abs_le {d : ℕ} {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    (c : H1Function Q) (a : H10Function Q)
    (hle : ∀ᵐ x ∂volume.restrict Q, |c x| ≤ a x) : MemH10 Q c.toFun := by
  let p := c + a.toH1Function
  let q := c - a.toH1Function
  have hmatch : MemH10 Q (fun x => p.toFun x - q.toFun x) := by
    refine ⟨a + a, ?_⟩
    funext x
    change (a.toH1Function + a.toH1Function).toFun x = _
    simp only [p, q, H1Function.add_toFun, H1Function.sub_toFun]
    ring
  obtain ⟨v, hv⟩ := memH10_max_sub_matched hQ p q hmatch 0
  apply memH10_of_ae_eq_h10 hQ c (v - a)
  filter_upwards [hle] with x hx
  change c.toFun x = (v.toH1Function - a.toH1Function).toFun x
  rw [H1Function.sub_toFun]
  change c.toFun x = v.toH1Function.toFun x - a x
  rw [congrFun hv x, sub_zero, sub_zero]
  simp only [p, q, H1Function.add_toFun, H1Function.sub_toFun]
  rw [max_eq_left (by linarith only [(abs_le.mp hx).1]),
    max_eq_right (sub_nonpos.mpr (abs_le.mp hx).2), sub_zero, add_sub_cancel_right]

/-- The order ideal property for an arbitrary signed majorant in the zero-trace space. -/
theorem memH10_of_growth {d : ℕ} {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    (c : H1Function Q) (a : H10Function Q) (C : ℝ)
    (hle : ∀ᵐ x ∂volume.restrict Q, |c x| ≤ C * |a x|) : MemH10 Q c.toFun := by
  obtain ⟨p, hp⟩ := memH10_pos hQ a
  obtain ⟨q, hq⟩ := memH10_pos hQ (-a)
  let A := C • (p + q)
  have hA (x : Vec d) : A x = C * |a x| := by
    change (C • (p.toH1Function + q.toH1Function)).toFun x = _
    rw [H1Function.smul_toFun, H1Function.add_toFun]
    change C * (p.toH1Function.toFun x + q.toH1Function.toFun x) = _
    rw [congrFun hp x, congrFun hq x]
    change C * (max (a x) 0 + max ((-a.toH1Function).toFun x) 0) = _
    rw [H1Function.neg_toFun]
    change C * (max (a x) 0 + max (-a x) 0) = _
    congr 1
    by_cases h : 0 ≤ a x
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · have hn := le_of_not_ge h
      rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_add, abs_of_nonpos hn]
  apply memH10_of_abs_le hQ c A
  filter_upwards [hle] with x hx
  exact hx.trans_eq (hA x).symm

/-- If one bounded factor has zero trace, so does the product. -/
theorem bounded_h10_mul_h1 {d : ℕ} {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    (a : H10Function Q)
    (b : H1Function Q)
    (ha : MemLp (⇑a.toH1Function) ∞ (volume.restrict Q))
    (hb : MemLp (⇑b) ∞ (volume.restrict Q)) :
    ∃ c : H10Function Q,
      (⇑c.toH1Function) =ᵐ[volume.restrict Q] (fun x => a.toH1Function x * b x) ∧
      c.toH1Function.grad =ᵐ[volume.restrict Q]
        (fun x => a.toH1Function x • b.grad x + b x • a.toH1Function.grad x) ∧
      MemLp (⇑c.toH1Function) ∞ (volume.restrict Q) := by
  obtain ⟨c, hcv, hcg, hcTop⟩ := bounded_h1_mul hQ a.toH1Function b ha hb
  let C := (eLpNorm (⇑b) ∞ (volume.restrict Q)).toReal
  obtain ⟨z, hz⟩ := memH10_of_growth hQ c a C (by
    filter_upwards [hcv, abs_ae_le_topNorm hb] with x hx hbx
    rw [show c x = a x * b x from hx, abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left hbx (abs_nonneg _))
  have hze : z.toH1Function.toFun =ᵐ[volume.restrict Q] c.toFun :=
    Filter.EventuallyEq.of_eq hz
  exact ⟨z, hze.trans hcv, (h1grad_ae_eq_of_toFun_ae_eq hQ.isOpen hze).trans hcg,
    hcTop.ae_eq hze.symm⟩

end SpontaneousStochasticity.PathResults.Weighted
