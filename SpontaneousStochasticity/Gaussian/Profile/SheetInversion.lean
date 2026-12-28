module

public import SpontaneousStochasticity.Gaussian.Profile.Derivatives
public import SpontaneousStochasticity.Gaussian.Profile.SheetKernel
import Mathlib.Algebra.Group.Fin.Tuple
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-! # Recovering the smooth test profile from the mixed derivative and the sheet kernel -/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization MeasureTheory Function Set
open scoped ContDiff

private theorem integral_deriv_sheetIntervalKernel (g : ℝ → ℝ)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (s : ℝ) :
    ∫ t, -deriv g t * sheetIntervalKernel t s = g s := by
  by_cases hs : 0 ≤ s
  · have he (t : ℝ) : -deriv g t * sheetIntervalKernel t s =
        (Ioi s).indicator (fun t => -deriv g t) t := by
      by_cases ht : s < t <;> simp [sheetIntervalKernel, hs, not_lt.mpr hs, ht]
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioi, integral_neg, hc.integral_Ioi_deriv_eq hg, neg_neg]
  · have hs' : s < 0 := lt_of_not_ge hs
    have he (t : ℝ) : -deriv g t * sheetIntervalKernel t s =
        (Iic s).indicator (deriv g) t := by
      by_cases ht : t ≤ s <;> simp [sheetIntervalKernel, hs, hs', ht]
    simp_rw [he]
    rw [integral_indicator measurableSet_Iic, hc.integral_Iic_deriv_eq hg]

private noncomputable def sheetHeadMap (n : ℕ) : ℝ →L[ℝ] Vec (n + 1) :=
  (Fin.consEquivL ℝ (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ ℝ (Vec n))

private noncomputable def sheetTailMap (n : ℕ) : Vec n →L[ℝ] Vec (n + 1) :=
  (Fin.consEquivL ℝ (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ (Vec n))

private theorem sheetHeadMap_apply (n : ℕ) (t : ℝ) : sheetHeadMap n t = Fin.cons t 0 := rfl
private theorem sheetTailMap_apply (n : ℕ) (v : Vec n) : sheetTailMap n v = Fin.cons 0 v := rfl

private theorem sheetHeadMap_one (n : ℕ) :
    sheetHeadMap n 1 = Pi.single (0 : Fin (n + 1)) 1 := by
  rw [sheetHeadMap_apply]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

private theorem sheetTailMap_single {n : ℕ} (i : Fin n) :
    sheetTailMap n (Pi.single i (1 : ℝ)) = Pi.single i.succ 1 := by
  rw [sheetTailMap_apply]
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · by_cases h : k = i
    · subst k
      simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun he => h (Fin.succ_injective _ he))]

private theorem isClosedEmbedding_sheetHeadMap (n : ℕ) : Topology.IsClosedEmbedding (sheetHeadMap n) :=
  LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr fun t s h => by
    simpa [sheetHeadMap_apply] using congrFun h 0)

private theorem isClosedEmbedding_sheetTailMap (n : ℕ) : Topology.IsClosedEmbedding (sheetTailMap n) :=
  LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr fun v w h => by
    funext i
    simpa [sheetTailMap_apply] using congrFun h i.succ)

private theorem sheetKernel_cons {n : ℕ} (t : ℝ) (v : Vec n) (u : Vec (n + 1)) :
    sheetKernel (Fin.cons t v) u = sheetIntervalKernel t (u 0) * sheetKernel v (Fin.tail u) := by
  simp [sheetKernel, Fin.prod_univ_succ, Fin.tail]

private theorem sheet_shift_head {n : ℕ} (x : Vec (n + 1)) (v : Vec n) (t : ℝ) :
    x - Fin.cons t v = (x - Fin.cons 0 v) - sheetHeadMap n t := by
  rw [sheetHeadMap_apply]
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Pi.sub_apply]

private theorem deriv_sheet_shift_head {n : ℕ} {g : Vec (n + 1) → ℝ}
    (hg : Differentiable ℝ g) (a : Vec (n + 1)) (t : ℝ) :
    deriv (fun s => g (a - sheetHeadMap n s)) t =
      -fderiv ℝ g (a - sheetHeadMap n t) (Pi.single 0 1) := by
  have hm : HasFDerivAt (sheetHeadMap n) (sheetHeadMap n) t := (sheetHeadMap n).hasFDerivAt
  have hmap : HasDerivAt (fun s => a - sheetHeadMap n s) (-(sheetHeadMap n 1)) t :=
    hm.hasDerivAt.const_sub a
  have hd := ((hg (a - sheetHeadMap n t)).hasFDerivAt.comp_hasDerivAt t hmap).deriv
  rw [map_neg, sheetHeadMap_one] at hd
  exact hd

private theorem integral_sheet_head {n : ℕ} {g : Vec (n + 1) → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : Vec (n + 1)) (v : Vec n) (s : ℝ) :
    ∫ t, fderiv ℝ g (x - Fin.cons t v) (Pi.single 0 1) * sheetIntervalKernel t s =
      g (x - Fin.cons s v) := by
  let a := x - Fin.cons 0 v
  have hdiff : ContDiff ℝ 1 (fun t => g (a - sheetHeadMap n t)) :=
    hg.comp (contDiff_const.sub (sheetHeadMap n).contDiff)
  have hcompact : HasCompactSupport (fun t => g (a - sheetHeadMap n t)) :=
    (hc.comp_homeomorph (Homeomorph.subLeft a)).comp_isClosedEmbedding
      (isClosedEmbedding_sheetHeadMap n)
  calc
    _ = ∫ t, fderiv ℝ g (a - sheetHeadMap n t) (Pi.single 0 1) * sheetIntervalKernel t s := by
      apply integral_congr_ae
      exact ae_of_all _ fun t => congrArg
        (fun y => fderiv ℝ g y (Pi.single 0 1) * sheetIntervalKernel t s) (sheet_shift_head x v t)
    _ = g (a - sheetHeadMap n s) := by
      simpa only [deriv_sheet_shift_head (hg.differentiable one_ne_zero), neg_neg] using
        integral_deriv_sheetIntervalKernel (fun t => g (a - sheetHeadMap n t)) hdiff hcompact s
    _ = _ := congrArg g (sheet_shift_head x v s).symm

private theorem sheet_shift_tail {n : ℕ} (t : ℝ) (v : Vec n) :
    Fin.cons t v = Fin.cons t 0 + sheetTailMap n v := by
  rw [sheetTailMap_apply]
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Pi.add_apply]

private theorem iteratedFDeriv_sheet_tail {n : ℕ} {psi : Vec (n + 1) → ℝ}
    (hpsi : ContDiff ℝ ∞ psi) (t : ℝ) (v : Vec n) :
    iteratedFDeriv ℝ n psi (Fin.cons t v) (fun i => Pi.single i.succ 1) =
      profileMixedDerivative (fun w : Vec n => psi (Fin.cons t w)) v := by
  let a : Vec (n + 1) := Fin.cons t 0
  have he : (fun w : Vec n => psi (Fin.cons t w)) =
      (fun w => psi (a + sheetTailMap n w)) :=
    funext fun w => congrArg psi (sheet_shift_tail t w)
  unfold profileMixedDerivative
  rw [he, sheet_shift_tail t v]
  have hshift : ContDiff ℝ ∞ (fun w => psi (a + w)) :=
    hpsi.comp (contDiff_const.add contDiff_id)
  have hcomp := (sheetTailMap n).iteratedFDeriv_comp_right hshift v
    (show (n : ℕ∞ω) ≤ ∞ by simp)
  have h := congrArg (fun p : ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec n) ℝ =>
    p (fun i => Pi.single i 1)) hcomp
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left] at h
  simpa only [sheetTailMap_single, Function.comp_def] using h.symm

private theorem integrable_sheetMixedDerivative {d : ℕ} {psi : Vec d → ℝ}
    (hs : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi) (x u : Vec d) :
    Integrable (fun w => profileMixedDerivative psi (x - w) * sheetKernel w u) volume := by
  have hf : Continuous (fun w => profileMixedDerivative psi (x - w)) :=
    (contDiff_profileMixedDerivative hs).continuous.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun w => profileMixedDerivative psi (x - w)) volume :=
    hf.integrable_of_hasCompactSupport
      ((hasCompactSupport_profileMixedDerivative hc).comp_homeomorph (Homeomorph.subLeft x))
  have hk : Measurable (fun w => sheetKernel w u) :=
    measurable_sheetKernel.comp (measurable_id.prodMk measurable_const)
  apply hi.norm.mono' (hf.aestronglyMeasurable.mul hk.aestronglyMeasurable)
  exact ae_of_all _ fun w => by
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (sheetKernel w u)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sheetKernel_le_one w u)

/-- Inverting the oriented sheet kernel recovers the reflected translated test profile pointwise. -/
theorem integral_profileMixedDerivative_sheetKernel {d : ℕ} {psi : Vec d → ℝ}
    (hs : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi) (x u : Vec d) :
    ∫ w, profileMixedDerivative psi (x - w) * sheetKernel w u = psi (x - u) := by
  induction d with
  | zero =>
    have he (w : Vec 0) : w = u := Subsingleton.elim _ _
    simp_rw [he, profileMixedDerivative, iteratedFDeriv_zero_apply, sheetKernel,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [integral_const]
    rw [Measure.real, Measure.volume_pi_eq_dirac u, measure_univ, ENNReal.toReal_one, one_smul]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hi := integrable_sheetMixedDerivative hs hc x u
    let F : ℝ × Vec n → ℝ := (fun w => profileMixedDerivative psi (x - w) * sheetKernel w u) ∘ e
    have hi' : Integrable F (volume.prod volume) :=
      (hm.integrable_comp_emb e.measurableEmbedding).mpr hi
    let g : Vec (n + 1) → ℝ := fun y => iteratedFDeriv ℝ n psi y (fun i => Pi.single i.succ 1)
    have hderiv (y : Vec (n + 1)) : profileMixedDerivative psi y =
        fderiv ℝ g y (Pi.single 0 1) :=
      (hs.differentiable_iteratedFDeriv (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) y).iteratedFDeriv_succ_apply_left'
    have hgs : ContDiff ℝ 1 g :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Vec (n + 1)) ℝ
        (fun i => Pi.single i.succ 1)).contDiff.comp (hs.iteratedFDeriv_right (by simp))
    have hgc : HasCompactSupport g :=
      (hc.iteratedFDeriv (𝕜 := ℝ) n).comp_left
        (g := fun p : ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec (n + 1)) ℝ =>
          p (fun i => Pi.single i.succ 1)) rfl
    have he (t : ℝ) (v : Vec n) : e (t, v) = Fin.cons t v := by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
      rfl
    have hsplit (v : Vec n) : x - Fin.cons (u 0) v =
        Fin.cons (x 0 - u 0) (Fin.tail x - v) := by
      conv_lhs => rw [← Fin.cons_self_tail x]
      exact Matrix.cons_sub_cons _ _ _ _
    let p : Vec n → ℝ := fun w => psi (Fin.cons (x 0 - u 0) w)
    have hslice : p = (fun w => psi (Fin.cons (x 0 - u 0) 0 + sheetTailMap n w)) :=
      funext fun w => congrArg psi (sheet_shift_tail (x 0 - u 0) w)
    have hps : ContDiff ℝ ∞ p := by
      rw [hslice]
      exact hs.comp (contDiff_const.add (sheetTailMap n).contDiff)
    have hpc : HasCompactSupport p := by
      rw [hslice]
      exact (hc.comp_homeomorph (Homeomorph.addLeft _)).comp_isClosedEmbedding
        (isClosedEmbedding_sheetTailMap n)
    calc
      _ = ∫ p, F p ∂(volume.prod volume) := (hm.integral_comp' _).symm
      _ = ∫ v : Vec n, ∫ t : ℝ, F (t, v) := integral_prod_symm F hi'
      _ = ∫ v : Vec n, g (x - Fin.cons (u 0) v) * sheetKernel v (Fin.tail u) := by
        apply integral_congr_ae
        exact ae_of_all _ fun v => by
          simp_rw [F, Function.comp_def, he, hderiv, sheetKernel_cons, ← mul_assoc, integral_mul_const,
            integral_sheet_head hgs hgc]
      _ = ∫ v : Vec n, profileMixedDerivative p (Fin.tail x - v) * sheetKernel v (Fin.tail u) := by
        simp_rw [hsplit, g, iteratedFDeriv_sheet_tail hs]
        rfl
      _ = p (Fin.tail x - Fin.tail u) := ih hps hpc _ _
      _ = psi (x - u) := congrArg psi
        ((hsplit (Fin.tail u)).symm.trans (congrArg (x - ·) (Fin.cons_self_tail u)))

end SpontaneousStochasticity.Gaussian
