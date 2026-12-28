module

public import SpontaneousStochasticity.Interfaces.Current
public import Algsuperdiff.Section4.Provider.Homogenization.HomCGFinalSmoothTest
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Mollification in the Hölder closure of the gradient test fields -/

public section

namespace SpontaneousStochasticity.Current

open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Homogenization
open Homogenization MeasureTheory
open scoped Convolution

variable {d : ℕ}

/-- A bump with outer radius `eps`, available at every positive radius. -/
@[expose] noncomputable def current_bump (eps : ℝ) : ContDiffBump (0 : Vec d) :=
  if h : 0 < eps then
    ⟨eps / 2, eps, by positivity, by linarith⟩
  else
    ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The selected bump has exactly the positive mollification radius. -/
theorem current_bump_rOut {eps : ℝ} (heps : 0 < eps) : (current_bump (d := d) eps).rOut = eps := by
  simp only [current_bump, dite_eq_left heps]

/-- Every normalized bump is a smooth mass-one mollifier. -/
theorem current_normalized_bump_isMollifier (b : ContDiffBump (0 : Vec d)) :
    IsMollifierDensity (b.normed volume) :=
  ⟨b.contDiff_normed, b.hasCompactSupport_normed, b.nonneg_normed, b.integral_normed⟩

/-- An arbitrary normalized bump yields the coordinate formula used to
characterize the limiting current. -/
theorem current_convolutionVec_apply (b : ContDiffBump (0 : Vec d)) (G : Vec d → Vec d)
    (x : Vec d) (i : Fin d) :
    convolutionVec (b.normed volume) G x i = ∫ y, b.normed volume y * G (x - y) i := by
  simp only [convolutionVec_apply_swap, mul_comm]

/-- Mollification converges in every strictly lower Hölder exponent at the
rate given by the difference of the exponents. The bounds hold uniformly
for every normalized bump with the displayed support radius. -/
theorem current_convolutionVec_holder_error {G : Vec d → Vec d} (hG : Continuous G)
    {beta alpha K : ℝ} (hK : 0 ≤ K) (hbeta : 0 ≤ beta) (hba : beta < alpha)
    (hGH : HolderSeminormBoundOn Set.univ alpha K G)
    (b : ContDiffBump (0 : Vec d)) :
    let D := convolutionVec (b.normed volume) G - G
    (∀ x, ‖D x‖ ≤ K * b.rOut ^ alpha) ∧
      HolderSeminormBoundOn Set.univ beta (2 * K * b.rOut ^ (alpha - beta)) D := by
  intro D
  let r := b.rOut
  have hr := b.rOut_pos
  have hα := hbeta.trans hba.le
  have hb := current_normalized_bump_isMollifier b
  have hsup : ∀ x, ‖D x‖ ≤ K * r ^ alpha := fun x =>
    norm_convolutionVec_sub_le hb hr.le (fun t ht => by
      have hball : t ∈ Metric.ball (0 : Vec d) r := b.support_normed_eq (μ := volume) ▸ ht
      exact (mem_ball_zero_iff.mp hball).le) hG hK hα hGH x
  have hsmooth := holderSeminormBoundOn_univ_convolutionVec hb hG hK hGH
  refine ⟨hsup, fun x _ y _ => ?_⟩
  have hdiff : D x - D y = (convolutionVec (b.normed volume) G x -
      convolutionVec (b.normed volume) G y) - (G x - G y) := by
    simp only [D, Pi.sub_apply]
    abel
  have hsmall : ‖D x - D y‖ ≤ 2 * K * ‖x - y‖ ^ alpha := by
    rw [hdiff]
    exact (norm_sub_le _ _).trans ((add_le_add (hsmooth x (Set.mem_univ _) y (Set.mem_univ _))
      (hGH x (Set.mem_univ _) y (Set.mem_univ _))).trans_eq (by ring))
  have hlarge : ‖D x - D y‖ ≤ 2 * K * r ^ alpha :=
    (norm_sub_le _ _).trans ((add_le_add (hsup x) (hsup y)).trans_eq (by ring))
  by_cases hxy : ‖x - y‖ ≤ r
  · refine hsmall.trans ?_
    have hsplit : alpha = (alpha - beta) + beta := by ring
    calc
      2 * K * ‖x - y‖ ^ alpha =
          2 * K * (‖x - y‖ ^ (alpha - beta) * ‖x - y‖ ^ beta) := by
        by_cases hz : x = y
        · subst y
          simp only [sub_self, norm_zero, Real.zero_rpow (lt_of_le_of_lt hbeta hba).ne',
            Real.zero_rpow (sub_pos.mpr hba).ne', zero_mul, mul_zero]
        · rw [← Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hz)), ← hsplit]
      _ ≤ 2 * K * (r ^ (alpha - beta) * ‖x - y‖ ^ beta) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) hxy (sub_nonneg.mpr hba.le))
            (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)
      _ = _ := by rw [← mul_assoc]
  · refine hlarge.trans ?_
    calc
      2 * K * r ^ alpha = 2 * K * r ^ (alpha - beta) * r ^ beta := by
        rw [mul_assoc (2 * K), ← Real.rpow_add hr, sub_add_cancel]
      _ ≤ 2 * K * r ^ (alpha - beta) * ‖x - y‖ ^ beta :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le (le_of_not_ge hxy) hbeta) (by positivity)

/-- Each component of a mollified compactly supported field is a smooth
compactly supported test. -/
theorem current_convolutionVec_component_smooth {G : Vec d → Vec d}
    (hG : Continuous G) (hcompact : HasCompactSupport G)
    (b : ContDiffBump (0 : Vec d)) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => convolutionVec (b.normed volume) G x i) ∧
      HasCompactSupport (fun x => convolutionVec (b.normed volume) G x i) := by
  have hGi : HasCompactSupport ((fun z : Vec d => z i) ∘ G) :=
    HasCompactSupport.comp_left hcompact rfl
  refine ⟨(contDiff_pi.mp (contDiff_convolutionVec (current_normalized_bump_isMollifier b) hG)) i,
    ?_⟩
  change HasCompactSupport ((fun x => G x i) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    b.normed volume)
  exact hGi.convolution (ContinuousLinearMap.lsmul ℝ ℝ) b.hasCompactSupport_normed

end SpontaneousStochasticity.Current
