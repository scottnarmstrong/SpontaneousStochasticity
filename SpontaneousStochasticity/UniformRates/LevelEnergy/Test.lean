module

public import Homogenization.Sobolev.H1.Algebra.H10Function
public import Homogenization.Geometry.ConvexDomain
import Homogenization.Sobolev.Truncation.MatchedTrace
import Homogenization.Sobolev.MatchedPair.Core
import Homogenization.Sobolev.H1.Algebra.Membership

/-! # Localized level tests with zero trace -/

public section

namespace SpontaneousStochasticity.UniformRates.LevelEnergy

open Homogenization MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {Q W : Set (Vec d)}

private theorem upperTrace (hQ : IsOpenBoundedConvexDomain Q) (u : H10Function Q)
    {t : ℝ} (ht : 0 ≤ t) :
    MemH10 Q (fun x => max (u.toH1Function.toFun x - t) 0) := by
  have hm : MemH10 Q (fun x => u.toH1Function.toFun x - (0 : H1Function Q).toFun x) := by
    refine ⟨u, ?_⟩
    simp
  simpa only [H1Function.zero_toFun, Pi.zero_apply, zero_sub,
    max_eq_right (neg_nonpos.mpr ht), sub_zero] using
    memH10_max_sub_matched hQ u.toH1Function 0 hm t

private theorem productTrace (hQ : IsOpenBoundedConvexDomain Q) (u : H10Function Q)
    {t : ℝ} (ht : 0 ≤ t ∨ W ⊆ Q)
    (q : H1Function Q) (hq : q.toFun = fun x => max (u.toH1Function.toFun x - t) 0)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ W) :
    MemH10 Q (fun x => φ x * q.toFun x) := by
  rcases ht with ht | hW
  · obtain ⟨v, hv⟩ := upperTrace hQ u ht
    refine ⟨v.mulContDiffHasCompactSupport hφ hc, ?_⟩
    rw [H10Function.mulContDiffHasCompactSupport_toFun, hq, hv]
  · exact memH10_mul_of_contDiff_hasCompactSupport hQ hφ hc (hs.trans hW) ⟨q, rfl⟩

/-- The squared cutoff times the upper truncation is an admissible test.
At negative levels the support must be interior. -/
theorem exists_test (hQ : IsOpenBoundedConvexDomain Q) (u : H10Function Q)
    {t : ℝ} (ht : 0 ≤ t ∨ W ⊆ Q)
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ W) :
    ∃ v : H10Function Q, ∀ᵐ x ∂volume.restrict Q,
      v.toH1Function.grad x =
        if t < u.toH1Function.toFun x then
          η x ^ 2 • u.toH1Function.grad x +
            (2 * η x * max (u.toH1Function.toFun x - t) 0) •
              (fun i => fderiv ℝ η x (basisVec i))
        else 0 := by
  obtain ⟨q, hq, hg⟩ := exists_h1_max_sub_const hQ u.toH1Function t
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun x => η x * η x) := hη.mul hη
  have hφc : HasCompactSupport (fun x => η x * η x) := hc.mul_right
  have hφs : tsupport (fun x => η x * η x) ⊆ W := by
    apply Subset.trans _ hs
    apply closure_mono
    exact fun x hx h => hx (by simp [h])
  obtain ⟨v, hv⟩ := productTrace hQ u ht q hq hφ hφc hφs
  let p := q.mulContDiffHasCompactSupport hφ hφc
  have hgrad := gradCoord_ae_eq_of_toFun_eq hQ.isOpen v.toH1Function p hv
  refine ⟨v, ?_⟩
  filter_upwards [ae_all_iff.mpr hgrad, hg] with x hx hxg
  have hd := hη.differentiable (by simp) x
  funext i
  rw [hx i]
  dsimp only [p]
  rw [H1Function.mulContDiffHasCompactSupport_grad]
  simp only [hxg, indicator_apply, mem_ofPred_eq, hq,
    fderiv_fun_mul hd hd, add_apply, smul_apply]
  by_cases h : t < u.toH1Function.toFun x
  · simp only [h, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

end SpontaneousStochasticity.UniformRates.LevelEnergy
