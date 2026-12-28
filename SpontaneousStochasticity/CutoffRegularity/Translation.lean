module

public import SpontaneousStochasticity.Gridholder.ABK
public import Algsuperdiff.Section5.Support.Translation
public import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Holdercut.Weak

/-! # Translation of the finite-cutoff equation in §3.5

The solution, boundary datum, and load are pulled back to the origin
without changing the scale or the chosen sample depth.
-/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Homogenization
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open SpontaneousStochasticity.Classical SpontaneousStochasticity.Gridholder

variable {d : ℕ}

/-- Pull an (H^1) function on the translated open cube back to the origin. -/
@[expose] noncomputable def cutoffOriginPullback (y : Vec d) (m : ℤ)
    (u : H1Function (openCube y (3 ^ m))) : H1Function (openCubeSet (originCube d m)) :=
  H1Function.untranslate y (castH1
    ((gridholder_cubeSetAt_eq_openCube y m).symm.trans (cubeSetAt_eq_translateSet y m)) u)

@[simp] theorem cutoffOriginPullback_toFun (y : Vec d) (m : ℤ)
    (u : H1Function (openCube y (3 ^ m))) (x : Vec d) :
    (cutoffOriginPullback y m u).toFun x = u.toFun (x + y) := by
  simp [cutoffOriginPullback]

@[simp] theorem cutoffOriginPullback_grad (y : Vec d) (m : ℤ)
    (u : H1Function (openCube y (3 ^ m))) (x : Vec d) :
    (cutoffOriginPullback y m u).grad x = u.grad (x + y) := by
  simp [cutoffOriginPullback]

/-- Pullback carries the affine trace condition as well as the solution. -/
theorem cutoff_trace_origin {y : Vec d} {m : ℤ} {u h : H1Function (openCube y (3 ^ m))}
    (ht : HasZeroTraceDifferenceOn (openCube y (3 ^ m)) u h) :
    HasZeroTraceDifferenceOn (openCubeSet (originCube d m))
      (cutoffOriginPullback y m u) (cutoffOriginPullback y m h) := by
  obtain ⟨w, hw, hgw⟩ := ht
  let e := (gridholder_cubeSetAt_eq_openCube y m).symm.trans (cubeSetAt_eq_translateSet y m)
  refine ⟨H10Function.untranslate y (castH10 e w), fun x => ?_, fun x => ?_⟩
  · simpa only [cutoffOriginPullback_toFun, H10Function.untranslate_toH1Function, H1Function.untranslate_toFun, castH10_toFun]
      using hw (x + y)
  · simpa only [cutoffOriginPullback_grad, H10Function.untranslate_toH1Function, H1Function.untranslate_grad, castH10_grad]
      using hgw (x + y)

/-- The signed ABK coefficient at the translated sample, pointwise. -/
theorem coefficientCutoff_signed_translate (nu : {v : ℝ // 0 < v}) (L : ℤ)
    (y : Vec d) (ω : CutoffSample d) (sign : Bool) (x : Vec d) :
    (coefficientCutoff nu L (if sign then translateCutoffSample y ω
      else negateCutoffSample (translateCutoffSample y ω))).toCoeffField x =
      (nu : ℝ) • (1 : Mat d) + (if sign then (1 : ℝ) else -1) • cutoff L ω (x + y) := by
  change coefficientCutoff nu L _ x = _
  cases sign
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, coefficientCutoff_apply,
      cutoff_negateCutoffSample, Algsuperdiff.Probability.negReg_apply, cutoff_translateCutoffSample,
      translateReg_apply, neg_smul, one_smul]
  · rw [ite_eq_left rfl, ite_eq_left rfl, coefficientCutoff_apply,
      cutoff_translateCutoffSample, translateReg_apply, one_smul]

private theorem cutoff_weakSolution_cast_iff {U V : Set (Vec d)} (e : U = V)
    (a : CoeffField d) (u : H1Function U) (g : Vec d → Vec d) :
    IsDivFormWeakSolutionOn a U u g ↔ IsDivFormWeakSolutionOn a V (castH1 e u) g := by
  subst e
  rfl

/-- The finite signed equation, allowing a constant skew gauge, is exactly the
ABK affine Dirichlet problem at the translated signed sample. -/
theorem cutoff_dirichlet_origin_iff (nu : {v : ℝ // 0 < v}) (L m : ℤ)
    (y : Vec d) (ω : CutoffSample d) (sign : Bool) (c : Mat d) (hc : matTranspose c = -c)
    (u h : H1Function (openCube y (3 ^ m))) (g : Vec d → Vec d)
    (ht : HasZeroTraceDifferenceOn (openCube y (3 ^ m)) u h) :
    IsDivFormWeakSolutionOn
        (fun x => (nu : ℝ) • (1 : Mat d) +
          (if sign then (1 : ℝ) else -1) • cutoff L ω x - c)
        (openCube y (3 ^ m)) u g ↔
      IsDirichletSolutionOn
        (coefficientCutoff nu L (if sign then translateCutoffSample y ω
          else negateCutoffSample (translateCutoffSample y ω))).toCoeffField
        (originCube d m) (cutoffOriginPullback y m u) (cutoffOriginPullback y m h)
        (fun x => g (x + y)) := by
  rw [Holdercut.holdercut_weak_sub_skew hc]
  let a : CoeffField d := fun x => (nu : ℝ) • (1 : Mat d) +
    (if sign then (1 : ℝ) else -1) • cutoff L ω x
  let e := (gridholder_cubeSetAt_eq_openCube y m).symm.trans (cubeSetAt_eq_translateSet y m)
  change IsDivFormWeakSolutionOn a _ u g ↔ _
  rw [cutoff_weakSolution_cast_iff e a u g, isDivFormWeakSolutionOn_translateSet_iff]
  have ha : (fun x => a (x + y)) =
      (coefficientCutoff nu L (if sign then translateCutoffSample y ω
        else negateCutoffSample (translateCutoffSample y ω))).toCoeffField :=
    funext fun x => (coefficientCutoff_signed_translate nu L y ω sign x).symm
  rw [ha]
  change _ ↔ HasZeroTraceDifferenceOn _ _ _ ∧ _
  exact ⟨fun hw => ⟨cutoff_trace_origin ht, hw⟩, And.right⟩

end SpontaneousStochasticity.CutoffRegularity
