module

public import SpontaneousStochasticity.Sharp.Interfaces
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import SpontaneousStochasticity.Sharp.Elliptic.FlipLaw
import SpontaneousStochasticity.Perturb.DivergenceBound
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Resolvent.Energy
public import Algsuperdiff.Section5.Support.SkewTransfer
import SpontaneousStochasticity.Viscous.Data.Series
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderExistence

/-! # The weak equation for the change under one shell flip -/

public section

namespace SpontaneousStochasticity.Sharp.Elliptic

open Homogenization MeasureTheory Set Viscous DivergenceFormProcess.Form
open Algsuperdiff.Section4.Provider.Schauder
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise ENNReal

variable {d : ℕ}

private theorem shell_skew (j : ShellField d) (x : Vec d) : matTranspose (j x) = -j x := by
  ext i k
  exact j.2.2.2 x k i

/-- The column divergence of the smooth zero shell agrees with the drift observable. -/
theorem drift_eq_matFieldDiv (j : ShellSequence d) : matFieldDiv (j 0) = drift j := by
  funext x i
  have h := Perturb.perturb_matFieldDiv_apply (U := univ) isOpen_univ
    ((j 0).contDiff_two.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffOn
    (mem_univ x) i
  rw [closure_univ, fderivWithin_univ] at h
  rw [h, (j 0).hasFDerivAt x |>.fderiv]
  rfl

/-- Subtracting the two scalar weak problems after the sign flip gives a
vector load equal to twice the drift times the primed potential. -/
theorem flip_difference_weak {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (hj' : flipZero j.1 ∈ OmegaReg d γ) (ν : Ioi (0 : ℝ))
    {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    (F : Vec d → ℝ) (u u' : H10Function Q)
    (hu : IsScalarForcedWeakSolution (fun x => ν.1 • (1 : Mat d) + anchoredStream hg j x)
      Q F u.toH1Function)
    (hu' : IsScalarForcedWeakSolution (fun x => ν.1 • (1 : Mat d) +
      anchoredStream hg ⟨flipZero j.1, hj'⟩ x) Q F u'.toH1Function)
    (v : Vec d → ℝ) (hv : v =ᵐ[volume.restrict Q] u'.toH1Function.toFun) :
    IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + anchoredStream hg j x)
      Q (u - u').toH1Function (fun x => (2 * v x) • drift j.1 x) := by
  let A : CoeffField d := fun x => ν.1 • (1 : Mat d) + anchoredStream hg j x
  let j' : OmegaReg d γ := ⟨flipZero j.1, hj'⟩
  let A' : CoeffField d := fun x => ν.1 • (1 : Mat d) + anchoredStream hg j' x
  obtain ⟨_, hA⟩ := Resolvent.killed_exists_viscous_ellipticity hQ ν.2
    (anchoredStream_skew hg j) (anchoredStream_continuous hg j).continuousOn
  obtain ⟨_, hA'⟩ := Resolvent.killed_exists_viscous_ellipticity hQ ν.2
    (anchoredStream_skew hg j') (anchoredStream_continuous hg j').continuousOn
  have hAm (w : H1Function Q) : MemVectorL2 Q (fun x => matVecMul (A x) (w.grad x)) :=
    memVectorL2_matVecMul_of_isEllipticFieldOn hA w.grad_memVectorL2
  have hA'm := memVectorL2_matVecMul_of_isEllipticFieldOn hA' u'.toH1Function.grad_memVectorL2
  intro φ
  have hxsplit (x : Vec d) : matVecMul (A x) ((u - u').toH1Function.grad x) =
      matVecMul (A x) (u.toH1Function.grad x) - matVecMul (A x) (u'.toH1Function.grad x) := by
    change matVecMul (A x) ((u.toH1Function - u'.toH1Function).grad x) = _
    rw [H1Function.sub_grad]
    change matVecMul (A x) (u.toH1Function.grad x - u'.toH1Function.grad x) = _
    rw [sub_eq_add_neg, matVecMul_add, matVecMul_neg, ← sub_eq_add_neg]
  have hAsplit (x : Vec d) : matVecMul (A' x) (u'.toH1Function.grad x) -
      matVecMul (A x) (u'.toH1Function.grad x) =
      (-2 : ℝ) • matVecMul (j.1 0 x) (u'.toH1Function.grad x) := by
    rw [← sub_matVecMul]
    have he : A' x - A x = (-2 : ℝ) • j.1 0 x := by
      dsimp [A, A', j']
      rw [anchoredStream_flipZero hg j hj' x, neg_smul]
      abel
    rw [he, smul_matVecMul]
  change (∫ x in Q, vecDot (matVecMul (A x) ((u - u').toH1Function.grad x))
    (φ.toH1Function.grad x)) = _
  rw [integral_vecDot_sub_split (hAm u.toH1Function) (hAm u'.toH1Function) hxsplit φ]
  have hsame : (∫ x in Q, vecDot (matVecMul (A x) (u.toH1Function.grad x)) (φ.toH1Function.grad x)) =
      ∫ x in Q, vecDot (matVecMul (A' x) (u'.toH1Function.grad x)) (φ.toH1Function.grad x) :=
    (hu.2 φ).trans (hu'.2 φ).symm
  rw [hsame, ← integral_vecDot_sub_split hA'm (hAm u'.toH1Function) (fun x => (hAsplit x).symm) φ]
  simp_rw [vecDot_smul_left, integral_const_mul]
  have htransfer := integral_vecDot_smul_matFieldDiv_eq_integral_vecDot_matVecMul hQ
    (contDiff_one_shellField_entry (j.1 0)) (shell_skew (j.1 0)) u'.toH1Function φ
  rw [drift_eq_matFieldDiv] at htransfer
  rw [← htransfer]
  simp only [vecDot_smul_left]
  rw [← integral_const_mul, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  change -2 * (u'.toH1Function.toFun x * vecDot (drift j.1 x) (φ.toH1Function.grad x)) =
    -(2 * v x * vecDot (drift j.1 x) (φ.toH1Function.grad x))
  rw [hx]
  ring

/-- With zero-trace smooth tests the drift pairing changes sign when the
two tests are interchanged. -/
theorem drift_pairing_skew (j : ShellSequence d) {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) {v w : Vec d → ℝ}
    (hv : interiorTest Q v) (hw : interiorTest Q w) :
    (∫ x in Q, v x * vecDot (drift j x) (euclideanGradient w x)) =
      -(∫ x in Q, w x * vecDot (drift j x) (euclideanGradient v x)) := by
  let V := H10Function.ofContDiff hQ.isOpen hv.1 hv.2.1 hv.2.2
  let W := H10Function.ofContDiff hQ.isOpen hw.1 hw.2.1 hw.2.2
  have h₁ := integral_vecDot_smul_matFieldDiv_eq_integral_vecDot_matVecMul hQ
    (contDiff_one_shellField_entry (j 0)) (shell_skew (j 0)) V.toH1Function W
  have h₂ := integral_vecDot_smul_matFieldDiv_eq_integral_vecDot_matVecMul hQ
    (contDiff_one_shellField_entry (j 0)) (shell_skew (j 0)) W.toH1Function V
  rw [drift_eq_matFieldDiv] at h₁ h₂
  simp only [vecDot_smul_left] at h₁ h₂
  change (∫ x in Q, v x * vecDot (drift j x) (euclideanGradient w x)) = _ at h₁
  change (∫ x in Q, w x * vecDot (drift j x) (euclideanGradient v x)) = _ at h₂
  rw [h₁, h₂, ← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change vecDot (matVecMul (j 0 x) (V.toH1Function.grad x)) (W.toH1Function.grad x) =
      -vecDot (matVecMul (j 0 x) (W.toH1Function.grad x)) (V.toH1Function.grad x)
    rw [vecDot_comm (matVecMul (j 0 x) (V.toH1Function.grad x)), ← vecDot_matVecMul_transpose,
      shell_skew, neg_matVecMul, vecDot_neg_right, neg_neg]

end SpontaneousStochasticity.Sharp.Elliptic
