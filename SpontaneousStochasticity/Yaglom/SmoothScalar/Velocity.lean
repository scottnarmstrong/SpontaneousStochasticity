module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.StreamVelocity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The divergence of a smooth skew stream -/

public section

namespace SpontaneousStochasticity.Yaglom

open Homogenization
open scoped Matrix.Norms.Elementwise Topology

private theorem entry_smooth {d : ℕ} (h : SmoothStream d) (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => h.1 x i j) :=
  (contDiff_pi.mp (contDiff_pi.mp h.2.1 i)) j

/-- Smooth directional derivatives commute on the coordinate carrier. -/
theorem smoothScalar_mixed_deriv {d : ℕ} {u : Vec d → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x v q : Vec d) :
    fderiv ℝ (fun y => fderiv ℝ u y v) x q =
      fderiv ℝ (fun y => fderiv ℝ u y q) x v := by
  have hd := (hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  have hs := (hu.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have he (v q : Vec d) : fderiv ℝ (fun y => fderiv ℝ u y v) x q =
      fderiv ℝ (fderiv ℝ u) x q v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [he, he]
  exact hs.eq q v

private theorem velocity_entry_smooth {d : ℕ} (h : SmoothStream d) (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ (fun y => h.1 y i j) x (basisVec i)) :=
  ((entry_smooth h i j).fderiv_right (by simp)).clm_apply contDiff_const

private theorem velocity_support {d : ℕ} (h : SmoothStream d) :
    HasCompactSupport (streamVelocity h) := by
  apply HasCompactSupport.of_support_subset_isCompact h.2.2.1
  intro x hx
  by_contra hout
  have he : h.1 =ᶠ[𝓝 x] (0 : Vec d → Mat d) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hout] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  apply hx
  ext j
  change (∑ i, fderiv ℝ (fun y => h.1 y i j) x (basisVec i)) = 0
  apply Finset.sum_eq_zero
  intro i _
  have hij : (fun y => h.1 y i j) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    he.mono fun y hy => congrArg (fun A : Mat d => A i j) hy
  rw [hij.fderiv_eq]
  simp

/-- Column divergence produces a smooth, compactly supported solenoidal field. -/
theorem streamVelocity_smooth_compact_divergence_free {d : ℕ} (h : SmoothStream d) :
    ContDiff ℝ (⊤ : ℕ∞) (streamVelocity h) ∧ HasCompactSupport (streamVelocity h) ∧
    ∀ x, (∑ i, fderiv ℝ (fun y => streamVelocity h y i) x (basisVec i)) = 0 := by
  refine ⟨contDiff_pi.mpr fun j => by
    simpa only [streamVelocity, Finset.sum_apply] using (ContDiff.sum fun i _ => velocity_entry_smooth h i j),
    velocity_support h, fun x => ?_⟩
  let D (i j : Fin d) :=
    fderiv ℝ (fun y => fderiv ℝ (fun z => h.1 z i j) y (basisVec i)) x (basisVec j)
  have he (j : Fin d) :
      fderiv ℝ (fun y => streamVelocity h y j) x (basisVec j) = ∑ i, D i j := by
    change fderiv ℝ (fun y => ∑ i, fderiv ℝ (fun z => h.1 z i j) y (basisVec i)) x
      (basisVec j) = _
    rw [fderiv_fun_sum (fun i _ => (velocity_entry_smooth h i j).differentiable (by simp) x)]
    simp only [FunLike.coe_sum, Finset.sum_apply, D]
  have hskew (i j : Fin d) : D i j = -D j i := by
    have hij : (fun y => h.1 y i j) = fun y => -h.1 y j i := by
      funext y
      exact congrArg (fun A : Mat d => A j i) (h.2.2.2 y)
    change fderiv ℝ (fun y => fderiv ℝ (fun z => h.1 z i j) y (basisVec i)) x
      (basisVec j) = -D j i
    rw [smoothScalar_mixed_deriv (entry_smooth h i j), hij]
    simp only [fderiv_fun_neg, FunLike.coe_neg, Pi.neg_apply, D]
  simp only [he]
  have hsum : (∑ j, ∑ i, D i j) = -(∑ j, ∑ i, D i j) := by
    calc
      _ = ∑ i, ∑ j, D i j := Finset.sum_comm
      _ = ∑ i, ∑ j, -D j i := Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => hskew i j
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith only [hsum]

end SpontaneousStochasticity.Yaglom
