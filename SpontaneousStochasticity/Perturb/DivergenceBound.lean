module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.Assumptions.ShellField.J2Observable
public import Algsuperdiff.Section5.Support.SkewTransfer
import Homogenization.Ambient.HilbertFinite

/-! # Bounds for the divergence from the two induced derivative norms -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization Homogenization.Book.Ch02 Set Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section5.Support (matFieldDiv matFieldDiv_apply)
open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem perturb_basis_vecNorm_le (i : Fin d) : vecNorm (basisVec i) ≤ 1 := by
  have hsq : vecNorm (basisVec i) ^ 2 = 1 := by
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec]
  have hnon := vecNorm_nonneg (basisVec i)
  nlinarith only [hnon, hsq]

private theorem perturb_div_contract_bound (D : ShellField.MatrixDerivative d) :
    ‖HilbertVec.ofVec (fun j => ∑ i, D (basisVec i) i j)‖ ≤
      (d : ℝ) ^ 2 * ShellField.matrixDerivativeNorm D := by
  let v : Vec d := fun j => ∑ i, D (basisVec i) i j
  have hv : ‖v‖ ≤ (d : ℝ) * ShellField.matrixDerivativeNorm D := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (ShellField.matrixDerivativeNorm_nonneg _))).mpr fun j => ?_
    change ‖∑ i, D (basisVec i) i j‖ ≤ _
    calc
      _ ≤ ∑ i, ‖D (basisVec i) i j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin d, ShellField.matrixDerivativeNorm D :=
        Finset.sum_le_sum fun i _ => (Real.norm_eq_abs _).trans_le
          ((abs_entry_le_matrixOperatorNorm (D (basisVec i)) i j).trans
            (ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm
              D (basisVec i) (perturb_basis_vecNorm_le i)))
      _ = _ := by simp
  calc
    _ ≤ (d : ℝ) * ‖v‖ := HilbertVec.norm_ofVec_le_mul_norm _
    _ ≤ (d : ℝ) * ((d : ℝ) * ShellField.matrixDerivativeNorm D) :=
      mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The derivative of an entry on the open domain, computed from the
matrix derivative on its closure. -/
theorem perturb_entry_fderiv {U : Set (Vec d)} (hU : IsOpen U)
    {h : Vec d → Mat d} (hh : ContDiffOn ℝ 1 h (closure U))
    {x : Vec d} (hx : x ∈ U) (t : Vec d) (i j : Fin d) :
    fderiv ℝ (fun y => h y i j) x t = fderivWithin ℝ h (closure U) x t i j := by
  have hc : closure U ∈ nhds x := Filter.mem_of_superset (hU.mem_nhds hx) subset_closure
  have hd : DifferentiableAt ℝ h x :=
    (hh.contDiffAt hc).differentiableAt (by simp)
  rw [fderivWithin_of_mem_nhds hc]
  let e₀ : Mat d →ₗ[ℝ] ℝ :=
    ⟨⟨fun A => A i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let e := e₀.mkContinuous 1 (fun A => by
    change ‖A i j‖ ≤ 1 * ‖A‖
    rw [one_mul]
    exact Matrix.norm_entry_le_entrywise_sup_norm A)
  change fderiv ℝ ((e : Mat d → ℝ) ∘ h) x t = e (fderiv ℝ h x t)
  exact congrArg (fun L : Vec d →L[ℝ] ℝ => L t)
    (e.hasFDerivAt.comp x hd.hasFDerivAt).fderiv

/-- On the open domain, the weak-load divergence uses exactly the
contraction of the derivative computed on its closure. -/
theorem perturb_matFieldDiv_apply {U : Set (Vec d)} (hU : IsOpen U)
    {h : Vec d → Mat d} (hh : ContDiffOn ℝ 1 h (closure U)) {x : Vec d} (hx : x ∈ U) (j : Fin d) :
    matFieldDiv h x j = ∑ i, fderivWithin ℝ h (closure U) x (basisVec i) i j := by
  rw [matFieldDiv_apply]
  exact Finset.sum_congr rfl fun i _ => perturb_entry_fderiv hU hh hx (basisVec i) i j

/-- A bound on the matrix derivative controls the Euclidean size of its
column divergence. A difference bound for the derivative similarly controls
increments of the column divergence. -/
theorem perturb_matFieldDiv_bounds {U : Set (Vec d)} (hU : IsOpen U)
    {h : Vec d → Mat d} (hh : ContDiffOn ℝ 1 h (closure U)) :
    let D := fderivWithin ℝ h (closure U)
    (∀ x ∈ U, ‖HilbertVec.ofVec (matFieldDiv h x)‖ ≤
      (d : ℝ) ^ 2 * ShellField.matrixDerivativeNorm (D x)) ∧
    ∀ x ∈ U, ∀ y ∈ U, ‖HilbertVec.ofVec (matFieldDiv h x) - HilbertVec.ofVec (matFieldDiv h y)‖ ≤
      (d : ℝ) ^ 2 * ShellField.matrixDerivativeNorm (D x - D y) := by
  intro D
  have hval (x : Vec d) (hx : x ∈ U) : matFieldDiv h x =
      fun j => ∑ i, D x (basisVec i) i j :=
    funext (perturb_matFieldDiv_apply hU hh hx)
  constructor
  · intro x hx
    rw [hval x hx]
    exact perturb_div_contract_bound (D x)
  · intro x hx y hy
    have he : matFieldDiv h x - matFieldDiv h y =
        fun j => ∑ i, (D x - D y) (basisVec i) i j := by
      funext j
      simp only [Pi.sub_apply, hval x hx, hval y hy, sub_apply,
        Matrix.sub_apply, Finset.sum_sub_distrib]
    rw [← show HilbertVec.ofVec (matFieldDiv h x - matFieldDiv h y) =
      HilbertVec.ofVec (matFieldDiv h x) - HilbertVec.ofVec (matFieldDiv h y) from
        (HilbertVec.ofVecL d).map_sub _ _, he]
    exact perturb_div_contract_bound (D x - D y)

end SpontaneousStochasticity.Perturb
