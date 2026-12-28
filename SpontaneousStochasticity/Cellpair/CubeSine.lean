module

public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Product sine eigenfunctions on a cube

Ported from `IsotropicDrift@d432fc42e448244dbb5143eb474c716d49c50ddc`:
`lean/IsotropicDrift/Foundations/CZ/CubeSine.lean`.
-/

public section

open scoped ENNReal

namespace SpontaneousStochasticity.Cellpair

open Homogenization

variable {d : ℕ}

/-- The angular frequency in one coordinate of the cube Dirichlet mode. -/
@[expose] noncomputable def cellpairSineFrequency (R : ℝ) (k : ℕ) : ℝ := Real.pi * k / R

private noncomputable def sineArgument (z : Vec d) (R : ℝ) (k : Fin d → ℕ)
    (i : Fin d) (x : Vec d) : ℝ :=
  cellpairSineFrequency R (k i) * (x i - (z i - R / 2))

/-- The tensor-product sine mode on the cube of side (R) centered at (z). -/
noncomputable def cellpairDirichletSine (z : Vec d) (R : ℝ) (k : Fin d → ℕ) (x : Vec d) : ℝ :=
  Real.sqrt (2 / R) ^ d * ∏ i : Fin d, Real.sin (sineArgument z R k i x)

/-- Evaluate a sine mode using the cube center and full side length. -/
theorem cellpair_dirichlet_sine_apply (z : Vec d) (R : ℝ) (k : Fin d → ℕ) (x : Vec d) :
    cellpairDirichletSine z R k x =
      Real.sqrt (2 / R) ^ d *
        ∏ i : Fin d, Real.sin (cellpairSineFrequency R (k i) * (x i - (z i - R / 2))) := by
  rw [cellpairDirichletSine]
  rfl

/-- The eigenvalue attached to the cube sine mode. -/
@[expose] noncomputable def cellpairDirichletEigenvalue (R : ℝ) (k : Fin d → ℕ) : ℝ :=
  Real.pi ^ 2 * (∑ i : Fin d, (k i : ℝ) ^ 2) / R ^ 2

private theorem hasFDerivAt_sineArgument (z : Vec d) (R : ℝ) (k : Fin d → ℕ)
    (i : Fin d) (x : Vec d) :
    HasFDerivAt (sineArgument z R k i)
      (cellpairSineFrequency R (k i) • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) x := by
  exact ((ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).hasFDerivAt.sub_const
    (z i - R / 2)).const_mul _

private theorem coordDeriv_product (f : Fin d → Vec d → ℝ) (i : Fin d) (x : Vec d)
    (hf : ∀ j, DifferentiableAt ℝ (f j) x) (hz : ∀ j, j ≠ i → euclideanCoordDeriv i (f j) x = 0) :
    euclideanCoordDeriv i (fun y => ∏ j : Fin d, f j y) x =
      (∏ j ∈ Finset.univ.erase i, f j x) * euclideanCoordDeriv i (f i) x := by
  unfold euclideanCoordDeriv at hz ⊢
  rw [fderiv_finsetProd (fun j _ => hf j), sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [smul_apply, smul_eq_mul]
  · intro j _ hj
    rw [smul_apply, hz j hj, smul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

private theorem coordDeriv_sinArgument (z : Vec d) (R : ℝ) (k : Fin d → ℕ)
    (i j : Fin d) (x : Vec d) :
    euclideanCoordDeriv i (fun y => Real.sin (sineArgument z R k j y)) x =
      if i = j then cellpairSineFrequency R (k j) * Real.cos (sineArgument z R k j x) else 0 := by
  have h := (Real.hasDerivAt_sin (sineArgument z R k j x)).comp_hasFDerivAt x
    (hasFDerivAt_sineArgument z R k j x)
  unfold euclideanCoordDeriv
  change fderiv ℝ (Real.sin ∘ sineArgument z R k j) x (basisVec i) = _
  rw [h.fderiv]
  by_cases hij : i = j
  · subst j
    simp [basisVec_apply, mul_comm]
  · simp [basisVec_apply, hij, Ne.symm hij]

private theorem coordDeriv_sineMode (z : Vec d) (R : ℝ) (k : Fin d → ℕ)
    (i : Fin d) :
    euclideanCoordDeriv i (cellpairDirichletSine z R k) = fun x =>
      (Real.sqrt (2 / R) ^ d * cellpairSineFrequency R (k i)) *
        (∏ j ∈ Finset.univ.erase i, Real.sin (sineArgument z R k j x)) *
        Real.cos (sineArgument z R k i x) := by
  funext x
  let f := fun j y => Real.sin (sineArgument z R k j y)
  have hf (j : Fin d) : DifferentiableAt ℝ (f j) x :=
    (Real.hasDerivAt_sin _).differentiableAt.comp x (hasFDerivAt_sineArgument z R k j x).differentiableAt
  have hP : DifferentiableAt ℝ (fun y => ∏ j : Fin d, f j y) x :=
    (HasFDerivAt.finsetProd (u := Finset.univ) fun j _ => (hf j).hasFDerivAt).differentiableAt
  have hz (j : Fin d) (hj : j ≠ i) : euclideanCoordDeriv i (f j) x = 0 := by
    simp only [f, coordDeriv_sinArgument, ite_eq_right hj.symm]
  unfold cellpairDirichletSine
  change fderiv ℝ (fun y => Real.sqrt (2 / R) ^ d * ∏ j : Fin d, f j y) x (basisVec i) = _
  rw [(hP.hasFDerivAt.const_mul _).fderiv, smul_apply, smul_eq_mul]
  change _ * euclideanCoordDeriv i (fun y => ∏ j : Fin d, f j y) x = _
  rw [coordDeriv_product f i x hf hz]
  rw [show euclideanCoordDeriv i (f i) x =
      cellpairSineFrequency R (k i) * Real.cos (sineArgument z R k i x) by
        simp only [f, coordDeriv_sinArgument, ↓reduceIte]]
  dsimp only [f]
  ring

private theorem coordSecondDeriv_sineMode (z : Vec d) (R : ℝ) (k : Fin d → ℕ)
    (i : Fin d) (x : Vec d) :
    euclideanCoordSecondDeriv i i (cellpairDirichletSine z R k) x =
      -(cellpairSineFrequency R (k i) ^ 2) * cellpairDirichletSine z R k x := by
  let f := fun j y => Real.sin (sineArgument z R k j y)
  have hf (j : Fin d) : DifferentiableAt ℝ (f j) x :=
    (Real.hasDerivAt_sin _).differentiableAt.comp x (hasFDerivAt_sineArgument z R k j x).differentiableAt
  let P := fun y => ∏ j ∈ Finset.univ.erase i, f j y
  have hPd : DifferentiableAt ℝ P x :=
    (HasFDerivAt.finsetProd fun j _ => (hf j).hasFDerivAt).differentiableAt
  have hPzero : fderiv ℝ P x (basisVec i) = 0 := by
    dsimp only [P]
    rw [fderiv_finsetProd (fun j _ => hf j), sum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    rw [smul_apply]
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hzero : fderiv ℝ (f j) x (basisVec i) = 0 :=
      (coordDeriv_sinArgument z R k i j x).trans (ite_eq_right hji.symm)
    rw [hzero, smul_zero]
  have hcos := (Real.hasDerivAt_cos (sineArgument z R k i x)).comp_hasFDerivAt x
    (hasFDerivAt_sineArgument z R k i x)
  let a := Real.sqrt (2 / R) ^ d * cellpairSineFrequency R (k i)
  unfold euclideanCoordSecondDeriv
  rw [coordDeriv_sineMode]
  change fderiv ℝ ((fun y => a * P y) * (Real.cos ∘ sineArgument z R k i)) x (basisVec i) = _
  rw [((hPd.hasFDerivAt.const_mul a).mul hcos).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    hPzero, mul_zero, add_zero, ContinuousLinearMap.proj_apply, basisVec_apply,
    ↓reduceIte, mul_one]
  have hprod : P x * f i x = ∏ j : Fin d, f j x :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  unfold cellpairDirichletSine
  change _ = -(cellpairSineFrequency R (k i) ^ 2) * (Real.sqrt (2 / R) ^ d * (∏ j : Fin d, f j x))
  rw [← hprod]
  dsimp only [a, f]
  ring

/-- The cube sine mode is smooth as a function on the whole ambient space. -/
theorem contDiff_cellpair_dirichlet_sine (z : Vec d) (R : ℝ) (k : Fin d → ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (cellpairDirichletSine z R k) := by
  unfold cellpairDirichletSine
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact Real.contDiff_sin.comp (by unfold sineArgument; fun_prop)

/-- The tensor-product sine mode solves the classical Laplacian eigenvalue equation. -/
theorem neg_laplacian_cellpair_dirichlet_sine (z : Vec d) (R : ℝ) (k : Fin d → ℕ) (x : Vec d) :
    -euclideanCoordLaplacian (cellpairDirichletSine z R k) x =
      cellpairDirichletEigenvalue R k * cellpairDirichletSine z R k x := by
  simp only [euclideanCoordLaplacian, coordSecondDeriv_sineMode, neg_mul, Finset.sum_neg_distrib,
    neg_neg, ← Finset.sum_mul]
  congr 1
  simp only [cellpairDirichletEigenvalue, cellpairSineFrequency, div_eq_mul_inv, mul_pow, inv_pow, Finset.sum_mul, Finset.mul_sum]

/-- The sine mode vanishes on either face perpendicular to any coordinate axis. -/
theorem cellpair_dirichlet_sine_eq_zero_of_face (z : Vec d) {R : ℝ} (hR : 0 < R)
    (k : Fin d → ℕ) (x : Vec d) (i : Fin d) (hx : x i = z i - R / 2 ∨ x i = z i + R / 2) :
    cellpairDirichletSine z R k x = 0 := by
  have hangle : sineArgument z R k i x = 0 ∨ sineArgument z R k i x = (k i : ℝ) * Real.pi := by
    rcases hx with hx | hx
    · left
      simp [sineArgument, hx]
    · right
      rw [sineArgument, hx, show z i + R / 2 - (z i - R / 2) = R by ring, cellpairSineFrequency,
        div_mul_cancel₀ _ hR.ne', mul_comm]
  have hzero : Real.sin (sineArgument z R k i x) = 0 := by
    rcases hangle with h | h
    · rw [h, Real.sin_zero]
    · rw [h, Real.sin_nat_mul_pi]
  unfold cellpairDirichletSine
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]

/-- Every positive multi-index has eigenvalue at least the first Dirichlet eigenvalue. -/
theorem cellpair_dirichlet_eigenvalue_lower_bound (R : ℝ) {k : Fin d → ℕ}
    (hk : ∀ i, 0 < k i) :
    (d : ℝ) * Real.pi ^ 2 / R ^ 2 ≤ cellpairDirichletEigenvalue R k := by
  have hsum : (d : ℝ) ≤ ∑ i : Fin d, (k i : ℝ) ^ 2 := by
    calc
      _ = ∑ _ : Fin d, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        have h : (1 : ℝ) ≤ k i := by exact_mod_cast hk i
        nlinarith only [h, sq_nonneg ((k i : ℝ) - 1)]
  unfold cellpairDirichletEigenvalue
  rw [mul_comm (d : ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)) (sq_nonneg _)

end SpontaneousStochasticity.Cellpair
