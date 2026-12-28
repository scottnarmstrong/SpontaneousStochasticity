module

public import SpontaneousStochasticity.Statements.Defs.OmegaReg
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.Analysis.Calculus.MeanValue

/-! # Bounds for shells on Euclidean balls -/

public section

namespace SpontaneousStochasticity.Model
open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section5.Support
open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

theorem omegaBall_convex (R : ℝ) :
    Convex ℝ {x : Vec d | vecNorm x < R} := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have h := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).linear_preimage e.toLinearMap
  convert h using 1
  ext x
  simp [e, vecNorm, Metric.mem_ball]

private theorem omegaBall_subset_closedBall (R : ℝ) :
    {x : Vec d | vecNorm x < R} ⊆ Metric.closedBall 0 R := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (ShellField.norm_vec_le_vecNorm x).trans hx.le

private theorem omegaBall_bddAbove {R : ℝ} (f : Vec d → ℝ) (hf : Continuous f) :
    BddAbove (Set.range fun x : {x : Vec d | vecNorm x < R} => f x) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact le_trans (le_abs_self _) (hC x.1 (omegaBall_subset_closedBall R x.2))

private theorem omegaBall_lip_bddAbove (j : ShellField d) (R : ℝ) :
    BddAbove (insert 0 {r : ℝ | ∃ x y : {x : Vec d | vecNorm x < R}, x ≠ y ∧
      r = ShellField.matrixDerivativeNorm (j.deriv x.1 - j.deriv y.1) / vecNorm (x.1 - y.1)}) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn
    j.secondDeriv.continuous.continuousOn
  let K : ℝ := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨(d : ℝ) ^ 2 * K, ?_⟩
  rintro r (rfl | ⟨x, y, _, rfl⟩)
  · positivity
  have h := (omegaBall_convex R).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := K)
    (fun z _ => (j.deriv_hasFDerivAt z).hasFDerivWithinAt)
    (fun z hz => (hC z (omegaBall_subset_closedBall R hz)).trans (le_max_left _ _)) y.2 x.2
  have hnorm := (ShellField.matrixDerivativeNorm_le_sq_mul_norm _).trans
    (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (ShellField.norm_vec_le_vecNorm _) hK))
      (sq_nonneg (d : ℝ)))
  apply div_le_of_le_mul₀ (vecNorm_nonneg _) (by positivity)
  rw [← mul_assoc] at hnorm
  exact hnorm

/-- The factor in the paper's shell bound, for derivative order `i`. -/
@[expose] noncomputable def omegaRegWeight (gamma : ℝ) (k : ℕ) (n : ℤ) (i : ℕ) : ℝ :=
  Real.sqrt (1 + (k : ℝ) + n.natAbs) * (3 : ℝ) ^ ((gamma - (i : ℝ)) * (n : ℝ))

theorem omegaRegWeight_nonneg (gamma : ℝ) (k : ℕ) (n : ℤ) (i : ℕ) :
    0 ≤ omegaRegWeight gamma k n i := by
  unfold omegaRegWeight
  positivity

private theorem omegaRegWeight_eq (gamma : ℝ) (k : ℕ) (n : ℤ) (i : ℕ) :
    omegaRegWeight gamma k n i =
      (Real.sqrt (1 + (k : ℝ) + n.natAbs) * (3 : ℝ) ^ (gamma * (n : ℝ))) /
        (3 : ℝ) ^ ((i : ℤ) * n) := by
  unfold omegaRegWeight
  rw [show (gamma - (i : ℝ)) * (n : ℝ) = gamma * (n : ℝ) - (((i : ℤ) * n : ℤ) : ℝ) by
    push_cast; ring, Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_intCast, mul_div_assoc]

private theorem omegaBall_isOpen (R : ℝ) : IsOpen {x : Vec d | vecNorm x < R} := by
  have hc : Continuous (vecNorm (d := d)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.norm
  exact isOpen_lt hc continuous_const

private theorem omegaBall_deriv_lip_iff (j : ShellField d) (R : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x y : {x : Vec d | vecNorm x < R}, x ≠ y →
      ShellField.matrixDerivativeNorm (j.deriv x.1 - j.deriv y.1) / vecNorm (x.1 - y.1) ≤ L)
    (x : Vec d) (hx : vecNorm x < R) : ‖j.secondDeriv x‖ ≤ (d : ℝ) * L := by
  have hC : 0 ≤ (d : ℝ) * L := by positivity
  apply (j.deriv_hasFDerivAt x).le_of_lip' hC
  filter_upwards [(omegaBall_isOpen R).mem_nhds hx] with y hy
  by_cases he : y = x
  · subst y
    change ‖j.deriv x - j.deriv x‖ ≤ (d : ℝ) * L * ‖x - x‖
    rw [sub_self, sub_self, norm_zero, norm_zero, mul_zero]
  have hpos : 0 < vecNorm (y - x) :=
    (norm_pos_iff.mpr (sub_ne_zero.mpr he)).trans_le (ShellField.norm_vec_le_vecNorm _)
  have hq := (div_le_iff₀ hpos).1 (h ⟨y, hy⟩ ⟨x, hx⟩ fun h => he (congrArg Subtype.val h))
  have hs : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (by positivity)
  calc
    ‖j.deriv y - j.deriv x‖ ≤
        Real.sqrt d * ShellField.matrixDerivativeNorm (j.deriv y - j.deriv x) :=
      norm_le_sqrt_dim_mul_matrixDerivativeNorm _
    _ ≤ Real.sqrt d * (L * vecNorm (y - x)) := by gcongr
    _ ≤ Real.sqrt d * (L * (Real.sqrt d * ‖y - x‖)) := by
      gcongr
      exact vecNorm_le_sqrt_dim_mul_norm _
    _ = (Real.sqrt d * Real.sqrt d) * L * ‖y - x‖ := by ring
    _ = _ := by rw [hs]

private theorem omegaBall_valueNorm_le (M : Mat d) :
    matrixOperatorNorm M ≤ (d : ℝ) ^ 2 * ‖M‖ := by
  calc
    matrixOperatorNorm M ≤ ∑ i, ∑ j, |M i j| := by
      simpa only [matrixOperatorNorm_zero, Matrix.zero_apply, sub_zero, zero_add] using
        matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries M 0
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖M‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        simpa only [Real.norm_eq_abs] using Matrix.norm_entry_le_entrywise_sup_norm M
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two]
      ring

/-- The regularity event can be tested using pointwise bounds on the three
continuous derivative coordinates. Dimension constants account for the use of
the ambient norms and for passing between the Hessian and Lipschitz bounds. -/
theorem omegaReg_iff_bounds {gamma : ℝ} {j : ShellSequence d} :
    j ∈ OmegaReg d gamma ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k : ℕ) (n : ℤ) (x : Vec d), vecNorm x < (2 : ℝ) ^ k →
        ‖j n x‖ ≤ C * omegaRegWeight gamma k n 0 ∧
        ‖(j n).deriv x‖ ≤ C * omegaRegWeight gamma k n 1 ∧
        ‖(j n).secondDeriv x‖ ≤ C * omegaRegWeight gamma k n 2 := by
  constructor
  · rintro ⟨A, hA, h⟩
    let C : ℝ := max 1 (d : ℝ)
    have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
    refine ⟨C * A, mul_nonneg hC hA, ?_⟩
    intro k n x hx
    let B := {y : Vec d | vecNorm y < (2 : ℝ) ^ k}
    let V : ℝ := ⨆ y : B, matrixOperatorNorm (j n y.1)
    let D : ℝ := ⨆ y : B, ShellField.matrixDerivativeNorm ((j n).deriv y.1)
    let Q := {r : ℝ | ∃ a b : B, a ≠ b ∧
      r = ShellField.matrixDerivativeNorm ((j n).deriv a.1 - (j n).deriv b.1) /
        vecNorm (a.1 - b.1)}
    let L : ℝ := sSup (insert 0 Q)
    have hv : matrixOperatorNorm (j n x) ≤ V :=
      le_ciSup (omegaBall_bddAbove _ (ShellField.continuous_matrixOperatorNorm.comp
        (j n).1.1.continuous)) ⟨x, hx⟩
    have hd : ShellField.matrixDerivativeNorm ((j n).deriv x) ≤ D :=
      le_ciSup (omegaBall_bddAbove _ (ShellField.matrixDerivativeNorm_continuous.comp
        (j n).deriv.continuous)) ⟨x, hx⟩
    have hL : 0 ≤ L := le_csSup (omegaBall_lip_bddAbove (j n) _) (Set.mem_insert _ _)
    have hV : 0 ≤ V := (matrixOperatorNorm_nonneg _).trans hv
    have hD : 0 ≤ D := (ShellField.matrixDerivativeNorm_nonneg _).trans hd
    have hq (y z : B) (hne : y ≠ z) :
        ShellField.matrixDerivativeNorm ((j n).deriv y.1 - (j n).deriv z.1) /
          vecNorm (y.1 - z.1) ≤ L :=
      le_csSup (omegaBall_lip_bddAbove (j n) _) (Set.mem_insert_of_mem _ ⟨y, z, hne, rfl⟩)
    let W := A * Real.sqrt (1 + (k : ℝ) + n.natAbs) * (3 : ℝ) ^ (gamma * (n : ℝ))
    have hsum : Real.rpow 3 (-gamma * (n : ℝ)) *
        (V + (3 : ℝ) ^ n * D + (3 : ℝ) ^ (2 * n) * L) ≤
          A * Real.sqrt (1 + (k : ℝ) + n.natAbs) := h k n
    rw [neg_mul] at hsum
    change (3 : ℝ) ^ (-(gamma * (n : ℝ))) * _ ≤ _ at hsum
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), mul_comm, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)] at hsum
    have hW (i : ℕ) :
        A * omegaRegWeight gamma k n i = W / (3 : ℝ) ^ ((i : ℤ) * n) := by
      dsimp only [W]
      rw [omegaRegWeight_eq, ← mul_div_assoc, ← mul_assoc]
    have hbV : V ≤ A * omegaRegWeight gamma k n 0 := by
      rw [hW, Nat.cast_zero, zero_mul, zpow_zero, div_one]
      calc
        V ≤ V + (3 : ℝ) ^ n * D + (3 : ℝ) ^ (2 * n) * L := by
          exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
        _ ≤ _ := hsum
    have hbD : D ≤ A * omegaRegWeight gamma k n 1 := by
      rw [hW, Nat.cast_one, one_mul, le_div_iff₀ (by positivity), mul_comm]
      calc
        (3 : ℝ) ^ n * D ≤ V + (3 : ℝ) ^ n * D + (3 : ℝ) ^ (2 * n) * L :=
          (le_add_of_nonneg_left hV).trans (le_add_of_nonneg_right (by positivity))
        _ ≤ _ := hsum
    have hbL : L ≤ A * omegaRegWeight gamma k n 2 := by
      rw [hW, Nat.cast_ofNat, le_div_iff₀ (by positivity), mul_comm]
      exact (le_add_of_nonneg_left (by positivity)).trans hsum
    have htransfer {u M U : ℝ} (hm : 0 ≤ M) (hmC : M ≤ C)
        (hu : 0 ≤ u) (huU : u ≤ U) : M * u ≤ C * U :=
      mul_le_mul hmC huU hu hC
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_assoc, ← one_mul ‖j n x‖]
      exact htransfer zero_le_one (le_max_left _ _) (norm_nonneg _)
        ((norm_le_matrixOperatorNorm _).trans (hv.trans hbV))
    · rw [mul_assoc]
      exact (norm_le_sqrt_dim_mul_matrixDerivativeNorm _).trans
        (htransfer (Real.sqrt_nonneg _) ((sqrt_dim_le_dim d).trans (le_max_right _ _))
          (ShellField.matrixDerivativeNorm_nonneg _) (hd.trans hbD))
    · rw [mul_assoc]
      exact (omegaBall_deriv_lip_iff (j n) _ hL hq x hx).trans
        (htransfer (Nat.cast_nonneg _) (le_max_right _ _) hL hbL)
  · rintro ⟨A, hA, h⟩
    let a : ℝ := (d : ℝ) ^ 2 * A
    have ha : 0 ≤ a := by dsimp [a]; positivity
    refine ⟨3 * a, by positivity, ?_⟩
    intro k n
    let B := {y : Vec d | vecNorm y < (2 : ℝ) ^ k}
    have h₀ : (0 : Vec d) ∈ B := by
      change vecNorm (0 : Vec d) < (2 : ℝ) ^ k
      simp only [vecNorm, WithLp.toLp_zero, norm_zero]
      positivity
    let _ : Nonempty B := ⟨⟨0, h₀⟩⟩
    dsimp only
    have hv : (⨆ x : B, matrixOperatorNorm (j n x.1)) ≤ a * omegaRegWeight gamma k n 0 := by
      apply ciSup_le
      intro x
      rw [mul_assoc]
      exact (omegaBall_valueNorm_le _).trans
        (mul_le_mul_of_nonneg_left (h k n x.1 x.2).1 (sq_nonneg _))
    have hd : (⨆ x : B, ShellField.matrixDerivativeNorm ((j n).deriv x.1)) ≤
        a * omegaRegWeight gamma k n 1 := by
      apply ciSup_le
      intro x
      rw [mul_assoc]
      exact (ShellField.matrixDerivativeNorm_le_sq_mul_norm _).trans
        (mul_le_mul_of_nonneg_left (h k n x.1 x.2).2.1 (sq_nonneg _))
    have hl : sSup (insert 0 {r : ℝ | ∃ x y : B, x ≠ y ∧
        r = ShellField.matrixDerivativeNorm ((j n).deriv x.1 - (j n).deriv y.1) /
          vecNorm (x.1 - y.1)}) ≤ a * omegaRegWeight gamma k n 2 := by
      have hW := omegaRegWeight_nonneg gamma k n 2
      refine csSup_le (Set.insert_nonempty _ _) ?_
      rintro r (rfl | ⟨x, y, _, rfl⟩)
      · positivity
      have hdiff := (omegaBall_convex ((2 : ℝ) ^ k)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ => ((j n).deriv_hasFDerivAt z).hasFDerivWithinAt)
        (fun z hz => (h k n z hz).2.2) y.2 x.2
      apply div_le_of_le_mul₀ (vecNorm_nonneg _) (by positivity)
      calc
        ShellField.matrixDerivativeNorm ((j n).deriv x.1 - (j n).deriv y.1) ≤
            (d : ℝ) ^ 2 * ‖(j n).deriv x.1 - (j n).deriv y.1‖ :=
          ShellField.matrixDerivativeNorm_le_sq_mul_norm _
        _ ≤ (d : ℝ) ^ 2 * (A * omegaRegWeight gamma k n 2 * vecNorm (x.1 - y.1)) := by
          refine mul_le_mul_of_nonneg_left (hdiff.trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (ShellField.norm_vec_le_vecNorm _) (by positivity)
        _ = _ := by dsimp only [a]; ring
    have hW (i : ℕ) :
        (3 : ℝ) ^ ((i : ℤ) * n) * (a * omegaRegWeight gamma k n i) =
          a * (Real.sqrt (1 + (k : ℝ) + n.natAbs) * (3 : ℝ) ^ (gamma * (n : ℝ))) := by
      rw [omegaRegWeight_eq]
      field_simp
    calc
      _ ≤ Real.rpow 3 (-gamma * (n : ℝ)) *
          ((3 : ℝ) ^ ((0 : ℤ) * n) * (a * omegaRegWeight gamma k n 0) +
           (3 : ℝ) ^ ((1 : ℤ) * n) * (a * omegaRegWeight gamma k n 1) +
           (3 : ℝ) ^ ((2 : ℤ) * n) * (a * omegaRegWeight gamma k n 2)) := by
        rw [zero_mul, zpow_zero, one_mul, one_mul]
        gcongr
        exact Real.rpow_nonneg (by norm_num) _
      _ = (3 * a) * Real.sqrt (1 + (k : ℝ) + n.natAbs) := by
        have hW₀ := hW 0
        have hW₁ := hW 1
        have hW₂ := hW 2
        simp only [Nat.cast_zero] at hW₀
        simp only [Nat.cast_one] at hW₁
        simp only [Nat.cast_ofNat] at hW₂
        rw [hW₀, hW₁, hW₂, neg_mul]
        change (3 : ℝ) ^ (-(gamma * (n : ℝ))) * _ = _
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp
        ring

/-- On a dyadic ball, membership gives uniform pointwise bounds on both the shell
and its first derivative in the ambient norms. -/
theorem omegaReg_value_deriv_bound {gamma : ℝ} {j : ShellSequence d}
    (hj : j ∈ OmegaReg d gamma) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (n : ℤ) (x : Vec d), vecNorm x < (2 : ℝ) ^ k →
      ‖j n x‖ ≤ C * Real.sqrt (1 + (k : ℝ) + n.natAbs) *
        (3 : ℝ) ^ (gamma * (n : ℝ)) ∧
      ‖(j n).deriv x‖ ≤ C * Real.sqrt (1 + (k : ℝ) + n.natAbs) *
        (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) := by
  obtain ⟨C, hC, h⟩ := omegaReg_iff_bounds.1 hj
  refine ⟨C, hC, fun k n x hx => ?_⟩
  have h' := h k n x hx
  simpa only [omegaRegWeight, Nat.cast_zero, sub_zero, Nat.cast_one, mul_assoc] using
    And.intro h'.1 h'.2.1

end SpontaneousStochasticity.Model
