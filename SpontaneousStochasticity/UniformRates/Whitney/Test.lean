module

public import SpontaneousStochasticity.UniformRates.Whitney.Regularity
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Localizing a smooth lattice bump to one boundary layer -/

public section

namespace SpontaneousStochasticity.UniformRates.Whitney

open Homogenization Interfaces.Dirmean PairingScaling Set
open scoped ENNReal

variable {d : ℕ} {n : ℤ} {C L : ℝ} {χ : Vec d → ℝ}

/-- The product of a face difference and the translated lattice bump. -/
@[expose] noncomputable def weight (M : ℕ+) (n : ℤ) (χ : Vec d → ℝ) (z x : Vec d) : ℝ :=
  layer M n x * χ (x - z)

theorem bump_mono {D : ℝ} (h : isDirichletCellBump n C χ) (hCD : C ≤ D) :
    isDirichletCellBump n D χ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.trans (ENNReal.ofReal_le_ofReal hCD)⟩

theorem weight_nonneg (h : isDirichletCellBump n C χ) (M : ℕ+) (z x : Vec d) :
    0 ≤ weight M n χ z x :=
  mul_nonneg (face_diff_bounds M n x).1 (h.2.2.2.1 _)

theorem weight_smooth (h : isDirichletCellBump n C χ) (M : ℕ+) (z : Vec d) :
    ContDiff ℝ 1 (weight M n χ z) :=
  (layer_smooth M n).mul ((h.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
    (contDiff_id.sub contDiff_const))

theorem weight_compact (h : isDirichletCellBump n C χ) (M : ℕ+) (z : Vec d) :
    HasCompactSupport (weight M n χ z) :=
  HasCompactSupport.mul_left (f := layer M n) (h.2.1.comp_homeomorph (Homeomorph.subRight z))

theorem weight_support (h : isDirichletCellBump n C χ) (M : ℕ+) (z : Vec d) :
    tsupport (weight M n χ z) ⊆ openCube z (3 ^ n) := by
  intro x hx
  have ht := tsupport_mul_subset_right (f := layer M n) (g := fun w => χ (w - z)) hx
  have hb := h.2.2.1 (tsupport_comp_subset_preimage χ
    (continuous_id.sub (continuous_const (y := z))) ht)
  change x - z ∈ openCube 0 ((2 / 3) * (3 : ℝ) ^ n) at hb
  rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right] at hb
  rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_eq_norm]
  linarith only [hb, zpow_pos (by norm_num : (0 : ℝ) < 3) n]

private theorem bump_bounds (h : isDirichletCellBump n C χ) (hC : 0 < C) (y : Vec d) :
    |χ y| ≤ C ∧ ∀ j, ‖fderiv ℝ χ y (basisVec j)‖ ≤ C / 3 ^ n := by
  have hh := h.2.2.2.2.2
  constructor
  · exact (ENNReal.ofReal_le_ofReal_iff hC.le).mp
      ((le_iSup (fun x => ENNReal.ofReal |χ x|) y).trans (le_self_add.trans hh))
  · intro j
    let v : Vec d := fun i => fderiv ℝ χ y (basisVec i)
    refine ((norm_le_pi_norm v j).trans (HilbertVec.norm_le_norm_ofVec v)).trans ?_
    rw [le_div_iff₀ (by positivity), mul_comm, ← ENNReal.ofReal_le_ofReal_iff hC.le,
      ENNReal.ofReal_mul (by positivity)]
    exact (mul_le_mul_right (le_iSup (fun x => ENNReal.ofReal
      ‖HilbertVec.ofVec (fun i => fderiv ℝ χ x (basisVec i))‖) y) _).trans (le_add_self.trans hh)

private theorem weight_partial (h : isDirichletCellBump n C χ) (hC : 0 < C)
    (M : ℕ+) (z x : Vec d) (hd : ‖fderiv ℝ (layer M n) x‖ ≤ L / 3 ^ n) (j : Fin d) :
    ‖fderiv ℝ (weight M n χ z) x (basisVec j)‖ ≤ (C + C * L) / 3 ^ n := by
  have hc := (h.1.differentiable (by norm_num)) (x - z)
  have ht : HasFDerivAt (fun y => χ (y - z)) (fderiv ℝ χ (x - z)) x :=
    hc.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)
  have hψ : ‖layer M n x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ layer M n x from (face_diff_bounds M n x).1)]
    exact (face_diff_bounds M n x).2
  have hb := bump_bounds h hC (x-z)
  have hl := (fderiv ℝ (layer M n) x).le_opNorm (basisVec j)
  rw [norm_basisVec, mul_one] at hl
  unfold weight
  rw [fderiv_fun_mul ((layer_smooth M n).differentiable (by norm_num) x) ht.differentiableAt,
    ht.fderiv, add_apply, smul_apply, smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs (χ _)]
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hψ).trans (hb.2 j))
    (mul_le_mul hb.1 (hl.trans hd) (norm_nonneg _) hC.le)).trans_eq ?_
  ring

/-- Uniform scaled test size, including the derivative of the layer factor. -/
theorem weight_size (h : isDirichletCellBump n C χ) (hC : 0 < C) (hL : 0 ≤ L)
    (M : ℕ+) (z : Vec d) (hd : ∀ x : Vec d, ‖fderiv ℝ (layer M n) x‖ ≤ L / 3 ^ n) :
    pairingTestSize n (weight M n χ z) ≤ ENNReal.ofReal (C + d * (C + C * L)) := by
  have hv (x : Vec d) : |weight M n χ z x| ≤ C := by
    rw [abs_of_nonneg (weight_nonneg h M z x)]
    exact (mul_le_of_le_one_left (h.2.2.2.1 (x-z)) (face_diff_bounds M n x).2).trans
      ((le_abs_self _).trans (bump_bounds h hC _).1)
  have hg (x : Vec d) :
      euclideanNorm (fun i => fderiv ℝ (weight M n χ z) x (basisVec i)) ≤
        d * ((C + C * L) / 3 ^ n) := by
    rw [euclideanNorm_eq_norm_ofVec]
    refine (HilbertVec.norm_ofVec_le_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_
      (Nat.cast_nonneg d))
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (weight_partial h hC M z x (hd x))
  unfold pairingTestSize
  refine (add_le_add (iSup_le fun x => ENNReal.ofReal_le_ofReal (hv x))
    (mul_le_mul_right (iSup_le fun x => ENNReal.ofReal_le_ofReal (hg x)) _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hC.le (by positivity)]
  congr 1
  field_simp

end SpontaneousStochasticity.UniformRates.Whitney
