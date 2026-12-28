module

public import SpontaneousStochasticity.Deductions.Interfaces
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Compression to the triadic cells -/

public section

namespace SpontaneousStochasticity.Deductions.Iterations

open Homogenization MeasureTheory Resolvent Set Filter Interfaces.Smoothrate
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ} {p : ℝ}

/-- The restriction to the ambient cube can only decrease the norm of
a cell indicator normalized using the volume of the whole cell. -/
theorem cell_norm (M : ℕ+) (ell : ℕ) (n : Fin d → Fin (3 ^ ell)) :
    ‖operatorCellIndicator M ell n‖ ≤ 1 := by
  let r := (3 : ℝ) ^ (M : ℕ)
  let δ := (3 : ℝ) ^ (((M : ℕ) : ℤ) - (ell : ℤ))
  let Q := openCube (0 : Vec d) r
  let z : Vec d := fun i => ((n i : ℕ) + (1 / 2 : ℝ)) * δ - r / 2
  let D := openCube z δ
  let m := volume.restrict Q
  let a := (δ ^ d) ^ (-1 / 2 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hm := (killed_openCube_domain z δ).isOpen.measurableSet
  have hv : volume D = ENNReal.ofReal (δ ^ d) := SpontaneousStochasticity.Classical.volume_openCube_side z hδ
  have hfin : m D ≠ ∞ := ne_of_lt ((Measure.restrict_apply_le Q D).trans_lt
    (hv.trans_lt ENNReal.ofReal_lt_top))
  have he : operatorCellIndicator M ell n = indicatorConstLp 2 hm hfin a := by
    apply Lp.ext
    unfold operatorCellIndicator
    refine EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm
    exact MemLp.coeFn_toLp _
  rw [he, norm_indicatorConstLp (by norm_num) (by norm_num), Real.norm_eq_abs,
    abs_of_pos (show 0 < a by unfold a; positivity)]
  have hvol : m.real D ≤ δ ^ d := by
    unfold Measure.real
    exact (ENNReal.toReal_mono (ne_of_eq_of_ne hv ENNReal.ofReal_ne_top)
      (Measure.restrict_apply_le Q D)).trans_eq (by rw [hv, ENNReal.toReal_ofReal (by positivity)])
  rw [ENNReal.toReal_ofNat]
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (measureReal_nonneg) hvol
    (by norm_num : (0 : ℝ) ≤ 1 / 2)) (show 0 ≤ a by unfold a; positivity)).trans
  unfold a
  rw [← Real.rpow_add (by positivity), show (-1 : ℝ) / 2 + 1 / 2 = 0 by norm_num,
    Real.rpow_zero]

/-- At the prescribed mesh, each index of the matrix costs at most
a sixth of the decay exponent. -/
theorem count_cells [NeZero d] (ell i : ℕ)
    (h : (2 : ℝ) ^ (-p * (i : ℝ) / (6 * (d : ℝ))) ≤ (3 : ℝ) ^ (-(ell : ℤ))) :
    (Fintype.card (Fin d → Fin (3 ^ ell)) : ℝ) ≤ (2 : ℝ) ^ (p * i / 6) := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  rw [zpow_neg, zpow_natCast, show -p * (i : ℝ) / (6 * d) = -(p * i / (6 * d)) by ring,
    Real.rpow_neg (by norm_num)] at h
  have hb : (3 : ℝ) ^ ell ≤ (2 : ℝ) ^ (p * i / (6 * d)) :=
    (inv_le_inv₀ (by positivity) (by positivity)).mp h
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  apply (pow_le_pow_left₀ (by positivity) hb d).trans_eq
  rw [← Real.rpow_mul_natCast (by norm_num)]
  congr 1
  field_simp

/-- Cauchy–Schwarz bounds the sum by the square of the number of cells
times the operator error. -/
theorem sum_entries (M : ℕ+) (ell : ℕ) {B : ℝ}
    (S R : ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))) →L[ℝ]
      ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))) (he : dist S R ≤ B) :
    (∑ a : Fin d → Fin (3 ^ ell), ∑ b : Fin d → Fin (3 ^ ell),
      |inner ℝ (operatorCellIndicator M ell a)
        (S (operatorCellIndicator M ell b) - R (operatorCellIndicator M ell b))|) ≤
      (Fintype.card (Fin d → Fin (3 ^ ell)) : ℝ) ^ 2 * B := by
  rw [dist_eq_norm] at he
  let f := @operatorCellIndicator d M ell
  have hb (a b : Fin d → Fin (3 ^ ell)) : |inner ℝ (f a) (S (f b) - R (f b))| ≤ B := by
    have hu := (S - R).le_of_opNorm_le_of_le he (cell_norm M ell b)
    rw [mul_one] at hu
    exact (abs_real_inner_le_norm (f a) ((S - R) (f b))).trans
      ((mul_le_mul (cell_norm M ell a) hu (norm_nonneg _) zero_le_one).trans_eq (one_mul B))
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hb a b).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq, mul_assoc]

theorem mesh_rate [NeZero d] {K : ℝ} (hK : 0 < K) (hp : 0 < p) (ell i : ℕ)
    (hm : (2 : ℝ) ^ (-p * (i : ℝ) / (6 * (d : ℝ))) ≤ (3 : ℝ) ^ (-(ell : ℤ)))
    (ν : Ioi (0 : ℝ)) (hν : ν.1 ≤ (2 : ℝ) ^ (-(i : ℤ))) :
    (Fintype.card (Fin d → Fin (3 ^ ell)) : ℝ) ^ 2 * (K * ν.1 ^ p) ≤
      K * (2 : ℝ) ^ (-p * i / 2) := by
  have ht := Real.rpow_le_rpow ν.2.le hν hp.le
  rw [← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at ht
  push_cast at ht
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (count_cells ell i hm) 2)
    (mul_le_mul_of_nonneg_left ht hK.le) (mul_nonneg hK.le (Real.rpow_nonneg ν.2.le _))
    (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num)]
  calc
    _ = K * (2 : ℝ) ^ (p * i / 6 * (2 : ℕ) + -(i : ℝ) * p) := by
      rw [Real.rpow_add (by norm_num)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      nlinarith [mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) i)]

/-- Half the power suffices for both a global bound and eventual absorption
of the constant in the quarter-power estimate. -/
theorem absorb {C : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (Z : ℕ → ℝ≥0∞)
    (h : ∀ i : ℕ, Z i ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-p * i / 2))) :
    (∀ᶠ i : ℕ in atTop, Z i ≤ ENNReal.ofReal ((2 : ℝ) ^ (-p * i / 4))) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ, Z i ≤ ENNReal.ofReal (B * (2 : ℝ) ^ (-p * i / 4)) := by
  have he (i : ℕ) : (2 : ℝ) ^ (-p * i / 2) =
      (2 : ℝ) ^ (-p * i / 4) * (2 : ℝ) ^ (-p * i / 4) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  constructor
  · have ht := tendsto_pow_atTop_atTop_of_one_lt
      (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity : 0 < p / 4))
    filter_upwards [ht.eventually (eventually_ge_atTop C)] with i hi
    refine (h i).trans (ENNReal.ofReal_le_ofReal ?_)
    change C ≤ ((2 : ℝ) ^ (p / 4)) ^ i at hi
    rw [← Real.rpow_mul_natCast (by norm_num)] at hi
    rw [he, ← mul_assoc]
    apply mul_le_of_le_one_left (by positivity)
    rw [show -p * (i : ℝ) / 4 = -(p / 4 * i) by ring, Real.rpow_neg (by norm_num),
      ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr hi
  · refine ⟨C, hC, fun i => (h i).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hC
    apply mul_le_of_le_one_right (by positivity)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hp.le) (Nat.cast_nonneg _)) (by norm_num))
