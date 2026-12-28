module

public import SpontaneousStochasticity.Interfaces.Dirmean
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # A smooth nonnegative partition on the cell lattice -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization Interfaces.Dirmean

private noncomputable def partitionFactor (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x + 3 / 2) - Real.smoothTransition (2 * x - 1 / 2)

private theorem partitionFactor_smooth : ContDiff ℝ (⊤ : ℕ∞) partitionFactor := by
  unfold partitionFactor
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => 2 * x + 3 / 2) := by fun_prop
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => 2 * x - 1 / 2) := by fun_prop
  exact (Real.smoothTransition.contDiff.comp hf).sub (Real.smoothTransition.contDiff.comp hg)

private theorem partitionFactor_nonneg (x : ℝ) : 0 ≤ partitionFactor x :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

private theorem partitionFactor_zero {x : ℝ} (hx : x ∉ Set.Icc (-(3 / 4) : ℝ) (3 / 4)) :
    partitionFactor x = 0 := by
  unfold partitionFactor
  by_cases h : x < -(3 / 4)
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]),
      Real.smoothTransition.zero_of_nonpos (by linarith only [h]), sub_self]
  · have hh : 3 / 4 < x := lt_of_not_ge (fun hb => hx ⟨le_of_not_gt h, hb⟩)
    rw [Real.smoothTransition.one_of_one_le (by linarith only [hh]),
      Real.smoothTransition.one_of_one_le (by linarith only [hh]), sub_self]

private theorem partitionFactor_two (x : ℝ) :
    ∑ k ∈ ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ), partitionFactor (x - (k : ℝ)) = 1 := by
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  rw [Finset.sum_pair (show ⌊x⌋ ≠ ⌊x⌋ + 1 by omega)]
  simp only [partitionFactor, Int.cast_add, Int.cast_one]
  rw [Real.smoothTransition.one_of_one_le (by linarith only [hl]),
    Real.smoothTransition.zero_of_nonpos
      (show 2 * (x - (↑⌊x⌋ + 1)) - 1 / 2 ≤ 0 by linarith only [hu]),
    show 2 * (x - (↑⌊x⌋ + 1)) + 3 / 2 = 2 * (x - ↑⌊x⌋) - 1 / 2 by ring]
  ring

private theorem partitionFactor_zero_outside (x : ℝ) (k : ℤ)
    (hk : k ∉ ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ)) : partitionFactor (x - (k : ℝ)) = 0 := by
  have hkl : k ≠ ⌊x⌋ := fun h => hk (h ▸ Finset.mem_insert_self _ _)
  have hku : k ≠ ⌊x⌋ + 1 := fun h => hk (Finset.mem_insert_of_mem (by simp only [h, Finset.mem_singleton]))
  apply partitionFactor_zero
  intro h
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  by_cases hh : k ≤ ⌊x⌋ - 1
  · have he : (k : ℝ) ≤ (⌊x⌋ : ℝ) - 1 := by exact_mod_cast hh
    linarith only [he, hl, h.2]
  · have he : (⌊x⌋ : ℝ) + 2 ≤ (k : ℝ) := by
      exact_mod_cast (show ⌊x⌋ + 2 ≤ k by omega)
    linarith only [he, hu, h.1]

private noncomputable def unitPartitionBump {d : ℕ} (x : Vec d) : ℝ :=
  ∏ i : Fin d, partitionFactor (x i)

private theorem unitPartitionBump_smooth (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (unitPartitionBump (d := d)) := by
  unfold unitPartitionBump
  apply contDiff_prod
  intro i _
  exact partitionFactor_smooth.comp (contDiff_apply ℝ ℝ i)

private theorem unitPartitionBump_nonneg {d : ℕ} (x : Vec d) : 0 ≤ unitPartitionBump x :=
  Finset.prod_nonneg (fun _ _ => partitionFactor_nonneg _)

private theorem unitPartitionBump_tsupport (d : ℕ) :
    tsupport (unitPartitionBump (d := d)) ⊆
      Set.Icc (fun _ => -(3 / 4 : ℝ)) (fun _ => 3 / 4) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  constructor
  · intro i
    by_contra! h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i)
      (partitionFactor_zero (fun hh => (not_le_of_gt h) hh.1)))
  · intro i
    by_contra! h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i)
      (partitionFactor_zero (fun hh => (not_le_of_gt h) hh.2)))

private theorem unitPartitionBump_sum {d : ℕ} (x : Vec d) :
    ∑' l : Fin d → ℤ, unitPartitionBump (x - (fun i => (l i : ℝ))) = 1 := by
  classical
  let S : Fin d → Finset ℤ := fun i => {⌊x i⌋, ⌊x i⌋ + 1}
  rw [tsum_eq_sum (L := .unconditional _) (s := Fintype.piFinset S)]
  · simp only [unitPartitionBump, Pi.sub_apply]
    rw [← Finset.prod_univ_sum S (fun i (k : ℤ) => partitionFactor (x i - (k : ℝ)))]
    simp only [S, partitionFactor_two, Finset.prod_const_one]
  · intro l hl
    have hex : ∃ i, l i ∉ S i := by
      by_contra! h
      exact hl (Fintype.mem_piFinset.mpr h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (partitionFactor_zero_outside (x i) (l i) hi)

private theorem unitPartitionBump_bounds (d : ℕ) :
    ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧ ∀ x : Vec d,
      |unitPartitionBump x| ≤ B ∧
        ‖HilbertVec.ofVec (fun i => fderiv ℝ unitPartitionBump x (basisVec i))‖ ≤ G := by
  let D : Vec d → HilbertVec d :=
    fun x => HilbertVec.ofVec (fun i => fderiv ℝ unitPartitionBump x (basisVec i))
  have hs := unitPartitionBump_smooth d
  have hc : HasCompactSupport (unitPartitionBump (d := d)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (unitPartitionBump_tsupport d)
  have hD : Continuous D := by
    have hF : Continuous (fderiv ℝ (unitPartitionBump (d := d))) :=
      hs.continuous_fderiv (by simp)
    exact (HilbertVec.ofVecL d).continuous.comp
      (continuous_pi fun i => hF.clm_apply continuous_const)
  have hDc : HasCompactSupport D := by
    apply hc.mono'
    intro x hx
    by_contra h
    apply hx
    change HilbertVec.ofVec (fun i => fderiv ℝ unitPartitionBump x (basisVec i)) = 0
    rw [fderiv_of_notMem_tsupport ℝ h]
    exact (HilbertVec.ofVecL d).map_zero
  obtain ⟨B, hB⟩ := hs.continuous.bounded_above_of_compact_support hc
  obtain ⟨G, hG⟩ := hD.bounded_above_of_compact_support hDc
  exact ⟨B, G, (norm_nonneg _).trans (hB 0), (norm_nonneg _).trans (hG 0),
    fun x => ⟨by simpa only [Real.norm_eq_abs] using hB x, hG x⟩⟩

/-- Smooth cell partitions exist with one value and scaled-gradient bound
at every integer side-length scale. -/
theorem exists_dirichlet_cell_bump (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℤ, ∃ ψ : Vec d → ℝ, isDirichletCellBump j C ψ := by
  obtain ⟨B, G, hB, hG, hbound⟩ := unitPartitionBump_bounds d
  refine ⟨B + 3 * G + 1, by positivity, fun j => ?_⟩
  let a := (3 : ℝ) ^ (j - 1)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hj : (3 : ℝ) ^ j = 3 * a := by
    dsimp only [a]
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
    ring
  let ψ : Vec d → ℝ := fun x => unitPartitionBump (a⁻¹ • x)
  have hc : HasCompactSupport (unitPartitionBump (d := d)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (unitPartitionBump_tsupport d)
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => a⁻¹ • x) := by fun_prop
  refine ⟨ψ, (unitPartitionBump_smooth d).comp hm,
    hc.comp_homeomorph (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')), ?_,
    fun x => unitPartitionBump_nonneg (a⁻¹ • x), ?_, ?_⟩
  · have hsupport : tsupport ψ ⊆ Set.Icc
        (fun _ => -(3 / 4 : ℝ) * a) (fun _ => (3 / 4 : ℝ) * a) := by
      apply closure_minimal _ isClosed_Icc
      intro x hx
      have hh := unitPartitionBump_tsupport d (subset_tsupport _ (show
        a⁻¹ • x ∈ Function.support unitPartitionBump from hx))
      constructor
      · intro i
        have h := hh.1 i
        change -(3 / 4 : ℝ) ≤ a⁻¹ * x i at h
        rw [mul_comm, ← div_eq_mul_inv] at h
        exact (le_div_iff₀ ha).mp h
      · intro i
        have h := hh.2 i
        change a⁻¹ * x i ≤ 3 / 4 at h
        rw [mul_comm, ← div_eq_mul_inv] at h
        exact (div_le_iff₀ ha).mp h
    intro x hx i _
    have hh := hsupport hx
    have hl := hh.1 i
    have hu := hh.2 i
    change 0 - (2 / 3 * (3 : ℝ) ^ j) / 2 < x i ∧ x i < 0 + (2 / 3 * (3 : ℝ) ^ j) / 2
    rw [hj]
    constructor <;> linarith only [hl, hu, ha]
  · intro x
    refine (tsum_congr fun l => ?_).trans (unitPartitionBump_sum (a⁻¹ • x))
    change unitPartitionBump (a⁻¹ • (x - a • fun i => (l i : ℝ))) = _
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  · have hv (x : Vec d) : |ψ x| ≤ B := (hbound (a⁻¹ • x)).1
    have hg (x : Vec d) :
        ‖HilbertVec.ofVec (fun i => fderiv ℝ ψ x (basisVec i))‖ ≤ a⁻¹ * G := by
      change ‖HilbertVec.ofVec (fun i => fderiv ℝ (fun y => unitPartitionBump (a⁻¹ • y))
        x (basisVec i))‖ ≤ _
      rw [fderiv_comp_smul]
      change ‖(HilbertVec.ofVecL d) (a⁻¹ •
        (fun i => fderiv ℝ unitPartitionBump (a⁻¹ • x) (basisVec i)))‖ ≤ _
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha.le)]
      exact mul_le_mul_of_nonneg_left (hbound (a⁻¹ • x)).2 (inv_nonneg.mpr ha.le)
    refine (add_le_add (iSup_le fun x => ENNReal.ofReal_le_ofReal (hv x))
      (mul_le_mul_right (iSup_le fun x => ENNReal.ofReal_le_ofReal (hg x)) _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), hj,
      show 3 * a * (a⁻¹ * G) = 3 * G by field_simp, ← ENNReal.ofReal_add hB (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

end SpontaneousStochasticity.Dirmean
