module

public import SpontaneousStochasticity.CoarseObservables.Model
public import Algsuperdiff.Section3.Observable.CutoffHomogenizationError
import Algsuperdiff.Frozen.Section3.InductionBounds

/-! # Exponential tail of the cutoff defect at its own scale -/

public section

namespace SpontaneousStochasticity.DefectTail

open MeasureTheory Homogenization IndependentSums
open Algsuperdiff.Section3
open SpontaneousStochasticity.CoarseObservables

private theorem upperTail_gammaSigma {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ A t : ℝ} {Y : Ω → ℝ}
    (hσ : 0 < σ) (h : IsBigOWith μ (gammaSigma σ) Y A) (ht : 0 < t) :
    μ.real (upperTailEvent Y (A * t)) ≤ Real.exp 1 * Real.exp (-(t ^ σ)) := by
  by_cases hlarge : 1 ≤ t
  · have hb := h hlarge
    rw [gammaSigma_inv] at hb
    rw [← Real.exp_add]
    exact hb.trans (Real.exp_le_exp.mpr (by linarith))
  · have hsmall : t ^ σ ≤ 1 := Real.rpow_le_one ht.le (le_of_not_ge hlarge) hσ.le
    rw [← Real.exp_add]
    calc
      _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)
      _ = 1 := by simp
      _ ≤ _ := Real.one_le_exp_iff.mpr (by linarith)

private theorem twoTerm_cutoff_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {K c γ r : ℝ}
    (hK : 0 < K) (hγ : 0 < γ) (hr : 0 < r)
    (h : Probability.IsTwoTermBigOWith μ (gammaSigma 2) (gammaSigma (1 / 2))
      X (K * Real.sqrt γ) (Real.exp (-(c / γ)))) :
    μ.real {ω | 2 * r < X ω} ≤
      2 * Real.exp 1 * Real.exp (-(min (r ^ 2 / K ^ 2) (c * Real.sqrt r / 2) / γ)) := by
  obtain ⟨Y, Z, _, _, _, _, _, _, _, hXZ, hY, hZ⟩ := h
  let t := r / (K * Real.sqrt γ)
  let u := r / Real.exp (-(c / γ))
  have hKγ : 0 < K * Real.sqrt γ := mul_pos hK (Real.sqrt_pos.2 hγ)
  have ht : 0 < t := div_pos hr hKγ
  have hu : 0 < u := div_pos hr (Real.exp_pos _)
  have ht_eq : (K * Real.sqrt γ) * t = r := mul_div_cancel₀ _ hKγ.ne'
  have hu_eq : Real.exp (-(c / γ)) * u = r := mul_div_cancel₀ _ (Real.exp_pos _).ne'
  have hbY := upperTail_gammaSigma (by norm_num) hY ht
  have hbZ := upperTail_gammaSigma (by norm_num) hZ hu
  rw [ht_eq] at hbY
  rw [hu_eq] at hbZ
  have hsub : {ω | 2 * r < X ω} ⊆ upperTailEvent Y r ∪ upperTailEvent Z r := by
    intro ω hω
    by_contra hn
    have hYn : Y ω ≤ r := le_of_not_gt fun hy => hn (Or.inl hy)
    have hZn : Z ω ≤ r := le_of_not_gt fun hz => hn (Or.inr hz)
    have hX := hXZ ω
    change 2 * r < X ω at hω
    linarith only [hYn, hZn, hX, hω]
  have htp : t ^ (2 : ℝ) = (r ^ 2 / K ^ 2) / γ := by
    rw [Real.rpow_two]
    dsimp only [t]
    rw [div_pow, mul_pow, Real.sq_sqrt hγ.le, div_div]
  have hup : c * Real.sqrt r / 2 / γ ≤ u ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    dsimp only [u]
    rw [Real.exp_neg, div_inv_eq_mul, Real.sqrt_mul hr.le,
      Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
    rw [show c / γ * (1 / 2 : ℝ) = c / γ / 2 by ring]
    have he : c / γ / 2 ≤ Real.exp (c / γ / 2) := by
      linarith only [Real.add_one_le_exp (c / γ / 2)]
    calc
      _ = Real.sqrt r * (c / γ / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
  let a := min (r ^ 2 / K ^ 2) (c * Real.sqrt r / 2)
  have h1 : a / γ ≤ t ^ (2 : ℝ) := by
    rw [htp]
    exact div_le_div_of_nonneg_right (min_le_left _ _) hγ.le
  have h2 : a / γ ≤ u ^ (1 / 2 : ℝ) :=
    (div_le_div_of_nonneg_right (min_le_right _ _) hγ.le).trans hup
  calc
    _ ≤ μ.real (upperTailEvent Y r ∪ upperTailEvent Z r) :=
      measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real (upperTailEvent Y r) + μ.real (upperTailEvent Z r) :=
      measureReal_union_le _ _
    _ ≤ Real.exp 1 * Real.exp (-(t ^ (2 : ℝ))) +
        Real.exp 1 * Real.exp (-(u ^ (1 / 2 : ℝ))) := add_le_add hbY hbZ
    _ ≤ _ := by
      have hy := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h1))
        (Real.exp_pos 1).le
      have hz := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h2))
        (Real.exp_pos 1).le
      change _ ≤ 2 * Real.exp 1 * Real.exp (-(a / γ))
      linarith only [hy, hz]

/-- The own-scale bound on ABK's cutoff convergence carrier. The test level
is twice the per-witness threshold, and the constants precede the shell law,
viscosity, and cutoff. -/
theorem cutoff_own_scale_defect_tail (d : ℕ) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ γ₀ κ : ℝ, 0 < γ₀ ∧ 0 < κ ∧ ∀ r : ℝ, 0 < r →
      ∃ a : ℝ, 0 < a ∧ (r ≤ 1 → κ * r ^ 2 ≤ a) ∧
      ∀ {γ : ℝ}, γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ),
        let M := cutoffABKModel P hP ν
        (Cutoff.cutoffSampleLaw M).toMeasure.real
          {ω | 2 * r < Observable.cutoffHomogenizationError M m
            ⟨1 / 32, by norm_num⟩ ω} ≤ 2 * Real.exp 1 * Real.exp (-(a / γ)) := by
  obtain ⟨C, hC, hABK⟩ := Algsuperdiff.Frozen.Section3.induction_bounds d
  let K := C * cstar⁻¹ * (1 / 32 : ℝ)⁻¹
  let c := C⁻¹ * cstar ^ 3
  have hK : 0 < K := by dsimp [K]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  let κ := min (K ^ 2)⁻¹ (c / 2)
  refine ⟨min (1 / 256) ((C⁻¹) ^ 10 * cstar ^ 10), κ,
    lt_min (by norm_num) (by positivity), lt_min (by positivity) (by positivity), ?_⟩
  intro r hr
  refine ⟨min (r ^ 2 / K ^ 2) (c * Real.sqrt r / 2),
    lt_min (by positivity) (by positivity), ?_, ?_⟩
  · intro hr₁
    have hrsq : r ^ 2 ≤ r := by
      simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hr₁ hr.le
    have hrsqrt : r ≤ Real.sqrt r := by
      rw [Real.sqrt_eq_rpow]
      exact Real.self_le_rpow_of_le_one hr.le hr₁ (by norm_num)
    apply le_min
    · calc
        κ * r ^ 2 ≤ (K ^ 2)⁻¹ * r ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg r)
        _ = _ := by rw [div_eq_mul_inv, mul_comm]
    · calc
        κ * r ^ 2 ≤ (c / 2) * r ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg r)
        _ ≤ (c / 2) * Real.sqrt r :=
          mul_le_mul_of_nonneg_left (hrsq.trans hrsqrt) (by positivity)
        _ = _ := by ring
  intro γ hγ P hP ν m
  let M := cutoffABKModel P hP ν
  have hcs : Disorder.cstar M = cstar := cutoffABKModel_cstar P hP ν
  have hreg : M.gamma ≤ (C⁻¹) ^ 10 * (Disorder.cstar M) ^ 10 := by
    rw [hcs]
    exact hγ.trans (min_le_right _ _)
  have hs : (1 / 32 : ℝ) ∈ Set.Icc (8 * M.gamma) 1 := by
    refine ⟨?_, by norm_num⟩
    have hh : γ ≤ 1 / 256 := hγ.trans (min_le_left _ _)
    change 8 * γ ≤ 1 / 32
    linarith only [hh]
  have h := (hABK M hreg).1 m (1 / 32) hs
  rw [hcs] at h
  have hγpos : 0 < γ := M.shellPrefix.gamma_pos
  apply twoTerm_cutoff_tail hK hγpos hr
  rw [show c / γ = C⁻¹ * cstar ^ 3 * M.gamma⁻¹ by
    change c / γ = c * γ⁻¹
    exact div_eq_mul_inv _ _]
  exact h

end SpontaneousStochasticity.DefectTail
