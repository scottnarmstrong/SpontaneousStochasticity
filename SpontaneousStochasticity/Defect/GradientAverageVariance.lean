module

public import SpontaneousStochasticity.Defect.VectorVariance
public import Homogenization.Besov.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Variance of the finite-range descendant gradient average -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization MeasureTheory

/-- Coordinatewise descendant averaging preserves square integrability. -/
theorem finiteCutoff_memLp_gradient_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} (Q : TriadicCube d) (j : ℕ) (X : TriadicCube d → Ω → Vec d)
    (hX : ∀ R ∈ descendantsAtDepth Q j, MemLp (X R) 2 μ) :
    MemLp (fun ω i => descendantsAverage Q j (fun R => X R ω i)) 2 μ := by
  apply MemLp.of_eval
  intro i
  have hh := memLp_finsetSum' (descendantsAtDepth Q j) (fun R hR => (hX R hR).eval i)
  simpa only [descendantsAverage, Finset.sum_apply] using
    hh.const_mul (((descendantsAtDepth Q j).card : ℝ)⁻¹)

/-- Equal means on a tile level give a variance bound for the average
with the factor (K_d 3^{-dj}). -/
theorem finiteCutoff_gradient_average_variance {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
    (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
    (Q : TriadicCube d) (j : ℕ) (hr : r ≤ Q.scale - (j : ℤ))
    (X : TriadicCube d → ShellSequence d → Vec d)
    (hlocal : ∀ R ∈ descendantsAtDepth Q j, ∃ Y : ShellSequence d → Vec d,
      @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet R)) _ Y ∧
        X R =ᵐ[P.toMeasure] Y)
    (hX : ∀ R ∈ descendantsAtDepth Q j, MemLp (X R) 2 P.toMeasure)
    (m : Vec d) (hm : ∀ R ∈ descendantsAtDepth Q j, (∫ ω, X R ω ∂P.toMeasure) = m)
    {V : ℝ} (hV : ∀ R ∈ descendantsAtDepth Q j, (∫ ω, vecNormSq (X R ω) ∂P.toMeasure) ≤ V) :
    let W := fun ω => vecNormSq ((fun i => descendantsAverage Q j (fun R => X R ω i)) - m)
    Integrable W P.toMeasure ∧
      (∫ ω, W ω ∂P.toMeasure) ≤ ((Nat.ceil (Real.sqrt (d : ℝ)) : ℝ) + 1) ^ d *
        (3 : ℝ) ^ (-(d : ℝ) * (j : ℝ)) * V := by
  intro W
  let T := descendantsAtDepth Q j
  let N := (T.card : ℝ)
  let K := ((Nat.ceil (Real.sqrt (d : ℝ)) : ℝ) + 1) ^ d
  let S := fun ω => ∑ R ∈ T, (X R ω - ∫ w, X R w ∂P.toMeasure)
  have hN : 0 < N := by
    dsimp only [N, T]
    exact_mod_cast (descendantsAtDepth_nonempty Q j).card_pos
  have hv := finiteCutoff_centered_tile_vector_sq hκ hr T
    (fun _ hR => scale_eq_sub_of_mem_descendantsAtDepth hR) X hlocal hX
  have he (ω : ShellSequence d) :
      (fun i => descendantsAverage Q j (fun R => X R ω i)) - m = N⁻¹ • S ω := by
    funext i
    change descendantsAverage Q j (fun R => X R ω i) - m i = N⁻¹ * (S ω) i
    have hg : (S ω) i = ∑ R ∈ T, (X R ω i - m i) := by
      simp only [S, Finset.sum_apply, Pi.sub_apply]
      exact Finset.sum_congr rfl fun R hR => by rw [hm R hR]
    rw [hg, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
    change N⁻¹ * (∑ R ∈ T, X R ω i) - m i =
      N⁻¹ * (∑ R ∈ T, X R ω i) - N⁻¹ * (N * m i)
    rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  have hw : W = fun ω => (N⁻¹) ^ 2 * vecNormSq (S ω) := by
    funext ω
    change vecNormSq ((fun i => descendantsAverage Q j (fun R => X R ω i)) - m) = _
    rw [he, vecNormSq_smul]
  rw [hw]
  refine ⟨hv.1.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hs : ∑ R ∈ T, ∫ ω, vecNormSq (X R ω) ∂P.toMeasure ≤ N * V := by
    refine (Finset.sum_le_sum hV).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have heN : N = (3 : ℝ) ^ ((d : ℝ) * (j : ℝ)) := by
    dsimp only [N, T]
    rw [descendantsAtDepth_card, ← pow_mul, Nat.cast_pow, ← Real.rpow_natCast,
      Nat.cast_mul, Nat.cast_ofNat]
  have hi : N⁻¹ = (3 : ℝ) ^ (-(d : ℝ) * (j : ℝ)) := by
    rw [heN, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), neg_mul]
  calc
    _ ≤ (N⁻¹) ^ 2 * (K * (N * V)) := mul_le_mul_of_nonneg_left
      (hv.2.trans (mul_le_mul_of_nonneg_left hs (show 0 ≤ K by dsimp only [K]; positivity))) (sq_nonneg _)
    _ = K * N⁻¹ * V := by field_simp [hN.ne']
    _ = _ := by rw [hi]

end SpontaneousStochasticity.Defect
