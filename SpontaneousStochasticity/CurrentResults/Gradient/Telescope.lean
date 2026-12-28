module

public import SpontaneousStochasticity.Cellpair.ProjectionPairing
import SpontaneousStochasticity.Cellpair.OpenTelescope
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Summing the gradient pairing from a prescribed depth -/

public section

namespace SpontaneousStochasticity.CurrentResults.Gradient

open Cellpair Homogenization MeasureTheory Filter
open scoped Topology

variable {d : ℕ}

private theorem first_pairing (Q : Homogenization.TriadicCube d) (m : ℕ)
    (F G : Vec d → Vec d) (hG : MemVectorL2 (openCubeSet Q) G) :
    (∫ x in openCubeSet Q, vecDot (cubeProjectionVec Q m F x) (cubeProjectionVec Q m G x)) =
      ∫ x in openCubeSet Q, vecDot (cubeProjectionVec Q m F x) (G x) := by
  have h := integral_cellpair_projection_residual_eq_zero Q m F G hG
  have he (x : Vec d) : vecDot (cubeProjectionVec Q m F x) (G x - cubeProjectionVec Q m G x) =
      vecDot (cubeProjectionVec Q m F x) (G x) -
      vecDot (cubeProjectionVec Q m F x) (cubeProjectionVec Q m G x) := by
    simp only [sub_eq_add_neg, vecDot_add_right, vecDot_neg_right]
  simp_rw [he] at h
  have hf := memVectorL2_cellpair_projection Q m F
  rw [integral_sub (f := fun x => vecDot (cubeProjectionVec Q m F x) (G x))
    (g := fun x => vecDot (cubeProjectionVec Q m F x) (cubeProjectionVec Q m G x))
    (integrableOn_vecDot_of_memVectorL2 hf hG)
    (integrableOn_vecDot_of_memVectorL2 hf (memVectorL2_cellpair_projection Q m G))] at h
  exact (sub_eq_zero.mp h).symm

private theorem geometric_bound {p q E T B L : ℝ} {A : ℕ → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p * q < 1)
    (hB : |B| ≤ E * T) (hA : ∀ n : ℕ, |A n| ≤ E * p ^ (n + 1) * (T * q ^ n))
    (ht : Tendsto (fun N => B + ∑ n ∈ Finset.range N, A n) atTop (𝓝 L)) :
    |L| ≤ (1 + p * (1 - p * q)⁻¹) * E * T := by
  have hs := (hasSum_geometric_of_lt_one (mul_nonneg hp hq) hpq).mul_left (E * p * T)
  have ht' := hs.tendsto_sum_nat.const_add (E * T)
  have hl : Tendsto (fun N => |B + ∑ n ∈ Finset.range N, A n|) atTop (𝓝 |L|) :=
    continuous_abs.continuousAt.tendsto.comp ht
  refine (le_of_tendsto_of_tendsto hl ht' (Eventually.of_forall fun N => ?_)).trans_eq (by ring)
  refine (abs_add_le _ _).trans (add_le_add hB ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  apply Finset.sum_le_sum
  intro n _
  exact (hA n).trans_eq (by rw [pow_succ, mul_pow]; ring)

/-- If projection growth is slower than test approximation, the pairing bound
depends only on the two geometric ratios and the bounds at the starting depth. -/
theorem pairing_from_depth (Q : Homogenization.TriadicCube d) (m : ℕ)
    {F G : Vec d → Vec d} (hF : MemVectorL2 (openCubeSet Q) F)
    (hG : MemVectorL2 (openCubeSet Q) G) {E T p q : ℝ}
    (hE : 0 ≤ E) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p * q < 1)
    (hproj : ∀ n : ℕ, ‖toHilbertVectorL2OfVecField
        (memVectorL2_cellpair_projection Q (m + n) F)‖ ≤ E * p ^ n)
    (hnorm : ‖toHilbertVectorL2OfVecField hG‖ ≤ T)
    (hres : ∀ n : ℕ, ‖toHilbertVectorL2OfVecField
        (hG.sub (memVectorL2_cellpair_projection Q (m + n) G))‖ ≤ T * q ^ n) :
    |∫ x in openCubeSet Q, vecDot (F x) (G x)| ≤ (1 + p * (1 - p * q)⁻¹) * E * T := by
  let U := openCubeSet Q
  let B := ∫ x in U, vecDot (cubeProjectionVec Q m F x) (cubeProjectionVec Q m G x)
  let A (n : ℕ) := ∫ x in U, vecDot (cubeProjectionVec Q (m + n + 1) F x)
    (G x - cubeProjectionVec Q (m + n) G x)
  have hB : |B| ≤ E * T := by
    dsimp only [B, U]
    rw [first_pairing Q m F G hG]
    have h0 := hproj 0
    rw [Nat.add_zero, pow_zero, mul_one] at h0
    exact (abs_integral_cellpair_vecDot_le (memVectorL2_cellpair_projection Q m F) hG).trans
      (mul_le_mul h0 hnorm (norm_nonneg _) hE)
  have hA (n : ℕ) : |A n| ≤ E * p ^ (n + 1) * (T * q ^ n) :=
    (abs_integral_cellpair_vecDot_le (memVectorL2_cellpair_projection Q (m + n + 1) F)
      (hG.sub (memVectorL2_cellpair_projection Q (m + n) G))).trans
      (mul_le_mul (hproj (n + 1)) (hres n) (norm_nonneg _) (by positivity))
  apply geometric_bound hp hq hpq hB hA
  have ht := tendsto_cellpair_telescope_on_union Q m (descendantsAtDepth Q m) (fun _ hx => hx) hF hG
  have hU := ae_eq_openCubeSet_iUnion_cellpair_descendants Q m
  rw [setIntegral_congr_set hU]
  refine ht.congr ?_
  intro N
  rw [← setIntegral_congr_set hU]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [← setIntegral_congr_set hU]
  exact integral_cellpair_projection_increment_eq_residual Q (m + n) F G hG

end SpontaneousStochasticity.CurrentResults.Gradient
