module

public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsShellProfile
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Homogenization.Ambient.BlockMatrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Smooth compactly supported profiles for the Gaussian shell -/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set Function
open scoped ContDiff

/-- The product of smooth even bumps with coordinate radii (1/4). -/
@[expose] noncomputable def standardShellProfile (d : ℕ) (x : Vec d) : ℝ :=
  ∏ i, expNegInvGlue (1 / 16 - x i ^ 2)

private theorem standardShellProfile_tsupport_subset_cube (d : ℕ) :
    tsupport (standardShellProfile d) ⊆ {x | ∀ i, |x i| ≤ 1 / 4} := by
  apply closure_minimal
  · intro x hx i
    by_contra! hi
    have hs : (1 : ℝ) / 16 - x i ^ 2 ≤ 0 := by
      rw [← sq_abs]
      nlinarith only [hi, sq_nonneg (|x i| - 1 / 4)]
    have hz : standardShellProfile d x = 0 := by
      unfold standardShellProfile
      exact Finset.prod_eq_zero (Finset.mem_univ i) (expNegInvGlue.zero_of_nonpos hs)
    exact hx hz
  · have he : {x : Vec d | ∀ i, |x i| ≤ 1 / 4} =
        ⋂ i : Fin d, {x : Vec d | |x i| ≤ 1 / 4} := by ext x; simp
    rw [he]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_apply (A := fun _ : Fin d => ℝ) i).abs continuous_const

private theorem vecNorm_le_of_abs_apply_le {d : ℕ} {x : Vec d} {r : ℝ}
    (hr : 0 ≤ r) (hx : ∀ i, |x i| ≤ r) : vecNorm x ≤ Real.sqrt d * r := by
  have hs : vecNorm x ^ 2 ≤ (d : ℝ) * r ^ 2 := by
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot]
    calc
      ∑ i, x i * x i ≤ ∑ _i : Fin d, r ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = _ := by simp
  have hroot := Real.sq_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have ht : (Real.sqrt d * r) ^ 2 = (d : ℝ) * r ^ 2 := by
    rw [mul_pow, hroot]
  rw [← ht] at hs
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hr) hs

private theorem standardShellProfile_signedPerm {d : ℕ} {R : Mat d}
    (hR : IsSignedPermutationMatrix R) (x : Vec d) :
    standardShellProfile d (matVecMul R x) = standardShellProfile d x := by
  obtain ⟨σ, s, hs, hR⟩ := hR
  have hcoord (i : Fin d) : matVecMul R x (σ i) = s i * x i := by
    unfold matVecMul
    rw [Finset.sum_eq_single i]
    · simp [hR]
    · intro j _ hj
      simp [hR, show σ i ≠ σ j from fun h => hj (σ.injective h).symm]
    · simp
  unfold standardShellProfile
  calc
    ∏ j, expNegInvGlue (1 / 16 - matVecMul R x j ^ 2) =
        ∏ i, expNegInvGlue (1 / 16 - matVecMul R x (σ i) ^ 2) :=
      (Equiv.prod_comp σ _).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rcases hs i with hi | hi <;> simp [hcoord, hi]

/-- The explicit product profile is admissible in every positive dimension. -/
theorem isShellProfile_standardShellProfile (d : ℕ) (hd : 0 < d) :
    IsShellProfile d (standardShellProfile d) where
  smooth := by
    unfold standardShellProfile
    apply contDiff_prod
    intro i _
    exact expNegInvGlue.contDiff.comp
      (contDiff_const.sub ((contDiff_apply ℝ ℝ i).pow 2))
  ne_zero := by
    intro h
    have he := congrFun h (0 : Vec d)
    have hp : 0 < standardShellProfile d 0 := by
      apply Finset.prod_pos
      intro i _
      apply expNegInvGlue.pos_of_pos
      norm_num
    exact hp.ne' he
  tsupport_subset := by
    intro x hx
    have hb := vecNorm_le_of_abs_apply_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (standardShellProfile_tsupport_subset_cube d hx)
    have hp : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
    change vecNorm x < Real.sqrt d / 2
    linarith only [hb, hp]
  signedPerm_invariant := fun _ hR x => standardShellProfile_signedPerm hR x

variable {d : ℕ} {psi : Vec d → ℝ}

private theorem isCompact_vecNorm_sublevel (r : ℝ) :
    IsCompact {x : Vec d | vecNorm x ≤ r} := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have h := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).image e.continuous
  convert h using 1
  ext x
  change x ∈ {x | vecNorm x ≤ r} ↔ x ∈ e.toEquiv '' Metric.closedBall 0 r
  rw [Set.mem_image_equiv]
  change vecNorm x ≤ r ↔ dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) 0 ≤ r
  rw [dist_zero_right, vecNorm]

/-- An admissible profile has compact support. -/
theorem hasCompactSupport_shellProfile (hpsi : IsShellProfile d psi) :
    HasCompactSupport psi :=
  (isCompact_vecNorm_sublevel _).of_isClosed_subset (isClosed_tsupport psi)
    (fun x hx => show vecNorm x ≤ Real.sqrt d / 2 from
      (show vecNorm x < Real.sqrt d / 2 from hpsi.tsupport_subset hx).le)

/-- Compactness gives a closed Euclidean ball with radius strictly below the range cutoff. -/
theorem exists_tsupport_radius_lt (hpsi : IsShellProfile d psi) :
    ∃ ρ, ρ < Real.sqrt d / 2 ∧ tsupport psi ⊆ {x | vecNorm x ≤ ρ} := by
  have hn : (tsupport psi).Nonempty := by
    obtain ⟨x, hx⟩ : (support psi).Nonempty := support_nonempty_iff.mpr hpsi.ne_zero
    exact ⟨x, subset_tsupport psi hx⟩
  have hc : Continuous (vecNorm (d := d)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).norm
  obtain ⟨x, hx, hmax⟩ := (hasCompactSupport_shellProfile hpsi).exists_isMaxOn hn
    hc.continuousOn
  exact ⟨vecNorm x, hpsi.tsupport_subset hx, fun _ hy => hmax hy⟩

/-- Admissible profiles are square integrable for Lebesgue measure. -/
theorem memLp_shellProfile (hpsi : IsShellProfile d psi) : MemLp psi 2 volume :=
  hpsi.smooth.continuous.memLp_of_hasCompactSupport (hasCompactSupport_shellProfile hpsi)

end SpontaneousStochasticity.Gaussian
