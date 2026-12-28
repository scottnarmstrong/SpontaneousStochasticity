module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
public import Algsuperdiff.Section3.Provider.Besov.Carriers
public import Homogenization.Book.Ch05.Theorems.Section53.WeakNormsMaximizer.Basic
import Algsuperdiff.Section3.Provider.Besov.JBoundByBesov
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties
import Homogenization.Deterministic.WeakNormInterfaces.Definitions

/-! # The deterministic recursion on a cube with controlled ellipticity -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book Homogenization.Book.Ch02
open Homogenization.Book.Ch05.Section53.WeakNormsMaximizer
open Algsuperdiff.Section3.Provider.Besov
open CoarseObservables (relativeCoarseEllipticity)

private theorem fc_sum_discounted_sqrt_le {m : ℤ} {k : ℕ} {u U : ℝ} (hu : 0 ≤ u)
    (F : ℤ → ℝ) (hF : ∀ i ∈ Finset.Icc (m - (k : ℤ)) m, F i ≤ U) :
    (∑ i ∈ Finset.Icc (m - (k : ℤ)) m, (3 : ℝ) ^ (-u * ((m - i : ℤ) : ℝ)) *
      Real.sqrt (F i)) ≤ ((k : ℝ) + 1) * Real.sqrt U := by
  calc
    _ ≤ ∑ _i ∈ Finset.Icc (m - (k : ℤ)) m, Real.sqrt U := by
      apply Finset.sum_le_sum
      intro i hi
      have hexp : -u * ((m - i : ℤ) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu)
          (by exact_mod_cast sub_nonneg.mpr (Finset.mem_Icc.mp hi).2)
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp)).trans
        (Real.sqrt_le_sqrt (hF i hi))
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
      have hcard : (m + 1 - (m - (k : ℤ))).toNat = k + 1 := by omega
      rw [hcard, Nat.cast_add, Nat.cast_one]

private theorem fc_ellipticity_remainder_bounds {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {v : ℝ // 0 < v}) {M : ℝ}
    (hM : relativeCoarseEllipticity Q a (1 / 48) s₀ ≤ M) :
    0 ≤ LambdaS Q (1 / 48) a ∧ LambdaS Q (1 / 48) a ≤ (s₀ : ℝ) * M ∧
      0 ≤ ThetaRatio Q (1 / 48) (1 / 48) a ∧ ThetaRatio Q (1 / 48) (1 / 48) a ≤ M ^ 2 ∧
      (s₀ : ℝ) * (lambdaSq Q (1 / 8) (.finite 1) a)⁻¹ ≤ M := by
  let L := LambdaSq Q (1 / 48) (.finite 1) a
  let l := lambdaSq Q (1 / 48) (.finite 1) a
  let c := (s₀ : ℝ)
  have hc : 0 < c := s₀.2
  have hL : 0 ≤ L := LambdaSq_finite_nonneg Q a (by norm_num) (by norm_num)
  have hl : 0 < l := lambdaSq_finite_pos Q a (by norm_num) (by norm_num)
  have hZ : c⁻¹ * L + c * l⁻¹ ≤ M := hM
  have hLM := (le_add_of_nonneg_right (mul_nonneg hc.le (inv_nonneg.mpr hl.le))).trans hZ
  have hlM := (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hc.le) hL)).trans hZ
  have hmp := lambdaSq_finite_mono Q a (by norm_num : (0 : ℝ) < 1 / 48)
    (by norm_num : (1 / 48 : ℝ) < 1 / 8) (by norm_num : (1 : ℝ) ≤ 1)
  have hLM' : L ≤ c * M := by
    have hh := mul_le_mul_of_nonneg_left hLM hc.le
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hh
    exact hh
  refine ⟨hL, hLM', div_nonneg hL hl.le, ?_,
    (mul_le_mul_of_nonneg_left (inv_anti₀ hl hmp) hc.le).trans hlM⟩
  change L / l ≤ M ^ 2
  have he : L / l = (c⁻¹ * L) * (c * l⁻¹) := by
    field_simp [hc.ne', hl.ne']
  rw [he, pow_two]
  exact mul_le_mul hLM hlM (mul_nonneg hc.le (inv_nonneg.mpr hl.le))
    ((mul_nonneg (inv_nonneg.mpr hc.le) hL).trans hLM)

private theorem fc_four_term_sq {X A B U E : ℝ} (hX : 0 ≤ X)
    (hU : 0 ≤ U) (h : X ≤ A * Real.sqrt U + B * E) :
    X ^ 2 ≤ 2 * A ^ 2 * U + 2 * B ^ 2 * E ^ 2 := by
  have hsq := pow_le_pow_left₀ hX h 2
  calc
    _ ≤ (A * Real.sqrt U + B * E) ^ 2 := hsq
    _ ≤ 2 * (A * Real.sqrt U) ^ 2 + 2 * (B * E) ^ 2 := by
      nlinarith only [sq_nonneg (A * Real.sqrt U - B * E)]
    _ = _ := by rw [mul_pow A, mul_pow B, Real.sq_sqrt hU]; ring

/-- On the good event of (4.8), the central-child response obeys the recursion
with the (3^{-7k_s/4}) coefficient independent of the chosen depth.
The response defect and the variation use the same descendant partition. -/
theorem finiteCutoff_response_recursion {d : ℕ} [NeZero d] {M : ℝ} (hM : 0 < M) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ k : ℕ, ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ (a : RegCoeffField d) (ha : Ch04.AELocallyUniformlyEllipticField a) (m : ℤ) (s₀ : {v : ℝ // 0 < v}) (p q : Vec d),
        let Q := originCube d m
        let F := Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField a ha
        let J := fun R => Ch04.restrictionResponseJObservableCubeSet R p q a
        let ζ := fun R => Real.sqrt (s₀ : ℝ) • coarseScaleSeparation a ha R p q
        relativeCoarseEllipticity Q F (1 / 48) s₀ ≤ M →
          J (originCube d (m - 1)) ≤
            C₁ * (vecNormSq (ζ Q) + ∑ n ∈ Finset.Icc (m - (k : ℤ)) m,
              (responseDefectAverageAtScale m n p q a +
                descendantsAverage Q (m - n).toNat (fun R => vecNormSq (ζ Q - ζ R)))) +
            C₂ * (3 : ℝ) ^ (-(7 / 4 : ℝ) * (k : ℝ)) * J Q +
            ∑ R ∈ descendantsAtDepth Q 1, 2 * (J R - J Q) := by
  obtain ⟨C, hC, hcentral⟩ := exists_restrictionResponseJ_centralChild_le_jBoundByBesovDisplay d
  let P := C * M * (M ^ 2) ^ (1 / 46 : ℝ)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨32 * P * M, by positivity, fun k => ?_⟩
  let A := (2 * Real.sqrt M + Real.sqrt 2) * ((k : ℝ) + 1) + (2 * Real.sqrt 2 + 1)
  refine ⟨P * (2 * A ^ 2), by positivity, ?_⟩
  intro a ha m s₀ p q Q F J ζ hZ
  let S := Finset.Icc (m - (k : ℤ)) m
  let D (n : ℤ) := responseDefectAverageAtScale m n p q a
  let G (n : ℤ) := descendantsAverage Q (m - n).toNat (fun R => vecNormSq (ζ Q - ζ R))
  let U := vecNormSq (ζ Q) + ∑ n ∈ S, (D n + G n)
  have hD (n : ℤ) : 0 ≤ D n :=
    responseDefectAverageAtScale_nonneg_of_aelocallyUniformlyEllipticField a ha m n p q
  have hG (n : ℤ) : 0 ≤ G n :=
    descendantsAverage_nonneg _ _ _ (fun R _ => vecNormSq_nonneg (ζ Q - ζ R))
  have hU : 0 ≤ U := add_nonneg (vecNormSq_nonneg _)
    (Finset.sum_nonneg fun n _ => add_nonneg (hD n) (hG n))
  have hv : vecNormSq (ζ Q) ≤ U :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun n _ => add_nonneg (hD n) (hG n))
  have hterm (n : ℤ) (hn : n ∈ S) : D n + G n ≤ U :=
    (Finset.single_le_sum (fun i _ => add_nonneg (hD i) (hG i)) hn).trans
      (le_add_of_nonneg_left (vecNormSq_nonneg _))
  have hds := fc_sum_discounted_sqrt_le (m := m) (k := k) (u := 1 - 1 / 8)
    (by norm_num) D (fun i hi => (le_add_of_nonneg_right (hG i)).trans (hterm i hi))
  have hgs := fc_sum_discounted_sqrt_le (m := m) (k := k) (u := 1)
    (by norm_num) G (fun i hi => (le_add_of_nonneg_left (hD i)).trans (hterm i hi))
  have hsqrt := Real.sqrt_le_sqrt hv
  let c := (s₀ : ℝ)
  let u := Real.sqrt c
  have hc : 0 < c := s₀.2
  have hu : 0 ≤ u := Real.sqrt_nonneg c
  have hu2 : u ^ 2 = c := Real.sq_sqrt hc.le
  let g (R : TriadicCube d) := coarseScaleSeparation a ha R p q
  obtain ⟨_, hLM, hθ, hθM, hlam⟩ := fc_ellipticity_remainder_bounds Q F s₀ hZ
  have hcoef : C * LambdaS Q (1 / 48) F *
      ThetaRatio Q (1 / 48) (1 / 48) F ^ ((1 / 48 : ℝ) / (1 - 2 * (1 / 48))) ≤ c * P := by
    rw [show ((1 / 48 : ℝ) / (1 - 2 * (1 / 48))) = 1 / 46 by norm_num]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hLM hC.le)
      (Real.rpow_le_rpow hθ hθM (by norm_num : 0 ≤ (1 / 46 : ℝ))) (Real.rpow_nonneg hθ _)
      (mul_nonneg hC.le (mul_nonneg hc.le hM.le))
    exact hh.trans_eq (by dsimp only [P]; ring)
  let Y := centredMultiscaleAverageSum a ha m p q + Real.sqrt (vecNormSq (g Q))
  let X := u * Y
  let E := maximizerEnergyL2Norm a ha Q p q
  let b := (3 : ℝ) ^ (-(7 / 8 : ℝ) * (k : ℝ))
  have hb : 0 ≤ b := Real.rpow_nonneg (by norm_num) _
  have hx : 0 ≤ X := mul_nonneg hu (add_nonneg
    (centredMultiscaleAverageSum_nonneg a ha m p q) (Real.sqrt_nonneg _))
  have hE := maximizerEnergyL2Norm_nonneg a ha Q p q
  let lowerRoot := Real.sqrt ((Ch04.lambdaSqCoeffField Q (1 / 8) (.finite 1) a)⁻¹)
  have hLowerRoot : u * lowerRoot ≤ Real.sqrt M := by
    change Real.sqrt c * Real.sqrt _ ≤ _
    rw [← Real.sqrt_mul hc.le]
    apply Real.sqrt_le_sqrt
    unfold Ch04.lambdaSqCoeffField
    rw [dite_eq_left ha]
    exact hlam
  have h4 := centredMultiscaleAverageSum_le_fourTerm a ha
    (m := m) (L₀ := m - (k : ℤ)) (by omega) (s := 1 / 8) (by norm_num) (by norm_num)
    (r := .finite 1) (show (Ch02.MultiscaleExponent.finite 1).IsAdmissible from by norm_num [Ch02.MultiscaleExponent.IsAdmissible]) p q
  rw [show (m - (m - (k : ℤ)) : ℤ) = (k : ℤ) by omega, Int.cast_natCast] at h4
  have hmeanWeight : (3 : ℝ) ^ (-(k : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg k))
  have hX : X ≤ A * Real.sqrt U + (2 * Real.sqrt 2 * b * Real.sqrt M) * E := by
    let L := ∑ n ∈ S, (3 : ℝ) ^ (-(1 - 1 / 8 : ℝ) * ((m - n : ℤ) : ℝ)) * Real.sqrt (D n)
    let V := ∑ n ∈ S, (3 : ℝ) ^ (-((m - n : ℤ) : ℝ)) * Real.sqrt (G n)
    have hV : V ≤ ((k : ℝ) + 1) * Real.sqrt U := by simpa only [V, neg_one_mul] using hgs
    have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
    have hmean : Real.sqrt (vecNormSq (ζ Q)) = u * Real.sqrt (vecNormSq (g Q)) := by
      change Real.sqrt (vecNormSq (u • g Q)) = _
      rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu]
    have hvar (n : ℤ) :
        Real.sqrt (G n) = u * Real.sqrt (descendantsAverage Q (m - n).toNat
          (coarseMatrixVariationSq a ha (originCube d m) p q)) := by
      have he : coarseMatrixVariationSq a ha (originCube d m) p q =
          fun R => vecNormSq (g Q - g R) := rfl
      rw [he]
      change Real.sqrt (descendantsAverage Q (m - n).toNat
        (fun R => vecNormSq (u • g Q - u • g R))) = _
      simpa only [smul_sub] using
        sqrt_descendantsAverage_vecNormSq_const_smul_eq Q (m - n).toNat u (fun R => g Q - g R) hu
    have hplus : u * centredMultiscaleAverageSum a ha m p q ≤
        2 * (u * lowerRoot) * L + Real.sqrt 2 * V + 2 * Real.sqrt 2 * (b * (u * lowerRoot) * E) +
        2 * Real.sqrt 2 * ((3 : ℝ) ^ (-(k : ℝ)) * Real.sqrt (vecNormSq (ζ Q))) := by
      refine (mul_le_mul_of_nonneg_left h4 hu).trans_eq ?_
      dsimp only [V, L, S, D, Q, g, b, lowerRoot, E] at *
      simp_rw [hvar, hmean, mul_add, Finset.mul_sum]
      ring_nf
    have hbound : X ≤ 2 * (u * lowerRoot) * L + Real.sqrt 2 * V +
        2 * Real.sqrt 2 * (b * (u * lowerRoot) * E) +
        2 * Real.sqrt 2 * ((3 : ℝ) ^ (-(k : ℝ)) * Real.sqrt (vecNormSq (ζ Q))) +
        Real.sqrt (vecNormSq (ζ Q)) := by
      change u * (centredMultiscaleAverageSum a ha m p q + Real.sqrt (vecNormSq (g Q))) ≤ _
      rw [mul_add, ← hmean]
      exact add_le_add hplus (le_refl _)
    have htop : 2 * (u * lowerRoot) * L ≤ 2 * Real.sqrt M * (((k : ℝ) + 1) * Real.sqrt U) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hLowerRoot (by norm_num)) hds hL0 (by positivity)
    have hmid := mul_le_mul_of_nonneg_left hV (Real.sqrt_nonneg 2)
    have hrem : 2 * Real.sqrt 2 * (b * (u * lowerRoot) * E) ≤ 2 * Real.sqrt 2 * (b * Real.sqrt M * E) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLowerRoot hb) hE) (by positivity)
    have hlast : 2 * Real.sqrt 2 * ((3 : ℝ) ^ (-(k : ℝ)) * Real.sqrt (vecNormSq (ζ Q))) ≤
        2 * Real.sqrt 2 * Real.sqrt U :=
      mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hmeanWeight).trans hsqrt) (by positivity)
    dsimp only [A]
    nlinarith only [hbound, htop, hmid, hrem, hlast, hsqrt]
  have hsq := fc_four_term_sq hx hU hX
  have hE2 : E ^ 2 = 2 * J Q :=
    (sq_maximizerEnergyL2Norm a ha Q p q).trans
      (maximizerEnergyL2NormSq_eq_two_mul_restrictionResponseJObservableCubeSet a ha Q p q)
  have hb2 : b ^ 2 = (3 : ℝ) ^ (-(7 / 4 : ℝ) * (k : ℝ)) := by
    dsimp only [b]
    rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hrem :
      2 * (2 * Real.sqrt 2 * b * Real.sqrt M) ^ 2 * E ^ 2 =
        32 * M * ((3 : ℝ) ^ (-(7 / 4 : ℝ) * (k : ℝ))) * J Q := by
    rw [hE2, mul_pow, mul_pow, mul_pow, hb2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt hM.le]
    ring
  rw [hrem] at hsq
  have hchild := hcentral a ha m p q (s := 1 / 48) (by norm_num) (by norm_num)
  have hscale : c * P * Y ^ 2 = P * X ^ 2 := by
    dsimp only [X]
    rw [mul_pow, hu2]
    ring
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg Y)
  rw [hscale] at hmul
  have hmul' := hmul.trans (mul_le_mul_of_nonneg_left hsq hP)
  change J (originCube d (m - 1)) ≤ _
  refine hchild.trans (add_le_add hmul' (le_refl _) |>.trans_eq ?_)
  change P * (2 * A ^ 2 * U + _) + _ = P * (2 * A ^ 2) * U + _ + _
  ring

end SpontaneousStochasticity.Defect
