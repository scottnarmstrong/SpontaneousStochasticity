module

public import Homogenization.Book.Ch03.Definitions
public import Algsuperdiff.Section4.Support.AffineExcess
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliDilationTransport
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.Energy
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra
import Homogenization.CoarseGraining.ThetaEllipticity
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorDatum
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitLift
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment
import SpontaneousStochasticity.Tiling.Index

/-!
# Interior energy on the first smaller cube

Apply Caccioppoli on each child of the inner cube and average these
equal-volume contributions. The relative ellipticity constants are
bounded by the top-cube defect.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

variable {d : ℕ}

private theorem relative_ellipticity_small [NeZero d] (Q : TriadicCube d)
    (a : Ch02.TriadicCoeffFamily d) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hη : Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a
      (scalarMatrix s₀) ≤ 1) :
    Ch02.LambdaS Q (1 / 16) a ≤ 5 * s₀ ∧ Ch02.ThetaRatio Q (1 / 16) (1 / 16) a ≤ 25 := by
  let η := Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀)
  obtain ⟨hΛ, hLowerIndex, hE⟩ := Tiling.tiling_index_weights Q a ⟨s₀, hs₀⟩
    (by norm_num : (0 : ℝ) < 1 / 32)
  rw [show (2 : ℝ) * (1 / 32) = 1 / 16 by norm_num] at hΛ hLowerIndex hE
  have hn : 0 ≤ η := (Ch02.HomogenizationErrorOnCube_infinity_one_nonneg Q a (scalarMatrix s₀)
    (by norm_num : (0 : ℝ) < 1 / 16)).trans hE
  have hsqrt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hη₂ : η ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hn zero_le_one).2 hη
  have hsmall : 1 + 2 * η ^ 2 + Real.sqrt 2 * η ≤ 5 := by
    linarith only [hη₂, mul_le_mul_of_nonneg_right hsqrt hn, hη]
  have hmax := (Algsuperdiff.Section3.Provider.ErrorComparison.max_weightedEllipticity_le_one_add_two_mul_sq_add_sqrt_two_mul
    Q a (by norm_num : (0 : ℝ) < 1 / 32) hs₀).trans hsmall
  have hupper : s₀⁻¹ * Ch02.LambdaS Q (1 / 16) a ≤ 5 :=
    (mul_le_mul_of_nonneg_left hΛ (inv_nonneg.mpr hs₀.le)).trans
      ((le_max_left _ _).trans hmax)
  have hlower : s₀ * (Ch02.lambdaS Q (1 / 16) a)⁻¹ ≤ 5 :=
    (mul_le_mul_of_nonneg_left hLowerIndex hs₀.le).trans ((le_max_right _ _).trans hmax)
  refine ⟨?_, ?_⟩
  · simpa only [← mul_assoc, mul_inv_cancel₀ hs₀.ne', one_mul, mul_comm s₀ 5]
      using mul_le_mul_of_nonneg_left hupper hs₀.le
  · have hLowerIndexpos := inv_nonneg.mpr (Ch02.lambdaSq_finite_nonneg Q a
      (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 : ℝ) ≤ 1))
    have hmul := mul_le_mul hupper hlower (mul_nonneg hs₀.le hLowerIndexpos) (by norm_num : (0 : ℝ) ≤ 5)
    rw [Ch02.ThetaRatio, div_eq_mul_inv]
    calc
      _ = (s₀⁻¹ * Ch02.LambdaS Q (1 / 16) a) *
          (s₀ * (Ch02.lambdaS Q (1 / 16) a)⁻¹) := by
        rw [mul_mul_mul_comm, inv_mul_cancel₀ hs₀.ne', one_mul]
      _ ≤ _ := hmul.trans_eq (by norm_num)

private theorem inner_energy_prefactor [NeZero d] (C : ℝ) (hC : 0 < C) (Q : TriadicCube d)
    (a : Ch02.TriadicCoeffFamily d) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hη : Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a
      (scalarMatrix s₀) ≤ 1) :
    let t : ℝ := 1 / 16
    let B := Real.rpow (C / (1 - t - t)) (2 + 4 * t / (1 - t - t)) *
      Real.rpow t (-(2 * t / (1 - t - t))) * Real.rpow 25 (t / (1 - t - t)) * 5
    Ch03.caccioppoliPrefactor C Q a t t ≤
      B * s₀ * ((3 : ℝ) ^ (-Q.scale)) ^ 2 := by
  dsimp only
  let t : ℝ := 1 / 16
  obtain ⟨hΛ, hΘ⟩ := relative_ellipticity_small Q a hs₀ hη
  have ht : 0 < t := by norm_num [t]
  have ht₀ : 0 < 1 - t - t := by norm_num [t]
  have hL := Ch02.LambdaSq_finite_nonneg Q a ht (by norm_num : (1 : ℝ) ≤ 1)
  have hΘr := Real.rpow_le_rpow (Ch02.ThetaRatio_nonneg Q a ht ht) hΘ
    (div_nonneg ht.le ht₀.le)
  have hscale : Real.rpow 3 (-2 * (Q.scale : ℝ)) = ((3 : ℝ) ^ (-Q.scale)) ^ 2 := by
    calc
      _ = Real.rpow 3 (((-Q.scale) * 2 : ℤ) : ℝ) := by
        congr 1
        push_cast
        ring
      _ = _ := by
        change (3 : ℝ) ^ (((-Q.scale) * 2 : ℤ) : ℝ) = _
        rw [Real.rpow_intCast, zpow_mul]
        rfl
  let D := Real.rpow (C / (1 - t - t)) (2 + 4 * t / (1 - t - t)) *
    Real.rpow t (-(2 * t / (1 - t - t)))
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg (div_nonneg hC.le ht₀.le) _)
    (Real.rpow_nonneg ht.le _)
  unfold Ch03.caccioppoliPrefactor
  rw [hscale]
  change D * Real.rpow (Ch02.ThetaRatio Q t t a) (t / (1 - t - t)) *
    Ch02.LambdaS Q t a * ((3 : ℝ) ^ (-Q.scale)) ^ 2 ≤ _
  calc
    _ ≤ Real.rpow (C / (1 - t - t)) (2 + 4 * t / (1 - t - t)) *
          Real.rpow t (-(2 * t / (1 - t - t))) * Real.rpow 25 (t / (1 - t - t)) *
          (5 * s₀) * ((3 : ℝ) ^ (-Q.scale)) ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hΘr hD) hΛ hL
          (mul_nonneg hD (Real.rpow_nonneg (by norm_num) _))) (sq_nonneg _)
    _ = _ := by ring

private theorem inner_energy_volume_average (R : TriadicCube d) {U : Ch02.Domain d}
    (a : Ch02.CoeffOn U) (u : H1Function U) (nu : ℝ)
    (hs : ∀ᵐ x ∂volumeMeasureOn (openCubeSet R),
      symmPart (a.toCoeffField x) = nu • (1 : Mat d)) :
    Ch03.localizedCoeffEnergyValue (openCubeSet R) a u =
      nu * cubeAverage R (fun x => vecNormSq (u.grad x)) := by
  rw [Ch03.localizedCoeffEnergyValue_eq_volumeAverage_coefficientEnergyDensity]
  have henergy : coefficientEnergyDensity a.toCoeffField u.grad
      =ᵐ[volumeMeasureOn (openCubeSet R)] nu • (fun x => vecNormSq (u.grad x)) := by
    filter_upwards [hs] with x hx
    rw [coefficientEnergyDensity, hx, matVecMul_smul_one, vecDot_smul_right]
    rfl
  rw [Ch03.volumeAverage_eq_of_ae_eq henergy, volumeAverage_smul]
  simp only [volumeAverage, cubeAverage, volume_openCubeSet_eq_volume_cubeSet,
    volume_cubeSet_toReal, setIntegral_cubeSet_eq_setIntegral_openCubeSet]

/-- At small top-cube defect, the energy on the first smaller cube is
bounded by the scaled oscillation about any constant on the top cube. -/
theorem exists_triadic_inner_energy_le_oscillation (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 0 < B ∧ ∀ (j : ℤ) (a : Ch03.CoeffFamily d) (nu s₀ : ℝ),
      0 < nu → 0 < s₀ →
      let Q := originCube d j
      Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀) ≤ 1 →
      ∀ (u : Ch03.CubeSolution Q a),
        (∀ᵐ x ∂volumeMeasureOn (openCubeSet Q),
          symmPart ((a.coeffOn Q).toCoeffField x) = nu • (1 : Mat d)) →
        ∀ c : ℝ,
          (nu / s₀) * cubeAverage (originCube d (j - 1)) (fun x => vecNormSq (u.toH1.grad x)) ≤
            B * (((3 : ℝ) ^ (-j)) *
              normalizedL2On (openCubeSet Q) (fun x => u.toH1.toFun x - c)) ^ 2 := by
  obtain ⟨C, hC, hboundary, _⟩ := (Ch03.coarseCaccioppoliTheory d).exists_constant
  let t : ℝ := 1 / 16
  let B := Real.rpow (C / (1 - t - t)) (2 + 4 * t / (1 - t - t)) *
    Real.rpow t (-(2 * t / (1 - t - t))) * Real.rpow 25 (t / (1 - t - t)) * 5
  have ht : 0 < t := by norm_num [t]
  have ht₂ : t + t < 1 := by norm_num [t]
  have ht₀ : 0 < 1 - t - t := by norm_num [t]
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro j a nu s₀ hnu hs₀
  dsimp only
  intro hη u hsymm c
  let Q := originCube d j
  let P := originCube d (j - 1)
  let V := openCubeSet Q
  let F := fun x => vecNormSq (u.toH1.grad x)
  let w := u.toH1.addConst (-c)
  let L := normalizedL2On V (fun x => u.toH1.toFun x - c)
  have hP : openCubeSet P ⊆ V := openCubeSet_originCube_subset_of_le (by omega)
  have hPcl : cubeSet P ⊆ openCubeSet Q := by
    intro x hx
    have hc := (mem_cubeSet_originCube_iff.mp hx)
    apply mem_openCubeSet_originCube_iff.mpr
    intro i
    have hside : (3 : ℝ) ^ (j - 1) < 3 ^ j :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    exact ⟨by linarith only [(hc i).1, hside], by linarith only [(hc i).2, hside]⟩
  have hi : IntegrableOn F (cubeSet P) :=
    (integrableOn_vecNormSq_h1Grad u.toH1).mono_set hPcl
  have hbound : ∀ R ∈ descendantsAtDepth P 1,
      (nu / s₀) * cubeAverage R F ≤ B * (((3 : ℝ) ^ (-j)) * L) ^ 2 := by
    intro R hR
    let x := triadicCubeShift R
    have hRsub : openCubeSet R ⊆ openCubeSet P :=
      openCubeSet_subset_of_mem_descendantsAtDepth hR
    have hx : x ∈ openCubeSet P := hRsub (by
      rw [openCubeSet_eq_translateSet_originCube_of_triadicCube, mem_translateSet_iff_sub_mem,
        sub_self]
      exact zero_mem_openCubeSet_originCube d R.scale)
    have hRscale : R.scale = j - 2 := by
      have hh := scale_eq_sub_of_mem_descendantsAtDepth hR
      change R.scale = (j - 1) - (1 : ℤ) at hh
      omega
    have hpatch : Ch03.openCubeAtScale x (Q.scale - 1) ⊆ V := by
      rw [openCubeAtScale_eq_image_add]
      have hpatch₀ := image_add_openCubeSet_subset_succ_succ (k := j - 1) (n := j - 2)
        (by simpa only [P, show j - 2 + 1 = j - 1 by omega] using hx) (by omega)
      simpa only [V, Q, originCube, show j - 2 + 2 = j by omega] using hpatch₀
    have hcore : Ch03.caccioppoliCoreSet Q x = openCubeSet R := by
      have hs : Ch03.openCubeAtScale x (Q.scale - 2) = openCubeSet R := by
        rw [openCubeSet_eq_translateSet_originCube_of_triadicCube R, hRscale,
          ← image_add_eq_translateSet, openCubeAtScale_eq_image_add]
        rfl
      exact (caccioppoliCoreSet_eq_of_subset (hs ▸ hRsub.trans hP)).trans hs
    have hgrad : w.grad = u.toH1.grad := funext (H1Function.grad_addConst _ _)
    let datum : Ch03.BoundaryCaccioppoliDatum Q a x :=
      ⟨w, by rw [hgrad]; exact u.isHarmonic,
        localizedZeroTraceFunctionOn_of_memH1 (Ch02.cubeDomain Q).isDomain
          (by simpa only [Ch02.cubeDomain_coe] using hpatch) w.memH1⟩
    have he := hboundary datum ht ht ht₂ (hP hx)
    rw [Ch03.boundaryCaccioppoliCoreEnergy, hcore] at he
    have hs : ∀ᵐ y ∂volumeMeasureOn (openCubeSet R),
        symmPart ((a.coeffOn Q).toCoeffField y) = nu • (1 : Mat d) :=
      hsymm.filter_mono (ae_mono (Measure.restrict_mono (hRsub.trans hP) le_rfl))
    rw [show datum.toH1 = w from rfl, inner_energy_volume_average R _ _ _ hs, hgrad] at he
    have hosc : Ch03.boundaryCaccioppoliParentL2Sq datum = L ^ 2 := by
      rw [Ch03.boundaryCaccioppoliParentL2Sq, normalizedL2On_sq]
      congr 1
    rw [Ch03.boundaryCaccioppoliRHS, hosc] at he
    have hp := inner_energy_prefactor C hC Q a hs₀ hη
    have hraw := he.trans (mul_le_mul_of_nonneg_right hp (sq_nonneg L))
    have hmul := mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hs₀.le)
    convert hmul using 1
    · ring
    · change _ = s₀⁻¹ * (B * s₀ * (((3 : ℝ) ^ (-j)) ^ 2) * L ^ 2)
      field_simp [hs₀.ne']
  rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn P 1 F hi,
    ← descendantsAverage_mul_left]
  change _ ≤ B * (((3 : ℝ) ^ (-j)) * L) ^ 2
  rw [← descendantsAverage_const P 1 (B * (((3 : ℝ) ^ (-j)) * L) ^ 2)]
  exact descendantsAverage_le_descendantsAverage P 1 hbound

private theorem affine_eval_memLp_origin (j : ℤ) (c : ℝ) (g : Vec d) :
    MemLp (affineEval c g) 2 (volume.restrict (openCubeSet (originCube d j))) := by
  let Q := originCube d j
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let h := affineLiftH1 (isOpenBoundedConvexDomain_openCubeSet Q).isSobolevRegularDomain 0 c g
  have hh : h.toFun = affineEval c g := by
    rw [affineLiftH1_toFun, affineLift_eq_affineEval]
    simp only [vecDot_zero_right, sub_zero]
  rw [← hh]
  exact h.memL2

private theorem centered_affine_size (j : ℤ) (g : Vec d) :
    normalizedL2On (openCubeSet (originCube d j)) (affineEval 0 g) ≤
      ((3 : ℝ) ^ j) * ((d : ℝ) * slopeMagnitude g) := by
  let Q := originCube d j
  let r : ℝ := (3 : ℝ) ^ j
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hvol : 0 < (volume (openCubeSet Q)).toReal := by
    rw [volume_openCubeSet_eq_volume_cubeSet, volume_cubeSet_toReal]
    exact cubeVolume_pos Q
  have hfin : volume (openCubeSet Q) ≠ ∞ :=
    ((isOpenBoundedConvexDomain_openCubeSet Q).isBoundedDomain.isBounded.measure_lt_top).ne
  refine normalizedL2On_le_of_abs_le (isOpen_openCubeSet Q).measurableSet hvol hfin
    (mul_nonneg hr.le (mul_nonneg (Nat.cast_nonneg d) (slopeMagnitude_nonneg g))) (affine_eval_memLp_origin j 0 g).integrable_sq ?_
  intro x hx
  have hcoord := mem_openCubeSet_originCube_iff.mp hx
  have hg (i : Fin d) : |g i| ≤ slopeMagnitude g := by
    change |g i| ≤ Real.sqrt (vecNormSq g)
    apply (Real.le_sqrt (abs_nonneg _) (vecNormSq_nonneg g)).2
    rw [sq_abs, vecNormSq, vecDot]
    simpa only [pow_two] using
      Finset.single_le_sum (f := fun k : Fin d => g k * g k)
        (fun k _ => mul_self_nonneg (g k)) (Finset.mem_univ i)
  have hxcoord (i : Fin d) : |x i| ≤ r :=
    abs_le.2 ⟨by linarith only [(hcoord i).1, hr], by linarith only [(hcoord i).2, hr]⟩
  rw [affineEval, zero_add, vecDot]
  calc
    _ ≤ ∑ i, |g i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, slopeMagnitude g * r := by
      exact Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hg i) (hxcoord i) (abs_nonneg _) (slopeMagnitude_nonneg g)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The inner-cube energy clause of the affine excess step, in centered
triadic coordinates and at the original scalar reference. -/
theorem exists_triadic_affine_inner_energy (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 0 < B ∧ ∀ (j : ℤ) (a : Ch03.CoeffFamily d) (nu s₀ : ℝ),
      0 < nu → 0 < s₀ →
      let Q := originCube d j
      Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀) ≤ 1 →
      ∀ (u : Ch03.CubeSolution Q a),
        (∀ᵐ x ∂volumeMeasureOn (openCubeSet Q),
          symmPart ((a.coeffOn Q).toCoeffField x) = nu • (1 : Mat d)) →
        ∀ c g, IsAffineMinimizer (openCubeSet Q) u.toH1.toFun c g →
          (nu / s₀) * cubeAverage (originCube d (j - 1)) (fun x => vecNormSq (u.toH1.grad x)) ≤
            B * (affineExcessScaled j (openCubeSet Q) u.toH1.toFun + slopeMagnitude g) ^ 2 := by
  obtain ⟨B, hB, hosc⟩ := exists_triadic_inner_energy_le_oscillation d
  let D : ℝ := (d : ℝ) + 1
  have hD : 0 < D := by positivity
  refine ⟨B * D ^ 2, by positivity, ?_⟩
  intro j a nu s₀ hnu hs₀
  dsimp only
  intro hη u hsymm c g hmin
  let Q := originCube d j
  let V := openCubeSet Q
  let S := slopeMagnitude g
  let E := affineExcessScaled j V u.toH1.toFun
  let L := normalizedL2On V (fun x => u.toH1.toFun x - c)
  have h := hosc j a nu s₀ hnu hs₀ hη u hsymm c
  have ha := affine_eval_memLp_origin j c g
  have hd := u.toH1.memL2.sub ha
  have hm := normalizedL2On_add_le hd (affine_eval_memLp_origin j 0 g)
  have hsplit : (fun x => (u.toH1.toFun x - affineEval c g x) + affineEval 0 g x) =
      fun x => u.toH1.toFun x - c := by
    funext x
    unfold affineEval
    ring
  change normalizedL2On V (fun x => (u.toH1.toFun x - affineEval c g x) + affineEval 0 g x) ≤
    normalizedL2On V (fun x => u.toH1.toFun x - affineEval c g x) + _ at hm
  rw [hsplit] at hm
  have hdecay : (3 : ℝ) ^ (-j) * L ≤ E + (d : ℝ) * S := by
    have hz : (0 : ℝ) ≤ 3 ^ (-j) := (zpow_pos (by norm_num) _).le
    have hnorm := add_le_add_right (centered_affine_size j g) (normalizedL2On V
      (fun x => u.toH1.toFun x - affineEval c g x))
    have hscaled := mul_le_mul_of_nonneg_left (hm.trans hnorm) hz
    rw [mul_add, ← mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      neg_add_cancel, zpow_zero, one_mul] at hscaled
    unfold E affineExcessScaled
    rw [← hmin]
    exact hscaled
  have hE : 0 ≤ E := mul_nonneg (zpow_pos (by norm_num) _).le (affineExcessRaw_nonneg _ _)
  have hS : 0 ≤ S := slopeMagnitude_nonneg g
  have hscaled : (3 : ℝ) ^ (-j) * L ≤ D * (E + S) := by
    refine hdecay.trans ?_
    dsimp only [D]
    nlinarith only [hE, hS, mul_nonneg (Nat.cast_nonneg d) hE]
  have hsq := (sq_le_sq₀
    (mul_nonneg (zpow_pos (by norm_num) _).le (normalizedL2On_nonneg V _))
    (mul_nonneg hD.le (add_nonneg hE hS))).2 hscaled
  exact h.trans ((mul_le_mul_of_nonneg_left hsq hB.le).trans_eq (by ring))

end SpontaneousStochasticity.Affine
