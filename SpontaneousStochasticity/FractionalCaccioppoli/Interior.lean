module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Homogenization.Book.Ch03.Theorems.SobolevPublic
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliRHS.Theory

/-!
# Interior fractional Caccioppoli estimate

The interior branch of ABK Lemma 2.12 applies at every patch center whose
triple output cube is inside the parent. The right-hand side uses the
parent oscillation and the scale-normalized fractional load.
-/

public section

namespace SpontaneousStochasticity.FractionalCaccioppoli

open Homogenization Homogenization.Book Homogenization.Book.Ch03

private theorem openCubeAtScale_eq_openCube {d : ℕ} (x : Vec d) (m : ℤ) :
    openCubeAtScale x m = openCube x ((3 : ℝ) ^ m) := by
  rw [openCubeAtScale_eq_pi_Ioo, show Real.rpow 3 (m : ℝ) = (3 : ℝ) ^ m from
    Real.rpow_intCast 3 m]
  rfl

/-- The project exhaustion cube agrees with the centered cube in the
coarse-graining hierarchy. -/
theorem caccTriaCube_coe {d : ℕ} (M : ℕ+) :
    (triadicCube d M : Set (Vec d)) = openCubeSet (originCube d (M : ℕ)) := by
  rw [← openCubeAtScale_zero_eq_openCubeSet_originCube, openCubeAtScale_eq_openCube]
  change openCube 0 ((3 : ℝ) ^ (M : ℕ)) = openCube 0 ((3 : ℝ) ^ ((M : ℕ) : ℤ))
  rw [zpow_natCast]

private theorem caccCenter_mem_parent {d : ℕ} {Q : TriadicCube d} {x : Vec d}
    (h : openCubeAtScale x (Q.scale - 1) ⊆ openCubeSet Q) :
    x ∈ openCubeSet Q := by
  apply h
  rw [openCubeAtScale_eq_openCube]
  intro i _
  have hp : (0 : ℝ) < (3 : ℝ) ^ (Q.scale - 1) := by positivity
  constructor <;> linarith

private theorem caccCore_eq_openCube {d : ℕ} {Q : TriadicCube d} {x : Vec d}
    (h : openCubeAtScale x (Q.scale - 1) ⊆ openCubeSet Q) :
    caccioppoliCoreSet Q x = openCube x ((3 : ℝ) ^ (Q.scale - 2)) := by
  rw [caccioppoliCoreSet, Set.inter_eq_right.mpr, openCubeAtScale_eq_openCube]
  refine Set.Subset.trans ?_ h
  rw [openCubeAtScale_eq_openCube, openCubeAtScale_eq_openCube]
  have hscale : (3 : ℝ) ^ (Q.scale - 2) ≤ (3 : ℝ) ^ (Q.scale - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  intro y hy i hi
  exact ⟨by linarith only [(hy i hi).1, hscale], by linarith only [(hy i hi).2, hscale]⟩

private theorem caccInterior_bound {d : ℕ} [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Q : TriadicCube d} {a : CoeffFamily d} {x : Vec d} {g : Vec d → Vec d}
        {s t : ℝ} (u : ForcedCubeSolution Q a g),
        0 < s → s < 1 → 0 < t → t < 1 / 2 → s + t < 1 →
        openCubeAtScale x (Q.scale - 1) ⊆ openCubeSet Q →
        ForceBesovRegularity Q (2 * t) g →
        localizedCoeffEnergyValue (openCube x ((3 : ℝ) ^ (Q.scale - 2)))
            (a.coeffOn Q) u.toH1 ≤
          caccioppoliWithRHSPrefactor C Q a s t *
            (Ch02.lambdaS Q t a * Real.rpow 3 (-2 * (Q.scale : ℝ)) *
                normalizedL2SqOnSet (openCubeSet Q)
                  (fun y => u.toH1.toFun y - integralAverage (openCubeSet Q) u.toH1.toFun) +
              (Real.rpow t (-8 : ℝ) / (1 - 2 * t)) *
                Real.rpow (Ch02.lambdaS Q t a) (-1 : ℝ) *
                (scaleNormalizedPositiveBesovVectorSeminormTwo Q (2 * t) g) ^ 2) := by
  obtain ⟨C, hC, hcacc⟩ := (coarseCaccioppoliRHSTheory (d := d)).exists_constant
  refine ⟨C, hC, ?_⟩
  intro Q a x g s t u hs hs1 ht ht2 hst hpatch hg
  let : MeasureTheory.IsFiniteMeasure (volumeMeasureOn (Ch02.cubeDomain Q : Set (Vec d))) :=
    (Ch02.cubeDomain Q).isDomain.isFiniteMeasure_restrict_volume
  let uc : BoundaryForcedCaccioppoliDatum Q a x g :=
    { toH1 := u.toH1.subAverage
      weakSolution := by
        intro φ
        simpa only [H1Function.grad_subAverage] using u.weakSolution φ
      zeroTraceOnBoundaryPatch := by
        intro η hη hc hsub
        exact memH10_mul_of_contDiff_hasCompactSupport
          (Ch02.cubeDomain Q).isDomain hη hc (hsub.trans hpatch) u.toH1.subAverage.memH1 }
  have hb := hcacc uc hs hs1 ht ht2 hst (caccCenter_mem_parent hpatch) hg
  have hcenter : u.toH1.subAverage.toFun =
      fun y => u.toH1.toFun y - integralAverage (openCubeSet Q) u.toH1.toFun :=
    funext u.toH1.subAverage_apply
  simpa only [boundaryForcedCaccioppoliCoreEnergy, boundaryCaccioppoliWithRHSRHS,
    boundaryForcedCaccioppoliParentL2Sq, caccCore_eq_openCube hpatch, hcenter, uc,
    localizedCoeffEnergyValue, H1Function.grad_subAverage, H1Function.subAverage_apply] using hb

/-- The fractional Caccioppoli estimate on an interior patch with center `x`.
The two dimension-dependent constants bound the common prefactor and the
conversion from the fractional load seminorm to the Besov seminorm. -/
theorem fractionalCaccioppoli_interior {d : ℕ} [NeZero d] :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ {Q : TriadicCube d} {a : CoeffFamily d} {x : Vec d} {g : Vec d → Vec d}
        {s t : ℝ} (u : ForcedCubeSolution Q a g),
        0 < s → s < 1 → 0 < t → t < 1 / 2 → s + t < 1 →
        openCube x ((3 : ℝ) ^ (Q.scale - 1)) ⊆ openCubeSet Q →
        Legacy.ForceSobolevRegularity Q (2 * t) g →
        localizedCoeffEnergyValue (openCube x ((3 : ℝ) ^ (Q.scale - 2)))
            (a.coeffOn Q) u.toH1 ≤
          caccioppoliWithRHSPrefactor C Q a s t *
            (Ch02.lambdaS Q t a * Real.rpow 3 (-2 * (Q.scale : ℝ)) *
                normalizedL2SqOnSet (openCubeSet Q)
                  (fun y => u.toH1.toFun y - integralAverage (openCubeSet Q) u.toH1.toFun) +
              (Real.rpow t (-8 : ℝ) / (1 - 2 * t)) *
                (Ch02.lambdaS Q t a)⁻¹ *
                (K * Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q (2 * t) g) ^ 2) := by
  obtain ⟨C, hC, hcacc⟩ := caccInterior_bound (d := d)
  let K := (3 : ℝ) ^ ((d : ℝ) / 2) * Ch01.Legacy.wspVsBsppConstant d
  have hK : 0 < K :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Ch01.Legacy.wspVsBsppConstant_pos d)
  refine ⟨C, K, hC, hK, ?_⟩
  intro Q a x g s t u hs hs1 ht ht2 hst hpatch hg
  have hs' : 0 < 2 * t := by positivity
  have hs'1 : 2 * t ≤ 1 := by linarith only [ht2]
  have hB := hg.toForceBesovRegularity hs' hs'1
  have he := hcacc u hs hs1 ht ht2 hst
    (by simpa only [openCubeAtScale_eq_openCube] using hpatch) hB
  rw [show Real.rpow (Ch02.lambdaS Q t a) (-1) = (Ch02.lambdaS Q t a)⁻¹ from
    Real.rpow_neg_one _] at he
  refine he.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
    (caccioppoliWithRHSPrefactor_nonneg hC.le hs ht hst))
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_left₀
      (scaleNormalizedPositiveBesovVectorSeminormTwo_nonneg_of_forceBesovRegularity hB)
      (Legacy.scaleNormalizedPositiveBesovVectorSeminormTwo_le_const_mul_sobolev Q g hs' hs'1 hg) 2
  · have hlambda : 0 < Ch02.lambdaS Q t a :=
      Ch02.lambdaSq_finite_pos Q a ht (by norm_num)
    have hden : 0 < 1 - 2 * t := by linarith only [ht2]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) hden.le) (inv_nonneg.mpr hlambda.le)

end SpontaneousStochasticity.FractionalCaccioppoli
