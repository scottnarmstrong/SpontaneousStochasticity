module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Affine.OpenCubeApproximation
import SpontaneousStochasticity.BesovPoincare.OpenCube
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Book.Ch03.Theorems.CoarsePoincare
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.EndPoints

/-! # Coarse Poincaré at the cutoff diffusivity -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Homogenization Homogenization.Book MeasureTheory
open Algsuperdiff.Section4.Support Interfaces.Blocksetup

private theorem coarsePoincare_normalize {ν σ Λ E : ℝ} (hν : 0 < ν)
    (hσ : 0 < σ) (hLambda : 0 < Λ) :
    Real.rpow Λ (-(1 / 2 : ℝ)) * Real.sqrt (ν * E) =
      Real.sqrt (σ * Λ⁻¹) * (Real.sqrt (ν / σ) * Real.sqrt E) := by
  change Λ ^ (-(1 / 2 : ℝ)) * Real.sqrt (ν * E) = _
  rw [Real.rpow_neg hLambda.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
    ← Real.sqrt_mul (inv_nonneg.mpr hLambda.le),
    ← Real.sqrt_mul (div_nonneg hν.le hσ.le),
    ← Real.sqrt_mul (mul_nonneg hσ.le (inv_nonneg.mpr hLambda.le))]
  congr 1
  field_simp

private theorem coarsePoincare_energy {d : ℕ} {ℓ : ℤ} {z : Vec d} {ν lam upper : ℝ}
    (hlam : 0 < lam) (hupper : lam ≤ upper) {A : CoeffField d}
    (ha : IsEllipticFieldOn lam upper (openCube z ((3 : ℝ) ^ ℓ)) A)
    (hs : ∀ x ∈ openCube z ((3 : ℝ) ^ ℓ), symmPart (A x) = ν • (1 : Mat d))
    (f : H1Function (openCube z ((3 : ℝ) ^ ℓ)))
    (hf : IsDivFormWeakSolutionOn A _ f 0) :
    Ch03.solutionEnergyNorm (originCube d ℓ) (Affine.centeredAffineCoeffFamily hlam hupper ha)
        (Affine.centeredAffineSolution hlam hupper ha f hf) =
      Real.sqrt (ν * volumeAverage (openCube z ((3 : ℝ) ^ ℓ))
        (fun x => ‖HilbertVec.ofVec (f.grad x)‖ ^ 2)) := by
  let Q := originCube d ℓ
  let a := Affine.centeredAffineCoeffFamily hlam hupper ha
  let u := Affine.centeredAffineSolution hlam hupper ha f hf
  have hu : u.toH1 = Affine.centeredAffineH1 z ℓ f :=
    Affine.centered_affine_solution_toH1 _ _ _ _ _
  have hsymm := Affine.centered_affine_symm_part hlam hupper ha hs
  have henergy : coefficientEnergyDensity (a.coeffOn Q).toCoeffField u.toH1.grad
      =ᵐ[volumeMeasureOn (openCubeSet Q)] (ν • (fun x => vecNormSq (u.toH1.grad x))) := by
    filter_upwards [hsymm] with x hx
    change coefficientEnergyDensity (a.coeffOn Q).toCoeffField u.toH1.grad x =
      ν * vecNormSq (u.toH1.grad x)
    rw [coefficientEnergyDensity, hx, matVecMul_smul_one, vecDot_smul_right, vecNormSq]
  change Real.sqrt (volumeAverage (openCubeSet Q)
    (coefficientEnergyDensity (a.coeffOn Q).toCoeffField u.toH1.grad)) = _
  rw [Ch03.volumeAverage_eq_of_ae_eq henergy, volumeAverage_smul, hu,
    Affine.affine_openCube_average]
  simp only [Affine.centered_affine_h1_grad, HilbertVec.norm_sq_eq_vecDot, vecNormSq,
    volumeAverage, cubeAverage, volume_openCubeSet_eq_volume_cubeSet,
    volume_cubeSet_toReal, setIntegral_cubeSet_eq_setIntegral_openCubeSet, Q]

/-- The coarse-graining Poincaré estimate for the normalized fluctuation and mean gradient. -/
theorem cgPoincareStmt_cond : cgPoincareStmt := by
  intro d
  by_cases hd : d = 0
  · subst d
    refine ⟨1, zero_lt_one, ?_⟩
    intro ℓ z ν σ lam upper hν hσ hlam hupper
    dsimp only
    intro A ha _hs f _hf
    have hvol : (volume (openCube z ((3 : ℝ) ^ ℓ))).toReal = 1 := by
      rw [Classical.volume_openCube_side z (by positivity), pow_zero, ENNReal.ofReal_one,
        ENNReal.toReal_one]
    have havg : volumeAverage (openCube z ((3 : ℝ) ^ ℓ)) f.toFun = f.toFun z := by
      have hconst : f.toFun = fun _ => f.toFun z :=
        funext fun x => congrArg f.toFun (Subsingleton.elim x z)
      conv_lhs => rw [hconst]
      rw [volumeAverage, setIntegral_const, smul_eq_mul, measureReal_def, hvol]
      simp only [inv_one, one_mul]
    have hosc : normalizedL2On (openCube z ((3 : ℝ) ^ ℓ))
        (fun x => f.toFun x - volumeAverage (openCube z ((3 : ℝ) ^ ℓ)) f.toFun) = 0 := by
      rw [havg]
      have hzero : (fun x => f.toFun x - f.toFun z) = 0 := by
        funext x
        rw [Subsingleton.elim x z, sub_self, Pi.zero_apply]
      rw [hzero]
      simp [normalizedL2On, volumeAverage]
    have hgrad : HilbertVec.ofVec
        (volumeAverageVec (openCube z ((3 : ℝ) ^ ℓ)) f.grad) = 0 := Subsingleton.elim _ _
    rw [hosc, mul_zero, hgrad, norm_zero]
    have hn : 0 ≤ Interfaces.Energy.blockNormalizedEnergy ν σ
        (openCube z ((3 : ℝ) ^ ℓ)) f.grad :=
      mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
    exact ⟨mul_nonneg (mul_nonneg zero_le_one (Real.sqrt_nonneg _)) hn,
      mul_nonneg (mul_nonneg zero_le_one (Real.sqrt_nonneg _)) hn⟩
  let : NeZero d := ⟨hd⟩
  obtain ⟨B, hB, hosc⟩ := BesovPoincare.besov_poincare_openCube (d := d)
  let K := Ch03.poincareDiscountFactor (1 / 4) (.finite 2)
  have hK : 0 < K := by
    change 0 < Real.rpow (Ch02.geometricDiscount (1 / 4) 2) _
    apply Real.rpow_pos_of_pos
    exact geometricDiscount_pos (by norm_num)
  refine ⟨max B 1 * K, mul_pos (hB.trans_le (le_max_left _ _)) hK, ?_⟩
  intro ℓ z ν σ lam upper hν hσ hlam hupper
  dsimp only
  intro A ha hs f hf
  let Q := originCube d ℓ
  let a := Affine.centeredAffineCoeffFamily hlam hupper ha
  let u := Affine.centeredAffineSolution hlam hupper ha f hf
  let g := fun x => f.grad (x + z)
  have hu : u.toH1 = Affine.centeredAffineH1 z ℓ f :=
    Affine.centered_affine_solution_toH1 _ _ _ _ _
  have hg : Ch03.solutionGradientField u = g := by
    funext x
    change u.toH1.grad x = _
    rw [hu, Affine.centered_affine_h1_grad]
  have hq : (Ch02.MultiscaleExponent.finite 2).IsAdmissible := by
    norm_num [Ch02.MultiscaleExponent.IsAdmissible]
  have hb := Ch03.coarsePoincareGradient_negativeBesov_le Q a (s := 1 / 4) u
    (by norm_num) hq
  rw [Ch03.scaleNormalizedNegativeBesovVectorNorm_finite_two_eq_cubeBesovNegativeVectorSeminormTwo,
    hg, Ch03.coarsePoincareGradientRHS, coarsePoincare_energy hlam hupper ha hs f hf] at hb
  have hLambda := Ch02.lambdaSq_pos Q a (s := 1 / 4) (q := .finite 2) (by norm_num) hq
  let E := volumeAverage (openCube z ((3 : ℝ) ^ ℓ))
    (fun x => ‖HilbertVec.ofVec (f.grad x)‖ ^ 2)
  change cubeBesovNegativeVectorSeminormTwo Q (1 / 4) g ≤
    K * Real.rpow (Ch02.lambdaSq Q (1 / 4) (.finite 2) a) (-(1 / 2 : ℝ)) *
      Real.sqrt (ν * E) at hb
  rw [mul_assoc, coarsePoincare_normalize hν hσ hLambda] at hb
  let T := Real.sqrt (σ * (Ch02.lambdaSq Q (1 / 4) (.finite 2) a)⁻¹) *
    Interfaces.Energy.blockNormalizedEnergy ν σ (openCube z ((3 : ℝ) ^ ℓ)) f.grad
  change cubeBesovNegativeVectorSeminormTwo Q (1 / 4) g ≤ K * T at hb
  have hT : 0 ≤ T := by
    dsimp only [T, Interfaces.Common.blockNormalizedEnergy]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))
  rw [mul_assoc (max B 1 * K)]
  constructor
  · calc
      _ ≤ B * cubeBesovNegativeVectorSeminormTwo Q (1 / 4) g :=
        hosc z ℓ (1 / 4) (by norm_num) (by norm_num) f
      _ ≤ B * (K * T) := mul_le_mul_of_nonneg_left hb hB.le
      _ ≤ (max B 1 * K) * T := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hK.le) hT
  · have havg : volumeAverageVec (openCube z ((3 : ℝ) ^ ℓ)) f.grad = cubeAverageVec Q g := by
      funext i
      exact Affine.affine_openCube_average z ℓ (fun x => f.grad x i)
    have ht : ‖HilbertVec.ofVec (cubeAverageVec Q g)‖ ≤
        cubeBesovNegativeVectorSeminormTwo Q (1 / 4) g := by
      have hp : ‖HilbertVec.ofVec (cubeAverageVec Q g)‖ =
          cubeBesovNegativeVectorPartialSeminormTwo Q (1 / 4) 0 g := by
        rw [cubeBesovNegativeVectorPartialSeminormTwo]
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton,
          sq_cubeBesovNegativeVectorDepthSeminorm_depth_zero]
        have hsquare : ‖HilbertVec.ofVec (cubeAverageVec Q g)‖ ^ 2 =
            vecNormSq (cubeAverageVec Q g) :=
          HilbertVec.norm_sq_eq_vecDot _
        rw [← hsquare, Real.sqrt_sq (norm_nonneg _)]
      have hm : MemLp g 2 (normalizedCubeMeasure Q) := by
        rw [← hg]
        exact MemLp.of_eval (fun i => u.toH1.grad_memL2_normalizedCubeMeasure i)
      rw [hp, cubeBesovNegativeVectorSeminormTwo]
      exact le_csSup (cubeBesovNegativeVectorPartialSeminormTwo_bddAbove_of_memLp Q
        (by norm_num : (0 : ℝ) < 1 / 4) g hm) ⟨0, rfl⟩
    rw [havg]
    exact (ht.trans hb).trans (by
      change K * T ≤ (max B 1 * K) * T
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK.le (le_max_right _ _)) hT)

end SpontaneousStochasticity.Blocksetup
