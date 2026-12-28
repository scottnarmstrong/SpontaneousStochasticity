module

public import SpontaneousStochasticity.FractionalCaccioppoli.Base
public import SpontaneousStochasticity.FractionalCaccioppoli.Load
public import Homogenization.Ambient.ScalarMatrix

/-! # Molecular energy bound at the base of the rate iteration -/

public section

namespace SpontaneousStochasticity.FractionalCaccioppoli

open Homogenization Homogenization.Book Homogenization.Book.Ch03 MeasureTheory

private theorem caccCenterCube_open {d : ℕ} (m : ℤ) :
    openCube 0 ((3 : ℝ) ^ m) = openCubeSet (originCube d m) := by
  rw [← openCubeAtScale_zero_eq_openCubeSet_originCube, openCubeAtScale_eq_pi_Ioo,
    show Real.rpow 3 (m : ℝ) = (3 : ℝ) ^ m from Real.rpow_intCast 3 m]
  rfl

/-- The rate base bound with a normalized (H^{1/2}) load and a normalized
potential oscillation of size B. An arbitrary skew part, in either
orientation, gives the molecular energy on the left. -/
theorem fractionalCaccioppoli_quarter_base {d : ℕ} [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m : ℤ} {a : CoeffFamily d} {g : Vec d → Vec d}
        (u : H1Function (openCubeSet (originCube d m))) {S ν B : ℝ},
        0 < S →
        MemLp (fun y => HilbertVec.ofVec (g y)) 2 (normalizedCubeMeasure (originCube d m)) →
        MemCubeEuclideanWsp (originCube d m) ⟨1 / 2, by norm_num⟩ FiniteLpExponent.two g →
        let Q := originCube d m
        let Z := Ch02.LambdaS Q (1 / 4) a / S + S / Ch02.lambdaS Q (1 / 4) a
        (∀ φ : H10Function (openCubeSet Q),
          ∫ y in openCubeSet Q, vecDot (matVecMul ((a.coeffOn Q).toCoeffField y) (u.grad y))
            (φ.toH1Function.grad y) ∂volume =
            -(∫ y in openCubeSet Q, vecDot (g y) (φ.toH1Function.grad y) ∂volume)) →
        (∀ᵐ y ∂volumeMeasureOn (openCubeSet Q),
          symmPart ((a.coeffOn Q).toCoeffField y) = scalarMatrix ν) →
        Real.rpow 3 (-2 * (m : ℝ)) *
          normalizedL2SqOnSet (openCubeSet Q)
            (fun y => u.toFun y - integralAverage (openCubeSet Q) u.toFun) ≤ B ^ 2 →
        cubeBesovScaleWeight (-(1 / 2)) Q *
            (cubeEuclideanWspESeminorm Q ⟨1 / 2, by norm_num⟩ FiniteLpExponent.two g).toReal ≤
          S * B →
        ν / S * volumeAverage (openCube 0 ((3 : ℝ) ^ (m - 1)))
            (fun y => vecNormSq (u.grad y)) ≤ C * Z ^ 4 * B ^ 2 := by
  obtain ⟨C, hC, h⟩ := fractionalCaccioppoli_quarter_average (d := d)
  obtain ⟨K, hK, hload⟩ := caccLoad_euclidean_to_legacy (d := d)
  refine ⟨C * (1 + K ^ 2), mul_pos hC (by positivity), ?_⟩
  intro m a g u S ν B hS hg hW Q Z hw hsymm hosc hsize
  let r : FractionalOrder := ⟨1 / 2, by norm_num⟩
  let F : CubeEuclideanWspField Q r FiniteLpExponent.two := ⟨⟨g, hg⟩, hW⟩
  obtain ⟨hreg, hnorm⟩ := hload F
  have hregNeg : Legacy.ForceSobolevRegularity Q (1 / 2) (-g) := by
    intro i
    exact ⟨(hreg i).memLp.neg, (hreg i).memWsp.neg⟩
  let sol : ForcedCubeSolution Q a (-g) :=
    ⟨u, fun φ => by simpa only [Ch02.cubeDomain_coe, Pi.neg_apply, vecDot_neg_left,
      integral_neg] using hw φ⟩
  have he := h sol hS hregNeg
  have hneg : Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q (1 / 2) (-g) =
      Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q (1 / 2) g := by
    unfold Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg ENNReal.toReal (Gagliardo.cubeGagliardoESeminorm_neg Q (1 / 2) 2 (fun y => g y i))
  dsimp only [sol] at he
  rw [hneg] at he
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ (m - 1))
  have hsub : U ⊆ openCubeSet Q := by
    rw [← caccCenterCube_open m]
    have hscale : (3 : ℝ) ^ (m - 1) ≤ (3 : ℝ) ^ m :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    intro y hy i hi
    exact ⟨by linarith only [(hy i hi).1, hscale], by linarith only [(hy i hi).2, hscale]⟩
  have ha : ∀ᵐ y ∂volumeMeasureOn U,
      symmPart ((a.coeffOn Q).toCoeffField y) = scalarMatrix ν :=
    ae_mono (Measure.restrict_mono_set _ hsub) hsymm
  have hE : localizedCoeffEnergyValue U (a.coeffOn Q) u =
      ν * volumeAverage U (fun y => vecNormSq (u.grad y)) := by
    unfold localizedCoeffEnergyValue normalizedSetAverage volumeAverage
    rw [mul_left_comm ν]
    apply congrArg ((volume U).toReal⁻¹ * ·)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ha] with y hy
    simp only [hy, matVecMul_scalarMatrix, vecDot_smul_right, vecNormSq]
  have hsize' : Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q r.1 g ≤ K * (S * B) := by
    exact hnorm.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsize hK.le)
  have hnorm' : Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q r.1 g / S ≤ K * B := by
    apply (div_le_iff₀ hS).mpr
    convert hsize' using 1
    ring
  have hsq := pow_le_pow_left₀ (div_nonneg
      (Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo_nonneg _ _ _) hS.le) hnorm' 2
  change localizedCoeffEnergyValue U (a.coeffOn Q) u / S ≤ _ at he
  rw [hE] at he
  have hZ : 0 ≤ Z :=
    add_nonneg (div_nonneg (Ch02.LambdaSq_finite_pos Q a (by norm_num) (by norm_num)).le hS.le)
      (div_nonneg hS.le (Ch02.lambdaSq_finite_pos Q a (by norm_num) (by norm_num)).le)
  calc
    _ = (ν * volumeAverage U (fun y => vecNormSq (u.grad y))) / S := by
      change ν / S * volumeAverage U _ = _
      ring
    _ ≤ _ := he
    _ ≤ C * Z ^ 4 * (B ^ 2 + (K * B) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hosc hsq) (mul_nonneg hC.le (pow_nonneg hZ 4))
    _ = _ := by ring

end SpontaneousStochasticity.FractionalCaccioppoli
