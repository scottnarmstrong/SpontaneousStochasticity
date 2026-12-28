module

public import Homogenization.Book.Ch03.Theorems.SobolevPublic
public import Homogenization.Sobolev.Fractional.EuclideanGagliardoCoordinateBridgeP

/-! # Euclidean fractional loads for Caccioppoli -/

public section

namespace SpontaneousStochasticity.FractionalCaccioppoli

open Homogenization Homogenization.Book Homogenization.Book.Ch03 MeasureTheory
open scoped ENNReal

private theorem caccAmbientKernel_aestronglyMeasurable {d : ℕ} {Q : TriadicCube d}
    {s : FractionalOrder} (F : CubeEuclideanWspField Q s FiniteLpExponent.two) :
    AEStronglyMeasurable (cubeAmbientHilbertWspKernel s FiniteLpExponent.two F.toField)
      (Gagliardo.gagliardoCubeMeasure Q) := by
  let : SFinite (cubeMeasure Q) := by unfold cubeMeasure; infer_instance
  let f : Vec d → HilbertVec d := fun x => HilbertVec.ofVec (F.toField x)
  have hnorm : AEStronglyMeasurable f (normalizedCubeMeasure Q) :=
    F.euclideanMemLp.aestronglyMeasurable
  have hc : AEStronglyMeasurable f (cubeMeasure Q) :=
    ⟨hnorm.mk f, hnorm.stronglyMeasurable_mk,
      Gagliardo.ae_normalizedCubeMeasure_iff.mp hnorm.ae_eq_mk⟩
  have hf := hnorm.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := normalizedCubeMeasure Q) (ν := cubeMeasure Q))
  have hg := hc.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := normalizedCubeMeasure Q) (ν := cubeMeasure Q))
  have hs : Measurable (fun z : Vec d × Vec d =>
      dist z.1 z.2 ^ (-(s.1 + (d : ℝ) / FiniteLpExponent.two.exponent.toReal))) :=
    (measurable_fst.dist measurable_snd).pow_const _
  unfold Gagliardo.gagliardoCubeMeasure
  convert hs.aestronglyMeasurable.smul (hf.sub hg) using 1
  funext z
  simp only [cubeAmbientHilbertWspKernel_apply, f]
  congr 1

private theorem caccLoad_component_aestronglyMeasurable {d : ℕ} {Q : TriadicCube d}
    {s : FractionalOrder} (F : CubeEuclideanWspField Q s FiniteLpExponent.two) (i : Fin d) :
    AEStronglyMeasurable (Gagliardo.gagliardoKernel s.1 2 (fun x => F.toField x i))
      (Gagliardo.gagliardoCubeMeasure Q) := by
  have hc := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp_aestronglyMeasurable
    (caccAmbientKernel_aestronglyMeasurable F)
  simpa only [cubeAmbientHilbertWspKernel_coordinate, FiniteLpExponent.two_exponent] using hc

private theorem caccLoad_component_le_ambient {d : ℕ} {Q : TriadicCube d}
    {s : FractionalOrder} (F : CubeEuclideanWspField Q s FiniteLpExponent.two) (i : Fin d) :
    Gagliardo.cubeGagliardoESeminorm Q s.1 2 (fun x => F.toField x i) ≤
      cubeAmbientHilbertWspESeminorm Q s FiniteLpExponent.two F.toField := by
  rw [Gagliardo.Internal.cubeGagliardoESeminorm_def, cubeAmbientHilbertWspESeminorm]
  simp only [FiniteLpExponent.two_exponent]
  apply eLpNorm_mono_enorm (caccLoad_component_aestronglyMeasurable F i)
  intro z
  have hcoord := cubeAmbientHilbertWspKernel_coordinate s FiniteLpExponent.two F.toField z i
  rw [FiniteLpExponent.two_exponent] at hcoord
  rw [← hcoord]
  exact PiLp.enorm_apply_le _ _

/-- Componentwise Gagliardo regularity and its scaled seminorm are controlled
by the exact Euclidean fractional load with a dimension-only constant. -/
theorem caccLoad_euclidean_to_legacy {d : ℕ} [NeZero d] :
    ∃ B : ℝ, 0 < B ∧
      ∀ {Q : TriadicCube d} {s : FractionalOrder}
        (F : CubeEuclideanWspField Q s FiniteLpExponent.two),
        Legacy.ForceSobolevRegularity Q s.1 F.toField ∧
          Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q s.1 F.toField ≤
            B * cubeBesovScaleWeight (-s.1) Q *
              (cubeEuclideanWspESeminorm Q s FiniteLpExponent.two F.toField).toReal := by
  let p := FiniteLpExponent.two
  let K := (cubeEuclideanWspMetricComparisonConstant d p) ^ (1 / 2 : ℝ)
  have hp : p.exponent.toReal = 2 := by norm_num [p]
  have hKtop : K < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (cubeEuclideanWspMetricComparisonConstant_lt_top d p).ne
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hKpos : 0 < K.toReal := by
    refine ENNReal.toReal_pos ?_ hKtop.ne
    unfold K cubeEuclideanWspMetricComparisonConstant
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hd _)) ENNReal.ofReal_ne_top).ne'
  refine ⟨d * K.toReal, mul_pos hd hKpos, ?_⟩
  intro Q s F
  let A := cubeAmbientHilbertWspESeminorm Q s p F.toField
  let E := cubeEuclideanWspESeminorm Q s p F.toField
  have hA := caccAmbientKernel_aestronglyMeasurable F
  have hsq : A ^ (2 : ℝ) ≤ cubeEuclideanWspMetricComparisonConstant d p * E ^ (2 : ℝ) := by
    simpa only [hp] using
      cubeAmbientHilbertWspESeminorm_rpow_le_metricComparisonConstant_mul Q s p F.toField hA
  have hhalf := ENNReal.rpow_le_rpow hsq (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (2 * (1 / 2) : ℝ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hhalf
  have hfinite : K * E < ∞ := ENNReal.mul_lt_top hKtop F.eSeminorm_lt_top
  constructor
  · intro i
    refine ⟨cubeEuclideanLp_coordinate_memLp F.toCubeEuclideanLpField i, ?_⟩
    apply Gagliardo.memWsp_iff.mpr
    exact ⟨caccLoad_component_aestronglyMeasurable F i,
      ((caccLoad_component_le_ambient F i).trans hhalf).trans_lt hfinite⟩
  · have hcomp (i : Fin d) :
        Ch01.Legacy.fractionalSobolevSeminorm Q s.1 2 (fun y => F.toField y i) ≤ K.toReal * E.toReal := by
      exact (ENNReal.toReal_mono hfinite.ne ((caccLoad_component_le_ambient F i).trans hhalf)).trans_eq
        ENNReal.toReal_mul
    unfold Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo
    calc
      _ ≤ cubeBesovScaleWeight (-s.1) Q * ∑ _i : Fin d, (K.toReal * E.toReal) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcomp i)
          (cubeBesovScaleWeight_nonneg _ _)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change _ = (d : ℝ) * K.toReal * cubeBesovScaleWeight (-s.1) Q * E.toReal
        ring

end SpontaneousStochasticity.FractionalCaccioppoli
