module

public import SpontaneousStochasticity.Gauge.Recentered
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Homogenization.Ambient.CoefficientFieldHilbert
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Cutoff coefficients and their constant-skew gauges -/

public section

namespace SpontaneousStochasticity.Holdercut

open Homogenization MeasureTheory Filter Set
open SpontaneousStochasticity.Classical SpontaneousStochasticity.Gauge
open Algsuperdiff.Section3.Cutoff
open scoped ENNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

private noncomputable def matrixAction : Mat d →ₗ[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) where
  toFun := HilbertVec.applyMat
  map_add' a b := by
    ext x i
    simp [HilbertVec.applyMat_apply, add_matVecMul, HilbertVec.ofVec]
  map_smul' c a := by
    ext x i
    simp [HilbertVec.applyMat_apply, smul_matVecMul, HilbertVec.ofVec]

/-- The Euclidean matrix action is linear in the coefficient. -/
theorem holdercut_applyMat_sub (a b : Mat d) :
    HilbertVec.applyMat (a - b) = HilbertVec.applyMat a - HilbertVec.applyMat b :=
  (matrixAction (d := d)).map_sub a b

/-- The operator norm and the matrix coordinate topology are compatible. -/
theorem holdercut_applyMat_uniformContinuous :
    UniformContinuous (HilbertVec.applyMat (d := d)) :=
  (matrixAction (d := d)).toContinuousLinearMap.uniformContinuous

private theorem essSup_sub_tendsto_zero {ι : Type*} {p : Filter ι} {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) {F : ι → CoeffField d} {b : CoeffField d}
    (h : TendstoUniformlyOn F b p Q) :
    Tendsto (fun i => eLpNormEssSup (fun x => HilbertVec.applyMat (F i x - b x))
      (volume.restrict Q)) p (𝓝 0) := by
  have hc := holdercut_applyMat_uniformContinuous.comp_tendstoUniformlyOn h
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    by_cases htop : ε = ∞
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop,
        (ENNReal.ofReal_toReal htop).le⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc δ hδ] with i hi
  refine (eLpNormEssSup_le_of_ae_bound ((ae_restrict_mem hQ).mono fun x hx => ?_)).trans hδε
  have hix := hi x hx
  rw [dist_comm, dist_eq_norm] at hix
  change ‖matrixAction (F i x) - matrixAction (b x)‖ < δ at hix
  rw [← map_sub] at hix
  exact hix.le

/-- Equation (B.5) on any bounded measurable window. The same choice of sign
multiplies the finite stream, the constant gauge, and the anchored limit. -/
theorem holdercut_anchored {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (sign : ℝ) {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (hbounded : Bornology.IsBounded Q) :
    Tendsto (fun L : ℤ => eLpNormEssSup (fun x =>
      HilbertVec.applyMat (sign • cutoff L (cutoffSampleOfOmegaReg hgamma.1 j) x -
        sign • finiteShellIncrement j.1 0 L 0 - sign • anchoredStream hgamma j x))
        (volume.restrict Q)) atTop (𝓝 0) := by
  have h := recenteredCutoff_tendstoUniformlyOn_bounded hgamma j hbounded
  have hsign : UniformContinuous (fun M : Mat d => sign • M) :=
    (sign • ContinuousLinearMap.id ℝ (Mat d)).uniformContinuous
  have hh := essSup_sub_tendsto_zero hQ (hsign.comp_tendstoUniformlyOn h)
  simp only [Function.comp_apply, smul_sub] at hh
  exact hh

/-- The origin-centered triadic cube uses the same recentered coefficient limit. -/
theorem holdercut_anchored_triadicCube {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (sign : ℝ) (M : ℕ+) :
    Tendsto (fun L : ℤ => eLpNormEssSup (fun x =>
      HilbertVec.applyMat (sign • cutoff L (cutoffSampleOfOmegaReg hgamma.1 j) x -
        sign • finiteShellIncrement j.1 0 L 0 - sign • anchoredStream hgamma j x))
        (volume.restrict (triadicCube d M : Set (Vec d)))) atTop (𝓝 0) := by
  apply holdercut_anchored hgamma j sign (triadicCube d M).isOpen.measurableSet
  change Bornology.IsBounded (openCube 0 ((3 : ℝ) ^ (M : ℕ)) : Set (Vec d))
  rw [openCube_eq_supBall 0 (by positivity)]
  exact Metric.isBounded_ball

/-- The finite representatives have a constant index for finite target
cutoff, and index m+i at the infinite target cutoff. -/
theorem holdercut_coefficient_approximation {Q : Set (Vec d)} (m : ℤ)
    (b : ℤ → CoeffField d) (bInf : CoeffField d) (c : ℤ → Mat d)
    (hc : ∀ L, matTranspose (c L) = -c L)
    (hlimit : Tendsto (fun L : ℤ => eLpNormEssSup (fun x =>
      HilbertVec.applyMat (b L x - c L - bInf x)) (volume.restrict Q)) atTop (𝓝 0))
    (L : Option ℤ) (hL : ∀ l ∈ L, m ≤ l) :
    ∃ (l : ℕ → ℤ) (k : ℕ → Mat d),
      (∀ i, m ≤ l i) ∧ (∀ j ∈ L, ∀ i, l i = j) ∧
      (∀ i, matTranspose (k i) = -k i) ∧
      Tendsto (fun i => eLpNormEssSup (fun x =>
        HilbertVec.applyMat (b (l i) x - k i - (L.elim bInf b) x))
          (volume.restrict Q)) atTop (𝓝 0) := by
  cases L with
  | none =>
    refine ⟨fun i => m + (i : ℤ), fun i => c (m + (i : ℤ)), ?_, ?_, fun _ => hc _, ?_⟩
    · intro i
      exact le_add_of_nonneg_right (Int.natCast_nonneg i)
    · simp
    · exact hlimit.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  | some L =>
    refine ⟨fun _ => L, fun _ => 0, fun _ => hL L (by simp), ?_, fun _ => by rw [show matTranspose (0 : Mat d) = 0 from Matrix.transpose_zero, neg_zero], ?_⟩
    · intro j hj i
      simpa only [Option.mem_def, Option.some.injEq, eq_comm] using hj
    · simp only [Option.elim_some, sub_zero, sub_self, HilbertVec.applyMat_zero]
      change Tendsto (fun _ : ℕ => eLpNormEssSup
        (0 : Vec d → HilbertVec d →L[ℝ] HilbertVec d) (volume.restrict Q)) atTop (𝓝 0)
      have hz : eLpNormEssSup (0 : Vec d → HilbertVec d →L[ℝ] HilbertVec d)
          (volume.restrict Q) = 0 := by
        have hle := eLpNormEssSup_le_of_ae_bound
          (μ := volume.restrict Q) (f := (0 : Vec d → HilbertVec d →L[ℝ] HilbertVec d))
          (C := 0) (Eventually.of_forall fun _ => norm_zero.le)
        rw [ENNReal.ofReal_zero] at hle
        exact le_antisymm hle (by positivity)
      rw [hz]
      exact tendsto_const_nhds

end SpontaneousStochasticity.Holdercut
