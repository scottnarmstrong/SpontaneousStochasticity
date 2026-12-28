module

public import SpontaneousStochasticity.Radial.Mollifier
public import Homogenization.Sobolev.H1.BasicLemmas
import Algsuperdiff.Section4.Provider.ExcessDecay.SealScalarBase
import Algsuperdiff.Section4.Provider.ExcessDecay.RecutAtoms
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # The oscillation about the mean from the mollified potential -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Convolution BigOperators

/-- The zero extension of a cube Sobolev function can be convolved with the
smooth scaled kernel. Its convolution is globally smooth. -/
theorem radial_mollification_contDiff {d : ℕ} (m : ℤ) {U : Set (Vec d)} (hU : MeasurableSet U)
    (w : H1Function U) (ζ : Vec d → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hcs : HasCompactSupport ζ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U.indicator w.toFun) := by
  have hw : MemLp (U.indicator w.toFun) 2 volume :=
    (memLp_indicator_iff_restrict hU).mpr w.memL2
  have hr : 0 < (3 : ℝ) ^ m := by positivity
  have hKcs : HasCompactSupport (radialMollifier ζ m) := (hcs.comp_smul (inv_ne_zero hr.ne')).mul_left
  have hscale : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => ((3 : ℝ) ^ m)⁻¹ • x) := by fun_prop
  have hK : ContDiff ℝ (⊤ : ℕ∞) (radialMollifier ζ m) := contDiff_const.mul (hζ.comp hscale)
  exact hKcs.contDiff_convolution_left _ hK (hw.locallyIntegrable (by norm_num))

private theorem radial_normalizedVolume_open_eq {d : ℕ} (Q : TriadicCube d) :
    normalizedVolumeMeasureOn (openCubeSet Q) = normalizedCubeMeasure Q := by
  rw [← normalizedVolumeMeasureOn_cubeSet, normalizedVolumeMeasureOn_def, normalizedVolumeMeasureOn_def,
    volume_openCubeSet_eq_volume_cubeSet, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]

/-- Transfer the dimension-only mean-zero Poincaré inequality from a regular
comparison function to the original potential using the L² error of the
comparison. This gives the two terms in (ii)'s last bound. -/
theorem exists_radial_oscillation_mean (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (k : ℤ),
      let Q := originCube d k
      ∀ w u : H1Function (openCubeSet Q),
      eLpNorm (fun x => w.toFun x - volumeAverage (openCubeSet Q) w.toFun) 2
          (normalizedCubeMeasure Q) ≤
        2 * eLpNorm (fun x => w.toFun x - u.toFun x) 2 (normalizedCubeMeasure Q) +
          C * ENNReal.ofReal ((3 : ℝ) ^ k) *
            eLpNorm (fun x => HilbertVec.ofVec (u.grad x)) 2 (normalizedCubeMeasure Q) := by
  let P := unitMeanZeroPoincareConst d
  let C := ENNReal.ofReal (P * (d : ℝ))
  refine ⟨2 * C, ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top, ?_⟩
  intro k Q w u
  let μ := normalizedCubeMeasure Q
  have hm := radial_normalizedVolume_open_eq Q
  have hu : MemLp u.toFun 2 μ := u.memL2_normalizedCubeMeasure
  have hw : MemLp w.toFun 2 μ := w.memL2_normalizedCubeMeasure
  have hF : MemLp (fun x => HilbertVec.ofVec (u.grad x)) 2 μ := by
    rw [memLp_piLp_iff]
    exact fun i => u.grad_memL2_normalizedCubeMeasure i
  have hp := eLpNorm_sub_average_translatedCube_le_meanZeroPoincare
    (c := (0 : Vec d)) (m := k) (j := k) (by simp) u
  simp only [zero_add, Set.image_id'] at hp
  rw [radial_normalizedVolume_open_eq] at hp
  have hc (i : Fin d) : (eLpNorm (fun x => u.grad x i) 2 μ).toReal ≤
      (eLpNorm (fun x => HilbertVec.ofVec (u.grad x)) 2 μ).toReal := by
    have hi := u.grad_memL2_normalizedCubeMeasure i
    apply (ENNReal.toReal_le_toReal hi.eLpNorm_ne_top hF.eLpNorm_ne_top).mpr
    apply eLpNorm_mono hi.aestronglyMeasurable
    intro x
    exact (norm_le_pi_norm _ i).trans (HilbertVec.norm_le_norm_ofVec _)
  have hs : (∑ i : Fin d, (eLpNorm (fun x => u.grad x i) 2 μ).toReal) ≤
      (d : ℝ) * (eLpNorm (fun x => HilbertVec.ofVec (u.grad x)) 2 μ).toReal := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hc i))
  let c := volumeAverage (openCubeSet Q) u.toFun
  have huC : MemLp (fun x => u.toFun x - c) 2 μ := hu.sub (memLp_const c)
  have hgrad : eLpNorm (fun x => u.toFun x - c) 2 μ ≤
      C * ENNReal.ofReal ((3 : ℝ) ^ k) * eLpNorm (fun x => HilbertVec.ofVec (u.grad x)) 2 μ := by
    apply (ENNReal.toReal_le_toReal huC.eLpNorm_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        hF.eLpNorm_ne_top)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (3 : ℝ) ^ k),
      ENNReal.toReal_ofReal (mul_nonneg (unitMeanZeroPoincareConst_nonneg d) (Nat.cast_nonneg _))]
    calc
      _ ≤ P * (3 : ℝ) ^ k * ((d : ℝ) * (eLpNorm (fun x => HilbertVec.ofVec (u.grad x)) 2 μ).toReal) :=
        hp.trans (mul_le_mul_of_nonneg_left hs
          (mul_nonneg (unitMeanZeroPoincareConst_nonneg d) (by positivity)))
      _ = _ := by ring
  have hvol : volume (openCubeSet Q) ≠ 0 := by
    rw [volume_openCubeSet_eq_volume_cubeSet]
    intro hz
    have hp := cubeVolume_pos Q
    rw [← volume_cubeSet_toReal, hz, ENNReal.toReal_zero] at hp
    exact (lt_irrefl _ hp)
  have hmean := eLpNorm_sub_volumeAverage_le_two_mul (A := openCubeSet Q)
    hvol (volume_openCubeSet_lt_top Q).ne
    (by rw [hm]; exact hw.aestronglyMeasurable) c
  rw [hm] at hmean
  have he : (fun x => w.toFun x - c) = (fun x => w.toFun x - u.toFun x) + (fun x => u.toFun x - c) := by
    funext x
    simp only [Pi.add_apply, sub_add_sub_cancel]
  rw [he] at hmean
  have ha := eLpNorm_add_le (μ := μ) (f := fun x => w.toFun x - u.toFun x)
    (g := fun x => u.toFun x - c) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine hmean.trans ((mul_le_mul_right ha _).trans ?_)
  rw [mul_add, mul_assoc (2 : ℝ≥0∞) C, mul_assoc (2 : ℝ≥0∞)]
  exact add_le_add le_rfl (mul_le_mul_right hgrad _)

end SpontaneousStochasticity.Radial
