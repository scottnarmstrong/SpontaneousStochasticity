module

public import SpontaneousStochasticity.Radial.Mollifier
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import SpontaneousStochasticity.Radial.MollificationError
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-! # The buffer between the two cubes in the oscillation comparison -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory Metric Set
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal Convolution

/-- The order-(m) averaging balls fit in a common window inside the
order-(m+3) cube, uniformly on the order-(m+2) cube. -/
theorem radial_oscillation_buffer {d : ℕ} (z : Vec d) (m : ℤ) :
    let r := (3 : ℝ) ^ m
    let V := openCube z ((3 : ℝ) ^ (m + 2))
    let Q := openCube z ((3 : ℝ) ^ (m + 3))
    let W := ball z (9 * r)
    IsOpen Q ∧ IsOpen V ∧ V ⊆ W ∧ W ⊆ Q ∧ W ⊆ innerRegion Q r ∧
      ∀ x ∈ V, ball (toEuc x) (r / 2) ⊆ (toEuc : Vec d → EuclideanSpace ℝ (Fin d)) '' W := by
  intro r V Q W
  have hr : 0 < r := by dsimp [r]; positivity
  have hV : V = ball z (9 * r / 2) := by
    change openCube z ((3 : ℝ) ^ (m + 2)) = _
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), Classical.openCube_eq_supBall _ (by positivity)]
    congr 1
    change r * (3 : ℝ) ^ (2 : ℤ) / 2 = 9 * r / 2
    norm_num
    ring
  have hQ : Q = ball z (27 * r / 2) := by
    change openCube z ((3 : ℝ) ^ (m + 3)) = _
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), Classical.openCube_eq_supBall _ (by positivity)]
    congr 1
    change r * (3 : ℝ) ^ (3 : ℤ) / 2 = 27 * r / 2
    norm_num
    ring
  refine ⟨hQ ▸ isOpen_ball, hV ▸ isOpen_ball, ?_, ?_, ?_, ?_⟩
  · rw [hV]
    exact ball_subset_ball (by linarith only [hr])
  · rw [hQ]
    exact ball_subset_ball (by linarith only [hr])
  · intro x hx y hy
    rw [hQ, mem_ball]
    change dist x z < 9 * r at hx
    rw [mem_closedBall] at hy
    linarith only [dist_triangle y x z, hx, hy, hr]
  · intro x hx y hy
    refine ⟨toEuc.symm y, ?_, toEuc.apply_symm_apply y⟩
    rw [hV, mem_ball] at hx
    change dist (toEuc.symm y) z < 9 * r
    have hb : dist (toEuc.symm y) x < r / 2 := by
      refine (dist_le_euclideanDist _ _).trans_lt ?_
      change euclideanNorm (toEuc.symm y - x) < r / 2
      rw [euclideanNorm_eq_norm_ofVec]
      change ‖toEuc (toEuc.symm y - x)‖ < r / 2
      rw [map_sub, ContinuousLinearEquiv.apply_symm_apply, ← dist_eq_norm]
      exact hy
    linarith only [dist_triangle (toEuc.symm y) x z, hx, hb, hr]

/-- Radial averaging costs at most twice the error of harmonic replacement
on the parent cube, in the unnormalized restricted L² norms. -/
theorem radial_oscillation_le_harmonic_error {d : ℕ} [NeZero d] (z : Vec d) (m : ℤ)
    (ζ : Vec d → ℝ) (hζ : Continuous ζ) (hcs : HasCompactSupport ζ) (hnn : ∀ x, 0 ≤ ζ x)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hzero : ∀ x, (1 / 2 : ℝ) ≤ euclideanNorm x → ζ x = 0) (hmass : ∫ x, ζ x = 1)
    (w h : H1Function (openCube z ((3 : ℝ) ^ (m + 3)))) (hh : IsWeaklyHarmonicOn _ h) :
    let Q := openCube z ((3 : ℝ) ^ (m + 3))
    let V := openCube z ((3 : ℝ) ^ (m + 2))
    let w₀ := Q.indicator w.toFun
    let L := ContinuousLinearMap.lsmul ℝ ℝ
    eLpNorm (fun x => w.toFun x - (radialMollifier ζ m ⋆[L, volume] w₀) x) 2 (volume.restrict V) ≤
      2 * eLpNorm (fun x => w.toFun x - h.toFun x) 2 (volume.restrict Q) := by
  obtain ⟨hQ, hV, hVW, hWQ, hwin, hball⟩ := radial_oscillation_buffer z m
  obtain ⟨hK, hKcs, hKnn, hKrad, hKsupp, hKmass⟩ := radial_mollifier_spec ζ m hζ hcs hnn hrad hzero hmass
  have h := radial_local_mollification_error hQ hV.measurableSet (hVW.trans hWQ)
    measurableSet_ball hVW hWQ (by positivity : 0 < (3 : ℝ) ^ m) hwin hball
    w h hh hK hKcs hKnn (fun hab => hKrad _ _ hab) hKsupp hKmass
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using h

end SpontaneousStochasticity.Radial
