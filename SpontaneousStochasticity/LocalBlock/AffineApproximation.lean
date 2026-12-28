module

public import SpontaneousStochasticity.LocalBlock.AffineTaylor
public import Algsuperdiff.Section4.Support.NormalizedL2
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepBoundaryHonest
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.SmoothLoad
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # Transfer of the parent comparison to the child affine error -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal

private theorem localBlock_volumeRatio_sqrt_le {d : ℕ} (y z : Vec d) (j r : ℤ) :
    let Q := openCube z ((3 : ℝ) ^ (j + r + 1))
    let V := openCube y ((3 : ℝ) ^ (j + 2))
    Real.sqrt ((volume Q).toReal / (volume V).toReal) ≤
      (3 : ℝ) ^ ((d : ℝ) / 2 * (r : ℝ)) := by
  dsimp only
  rw [Classical.volume_openCube_side z (by positivity),
    Classical.volume_openCube_side y (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← div_pow,
    ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
    show j + r + 1 - (j + 2) = r - 1 by omega]
  rw [← Real.rpow_intCast, ← Real.rpow_natCast, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith only [Nat.cast_nonneg (α := ℝ) d]

/-- The normalized error at the child scale has two terms. The first is the
Taylor error and the second transfers the parent comparison with the normalized
volume ratio. The smooth representative only needs to agree with the harmonic
replacement almost everywhere on the child. -/
theorem localBlock_affineApproximation {d : ℕ} (u w : Vec d → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (hv : ContDiff ℝ 2 v)
    (j k1 k2 : ℤ) (z y : Vec d) {A C : ℝ} (hC : 0 ≤ C) :
    let n1 := j + k1
    let n2 := n1 + k2
    let Q := openCube z ((3 : ℝ) ^ (n2 + 1))
    let V := openCube y ((3 : ℝ) ^ (j + 2))
    let vR := v ∘ toEuc
    let p := fderiv ℝ v (toEuc z)
    let c := v (toEuc y) - p (toEuc y)
    V ⊆ Q → V ⊆ openCube z ((3 : ℝ) ^ (n1 + 2)) →
    w =ᵐ[volume.restrict V] vR →
    MemLp (fun x => u x - w x) 2 (volume.restrict Q) →
    (3 : ℝ) ^ (-n2) * normalizedL2On Q (fun x => u x - w x) ≤ A →
    (∀ x ∈ openCube z ((3 : ℝ) ^ (n1 + 2)),
      ‖fderiv ℝ (fderiv ℝ v) (toEuc x)‖ ≤ C * (3 : ℝ) ^ (-n2)) →
    (3 : ℝ) ^ (-j) * normalizedL2On V (fun x => u x - p (toEuc x) - c) ≤
      (81 / 4 * (d : ℝ) * C) * (3 : ℝ) ^ (-k2) +
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) * A := by
  intro n1 n2 Q V vR p c hQV hsub hw hU hpar hH
  let f := fun x => u x - w x
  let g := fun x => vR x - p (toEuc x) - c
  have hvmeas : MeasurableSet V := (Resolvent.killed_openCube_domain y _).isOpen.measurableSet
  have hQpos : 0 < (volume Q).toReal := by
    dsimp only [Q]
    rw [Classical.volume_openCube_side z (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hVvol : volume V = ENNReal.ofReal (((3 : ℝ) ^ (j + 2)) ^ d) :=
    Classical.volume_openCube_side y (by positivity)
  have hVpos : 0 < (volume V).toReal := by
    rw [hVvol, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hVtop : volume V ≠ ⊤ := by rw [hVvol]; exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (volume.restrict V) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hVtop⟩
  have hg : Continuous g := (hv.continuous.comp toEuc.continuous).sub
    (p.continuous.comp toEuc.continuous) |>.sub continuous_const
  have hg₂ : MemLp g 2 (volume.restrict V) :=
    (Perturb.perturb_memLp_top_of_continuousOn_closure hvmeas
      (Resolvent.killed_openCube_domain y _).isBoundedDomain.isBounded.isCompact_closure
      hg.continuousOn).mono_exponent le_top
  have hf₂ : MemLp f 2 (volume.restrict V) := hU.mono_measure (Measure.restrict_mono hQV le_rfl)
  let D := (81 / 4 * (d : ℝ) * C) * (3 : ℝ) ^ (-k2)
  have hD (x : Vec d) (hx : x ∈ V) : (3 : ℝ) ^ (-j) * |g x| ≤ D :=
    localBlock_affineTaylor v hv hC hsub hH x hx
  have hgD : (3 : ℝ) ^ (-j) * normalizedL2On V g ≤ D := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ (-j)), ← normalizedL2On_const_mul]
    refine normalizedL2On_le_of_ae_abs_le (ENNReal.toReal_pos_iff.mp hVpos).1
      hVtop (by dsimp [D]; positivity) (hg₂.const_mul _) ?_
    filter_upwards [ae_restrict_mem hvmeas] with x hx
    simpa only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ (-j))] using hD x hx
  let R := (k1 + k2 : ℤ)
  have hvol : normalizedL2On V f ≤
      (3 : ℝ) ^ ((d : ℝ) / 2 * (R : ℝ)) * normalizedL2On Q f :=
    (normalizedL2On_le_of_subset hQV hQpos hVpos hU.integrable_sq).trans
      (mul_le_mul_of_nonneg_right (by
        dsimp only [Q, V, n2, n1]
        rw [add_assoc j k1 k2]
        exact localBlock_volumeRatio_sqrt_le y z j R) (normalizedL2On_nonneg Q f))
  have hweight : (3 : ℝ) ^ (-j) * (3 : ℝ) ^ ((d : ℝ) / 2 * (R : ℝ)) =
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (R : ℝ)) * (3 : ℝ) ^ (-n2) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast (3 : ℝ) (-n2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    dsimp only [n2, n1, R]
    push_cast
    ring
  have heq : (fun x => u x - p (toEuc x) - c) =ᵐ[volume.restrict V] fun x => f x + g x := by
    filter_upwards [hw] with x hx
    dsimp only [f, g]
    rw [hx]
    ring
  rw [normalizedL2On_congr_ae heq]
  calc
    _ ≤ (3 : ℝ) ^ (-j) * (normalizedL2On V f + normalizedL2On V g) :=
      mul_le_mul_of_nonneg_left (normalizedL2On_add_le hf₂ hg₂) (by positivity)
    _ ≤ (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (R : ℝ)) * A + D := by
      rw [mul_add]
      refine add_le_add ?_ hgD
      refine (mul_le_mul_of_nonneg_left hvol (by positivity)).trans ?_
      rw [← mul_assoc, hweight, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpar (by positivity)
    _ = _ := add_comm _ _

end SpontaneousStochasticity.LocalBlock
