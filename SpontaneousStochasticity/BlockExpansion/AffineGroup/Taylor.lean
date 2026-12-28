module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
import all SpontaneousStochasticity.LocalBlock.ParentOscillation
import all SpontaneousStochasticity.LocalBlock.FractionalLoad
import SpontaneousStochasticity.LocalBlock.SlopeCoordinates
import SpontaneousStochasticity.LocalBlock.AffineApproximation
import SpontaneousStochasticity.LocalBlock.HarmonicInterior
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.Foundations.PoincareLpIntegral

/-! # Oscillation and Taylor estimates uniform in the group widths -/

public section

namespace SpontaneousStochasticity.BlockExpansion.AffineGroup

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing
open Interfaces.Dirmean Interfaces.Blocksetup Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open LocalBlock Algsuperdiff.Section4.Provider.ExcessDecay.Schauder

/-- On the outer cube the scaled oscillation only loses the bounded factor
three to the power of the regularity constant. -/
theorem parentOscillation {d : ℕ} [NeZero d] {m h n : ℤ} {R₀ : ℝ}
    (hmn : m ≤ n) {β σ : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 4)
    (hscale : (3 : ℝ) ^ (β * (h : ℝ)) ≤ (3 : ℝ)^R₀)
    (z : Vec d) (V : Set (Vec d)) (u : Vec d → ℝ) (F : Vec d → Vec d)
    (hpair : holderPairNorm (m + h) β σ V u F ≤ 1) :
    let U := openCube z ((3 : ℝ) ^ (n + 2))
    U ⊆ V → IntegrableOn u U →
      ∀ x ∈ U, |u x - volumeAverage U u| ≤ 9 * (3 : ℝ)^R₀ * (d : ℝ) * (3 : ℝ) ^ n := by
  intro U hUV hu x hx
  let R := (3 : ℝ) ^ (n + 2)
  have hR : 0 < R := by dsimp [R]; positivity
  have hU : MeasurableSet U := by
    rw [show U = Metric.ball z (R / 2) from Classical.openCube_eq_supBall z hR]
    exact measurableSet_ball
  have hvol : volume U = ENNReal.ofReal (R ^ d) := Classical.volume_openCube_side z hR
  have hvolR : 0 < (volume U).toReal := by
    rw [hvol, ENNReal.toReal_ofReal (by positivity)]
    positivity
  let : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.ofReal_lt_top⟩
  let B := 9 * (3 : ℝ)^R₀ * (d : ℝ) * (3 : ℝ) ^ n
  have hpoint (y : Vec d) (hy : y ∈ U) : ‖u x - u y‖ ≤ B := by
    rw [Real.norm_eq_abs]
    refine (localBlock_pairOscillation_point (m + h) β σ V u F hpair (hUV hx) (hUV hy)).trans ?_
    have ht := localBlock_euclideanDist_le_cube_side hR hx hy
    have hα : 0 ≤ 1 - β := by linarith only [hβ₁]
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have hd' : (d : ℝ) ^ (1 - β) ≤ d := by
      exact (Real.rpow_le_rpow_of_exponent_le hd (sub_le_self 1 hβ)).trans_eq (Real.rpow_one _)
    have hR' : R ^ (1 - β) = R * (3 : ℝ) ^ (-β * ((n + 2 : ℤ) : ℝ)) := by
      rw [show R = (3 : ℝ) ^ (n + 2) from rfl, ← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_intCast 3 (n + 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      ring
    calc
      _ ≤ (3 : ℝ) ^ (β * ((m + h : ℤ) : ℝ)) * (((d : ℝ) * R) ^ (1 - β)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (euclideanDist_nonneg _ _) ht hα) (by positivity)
      _ = (3 : ℝ) ^ (β * ((m + h - (n + 2) : ℤ) : ℝ)) * ((d : ℝ) ^ (1 - β) * R) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ (d : ℝ)) hR.le, hR']
        have he : (3 : ℝ) ^ (β * ((m + h : ℤ) : ℝ)) *
            (3 : ℝ) ^ (-β * ((n + 2 : ℤ) : ℝ)) =
            (3 : ℝ) ^ (β * ((m + h - (n + 2) : ℤ) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          congr 1
          push_cast
          ring
        rw [← he]
        ac_rfl
      _ ≤ (3 : ℝ)^R₀ * ((d : ℝ) * R) := by
        have hle : (3 : ℝ) ^ (β * ((m + h - (n + 2) : ℤ) : ℝ)) ≤ (3 : ℝ)^R₀ := by
          refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ?_).trans hscale
          exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (by omega)) hβ
        exact mul_le_mul hle (mul_le_mul_of_nonneg_right hd' hR.le) (by positivity) (by positivity)
      _ = _ := by
        dsimp [B, R]
        rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        norm_num
        ring
  have hInt : IntegrableOn (fun y => ‖u x - u y‖) U :=
    ((integrable_const (u x)).sub hu).norm
  have hv : volume U ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hcmp := setIntegral_mono_on hInt (integrableOn_const hv) hU hpoint
  rw [setIntegral_const, smul_eq_mul, measureReal_def] at hcmp
  rw [← Real.norm_eq_abs]
  exact (norm_sub_integralAverage_le_volumeAverage_integral_norm_sub hu x hvolR).trans
    ((mul_le_mul_of_nonneg_left hcmp (inv_nonneg.mpr hvolR.le)).trans_eq (by
      rw [← mul_assoc, inv_mul_cancel₀ hvolR.ne', one_mul]))

/-- Harmonic interior estimates give a single slope and one intercept per cell.
The ratios of volumes multiply only the comparison error. -/
theorem parentTaylor (d : ℕ) (R₀ : ℝ) [NeZero d] :
    ∃ C' C : ℝ, 0 < C' ∧ 0 < C ∧
    ∀ (j k1 k2 : ℤ) (_hk2 : 2 ≤ k2) (z : Vec d) (c A : ℝ),
      let n1 := j + k1
      let n2 := n1 + k2
      let Q := openCube z ((3 : ℝ) ^ (n2 + 1))
      ∀ (u v : H1Function Q),
        IsWeaklyHarmonicOn Q v →
        (∀ᵐ x ∂volume.restrict Q, |v.toFun x - c| ≤ 9 * (3 : ℝ)^R₀ * (d : ℝ) * (3 : ℝ) ^ n2) →
        (3 : ℝ) ^ (-n2) * normalizedL2On Q (fun x => u.toFun x - v.toFun x) ≤ A →
        ∃ p : Vec d, vecNorm p ≤ C' ∧
          ∀ y : Vec d, let V := openCube y ((3 : ℝ) ^ (j + 2))
          V ⊆ openCube z ((3 : ℝ) ^ (n1 + 2)) →
          ∃ c' : ℝ,
            (3 : ℝ) ^ (-j) * normalizedL2On V (fun x => u.toFun x - vecDot p x - c') ≤
              C * (3 : ℝ) ^ (-k2) + (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) * A := by
  obtain ⟨C, hC, hH⟩ := localBlock_weakHarmonicInterior d
  let Cs := Real.sqrt (d : ℝ) * (3 * (3 : ℝ)^R₀ * d * C)
  let H := (3 : ℝ)^R₀ * (d : ℝ) * C
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hH₀ : 0 < H := by dsimp only [H]; positivity
  refine ⟨Cs, 81 / 4 * (d : ℝ) * H, by dsimp only [Cs]; positivity, by positivity, ?_⟩
  intro j k1 k2 hk2 z c A n1 n2 Q u v hv hOsc hpar
  let R := (3 : ℝ) ^ (n2 + 1)
  let B := (3 : ℝ) ^ n2
  let M := 9 * (3 : ℝ)^R₀ * (d : ℝ) * B
  have hB : 0 < B := by dsimp only [B]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hr : R = 3 * B := by
    dsimp only [R, B]
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm]
  obtain ⟨vR, hvR, ha, hp, hess⟩ := hH z R c M hR (by dsimp only [M]; positivity) v hv hOsc
  let V := vR ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d)
  let pL := fderiv ℝ V (toEuc z)
  obtain ⟨p, hpL, hpn⟩ := localBlock_slopeCoordinates pL
  have hp' : ‖pL‖ ≤ 3 * (3 : ℝ)^R₀ * (d : ℝ) * C := hp.trans_eq (by
    rw [hr]
    dsimp only [M]
    field_simp
    ring)
  refine ⟨p, hpn.trans (mul_le_mul_of_nonneg_left hp' (Real.sqrt_nonneg _)), ?_⟩
  intro y U hU
  have hR₃ : R / 3 = B := by rw [hr]; ring
  have hScale : (3 : ℝ) ^ (n1 + 2) ≤ B :=
    zpow_le_zpow_right₀ (by norm_num) (by dsimp only [B, n2]; omega)
  have hsub {r r' : ℝ} (h₁ : 0 < r) (h₂ : 0 < r') (hr : r ≤ r') :
      openCube z r ⊆ openCube z r' := by
    rw [Classical.openCube_eq_supBall z h₁, Classical.openCube_eq_supBall z h₂]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right hr (by norm_num))
  have hsmall : openCube z ((3 : ℝ) ^ (n1 + 2)) ⊆ openCube z (R / 3) := by
    rw [hR₃]
    exact hsub (by positivity) hB hScale
  have hU₂ : U ⊆ openCube z (2 * R / 3) := hU.trans (hsmall.trans
    (hsub (by positivity) (by positivity) (by linarith only [hR])))
  have hUQ : U ⊆ Q := hU₂.trans (hsub (by positivity) hR (by linarith only [hR]))
  have hV : ContDiff ℝ 2 V := (hvR.of_le (by simp)).comp toEuc.symm.contDiff
  have hvEq : (fun x => V (toEuc x)) = vR := by
    funext x
    simp only [V, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hAE : v.toFun =ᵐ[volume.restrict U] V ∘ toEuc := by
    rw [show V ∘ toEuc = vR from hvEq]
    exact ha.symm.filter_mono (ae_mono (Measure.restrict_mono hU₂ le_rfl))
  have hess' (x : Vec d) (hx : x ∈ openCube z ((3 : ℝ) ^ (n1 + 2))) :
      ‖fderiv ℝ (fderiv ℝ V) (toEuc x)‖ ≤ H * (3 : ℝ) ^ (-n2) := by
    refine (hess x (hsmall hx)).trans_eq ?_
    rw [hr, zpow_neg]
    dsimp only [M, H, B]
    field_simp
    ring
  refine ⟨V (toEuc y) - pL (toEuc y), ?_⟩
  have hApprox := localBlock_affineApproximation u.toFun v.toFun V hV j k1 k2 z y hH₀.le
    hUQ hU hAE (u.memL2.sub v.memL2) hpar hess'
  change (3 : ℝ) ^ (-j) * normalizedL2On U
    (fun x => u.toFun x - pL (toEuc x) - (V (toEuc y) - pL (toEuc y))) ≤ _ at hApprox
  simpa only [hpL] using hApprox

end SpontaneousStochasticity.BlockExpansion.AffineGroup
