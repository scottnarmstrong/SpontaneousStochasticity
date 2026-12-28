module

public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderInteriorGrad
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.ConstMulAction

/-! # The source radial mollifier at integer cutoff scales -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder

/-- The rescaled kernel \\(3^{-dm}\\zeta(3^{-m}x)\\) from §5.2. -/
@[expose] noncomputable def radialMollifier {d : ℕ} (ζ : Vec d → ℝ) (m : ℤ) (x : Vec d) : ℝ :=
  (((3 : ℝ) ^ m) ^ d)⁻¹ * ζ (((3 : ℝ) ^ m)⁻¹ • x)

/-- Scaling to the cutoff preserves radiality, mass and nonnegativity, and
scales the support radius to (3^m/2). The Euclidean coordinate kernel has
the same normalization because `toEuc` preserves volume. -/
theorem radial_mollifier_spec {d : ℕ} (ζ : Vec d → ℝ) (m : ℤ)
    (hζ : Continuous ζ) (hcs : HasCompactSupport ζ) (hnn : ∀ x, 0 ≤ ζ x)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hzero : ∀ x, (1 / 2 : ℝ) ≤ euclideanNorm x → ζ x = 0)
    (hmass : ∫ x, ζ x = 1) :
    let K := radialMollifier ζ m ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d)
    Continuous K ∧ HasCompactSupport K ∧ (∀ x, 0 ≤ K x) ∧
      (∀ a b, ‖a‖ = ‖b‖ → K a = K b) ∧
      (∀ x, (3 : ℝ) ^ m / 2 ≤ ‖x‖ → K x = 0) ∧ ∫ x, K x = 1 := by
  let r := (3 : ℝ) ^ m
  have hr : 0 < r := by dsimp [r]; positivity
  have hscale : Continuous (fun x : Vec d => r⁻¹ • x) := by fun_prop
  have hζcomp : Continuous (fun x : Vec d => ζ (r⁻¹ • x)) := hζ.comp hscale
  have hκ : Continuous (radialMollifier ζ m) := continuous_const.mul hζcomp
  have hκcs : HasCompactSupport (radialMollifier ζ m) :=
    (hcs.comp_smul (inv_ne_zero hr.ne')).mul_left
  have hnorm (x : EuclideanSpace ℝ (Fin d)) : euclideanNorm (toEuc.symm x) = ‖x‖ := by
    rw [euclideanNorm_eq_norm_ofVec]
    rfl
  refine ⟨hκ.comp toEuc.symm.continuous, hκcs.comp_homeomorph toEuc.symm.toHomeomorph,
    fun _ => mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (hnn _), ?_, ?_, ?_⟩
  · intro a b hab
    change (r ^ d)⁻¹ * ζ (r⁻¹ • toEuc.symm a) = (r ^ d)⁻¹ * ζ (r⁻¹ • toEuc.symm b)
    exact congrArg ((r ^ d)⁻¹ * ·) (hrad (a := r⁻¹ • toEuc.symm a) (b := r⁻¹ • toEuc.symm b)
      (by simp only [euclideanNorm_smul, hnorm, hab]))
  · intro x hx
    change (r ^ d)⁻¹ * ζ (r⁻¹ • toEuc.symm x) = 0
    rw [hzero, mul_zero]
    rw [euclideanNorm_smul, hnorm, abs_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
    exact (le_div_iff₀ hr).2 (by linarith only [hx])
  · change (∫ x, radialMollifier ζ m (toEuc.symm x)) = 1
    have hmap := (measurePreserving_toEuc d).integral_comp (measurableEmbedding_toEuc d)
      (radialMollifier ζ m ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d))
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at hmap
    rw [← hmap]
    change (∫ x, (r ^ d)⁻¹ * ζ (r⁻¹ • x)) = 1
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume ζ _ (hR := inv_nonneg.mpr hr.le),
      Module.finrank_pi, Fintype.card_fin, hmass, smul_eq_mul, mul_one, inv_pow, inv_inv,
      inv_mul_cancel₀ (pow_pos hr d).ne']

end SpontaneousStochasticity.Radial
