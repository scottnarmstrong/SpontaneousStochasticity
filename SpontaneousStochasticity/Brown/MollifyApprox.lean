module

public import Homogenization.Ambient.Euclidean
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Compact mollifiers for stopped tests

The support radii decrease to zero while staying below a prescribed interior
margin. Normalization preserves a global bound on the mollified functions.
-/

public section

namespace SpontaneousStochasticity.Brown

open Homogenization MeasureTheory Filter Set Metric
open scoped ENNReal Convolution Topology

variable {d : ℕ}

/-- A bump with support radius `δ/(n+1)` in the supremum metric. -/
@[expose] noncomputable def brownianMollifier (δ : Set.Ioi (0 : ℝ)) (n : ℕ) :
    ContDiffBump (0 : Vec d) where
  rIn := δ.1 / ((n : ℝ) + 1) / 2
  rOut := δ.1 / ((n : ℝ) + 1)
  rIn_pos := div_pos (div_pos δ.property (by positivity)) (by norm_num)
  rIn_lt_rOut := half_lt_self (div_pos δ.property (by positivity))

/-- Convolution with the normalized compact bump. -/
@[expose] noncomputable def brownianMollify (δ : Set.Ioi (0 : ℝ)) (n : ℕ) (g : Vec d → ℝ) :
    Vec d → ℝ :=
  (brownianMollifier δ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

theorem brownianMollifier_rOut_le (δ : Set.Ioi (0 : ℝ)) (n : ℕ) :
    (brownianMollifier (d := d) δ n).rOut ≤ δ.1 :=
  div_le_self δ.property.le (le_add_of_nonneg_left (Nat.cast_nonneg n))

theorem brownianMollify_contDiff (δ : Set.Ioi (0 : ℝ)) (n : ℕ)
    {g : Vec d → ℝ} (hg : LocallyIntegrable g volume) :
    ContDiff ℝ (⊤ : ℕ∞) (brownianMollify δ n g) :=
  (brownianMollifier δ n).hasCompactSupport_normed.contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (brownianMollifier δ n).contDiff_normed hg

theorem brownianMollify_hasCompactSupport (δ : Set.Ioi (0 : ℝ)) (n : ℕ)
    {g : Vec d → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (brownianMollify δ n g) :=
  (brownianMollifier δ n).hasCompactSupport_normed.convolution
    (L := ContinuousLinearMap.lsmul ℝ ℝ) hg

theorem brownianMollify_tendsto (δ : Set.Ioi (0 : ℝ))
    {g : Vec d → ℝ} (hg : AEStronglyMeasurable g volume) {x : Vec d} (hx : ContinuousAt g x) :
    Tendsto (fun n => brownianMollify δ n g x) atTop (𝓝 (g x)) := by
  apply ContDiffBump.convolution_tendsto_right (φ := fun n => brownianMollifier δ n)
    (g := fun _ => g) (k := fun _ => x) ?_ (Eventually.of_forall fun _ => hg)
    (hx.tendsto.comp tendsto_snd) tendsto_const_nhds
  change Tendsto (fun n : ℕ => δ.1 / ((n : ℝ) + 1)) atTop (𝓝 0)
  rw [show (fun n : ℕ => δ.1 / ((n : ℝ) + 1)) =
    fun n : ℕ => δ.1 * ((n : ℝ) + 1)⁻¹ from funext fun _ => div_eq_mul_inv _ _]
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  simpa only [mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp h).const_mul δ.1

theorem brownianMollify_norm_le (δ : Set.Ioi (0 : ℝ)) (n : ℕ)
    {g : Vec d → ℝ} {M : ℝ} (hg : ∀ x, ‖g x‖ ≤ M) (x : Vec d) :
    ‖brownianMollify δ n g x‖ ≤ M := by
  let K := (brownianMollifier (d := d) δ n).normed volume
  have hK : Integrable K volume := (brownianMollifier δ n).integrable_normed
  have hOne : ∫ t : Vec d, K t = 1 := (brownianMollifier δ n).integral_normed
  change ‖(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ≤ M
  rw [convolution_def]
  calc
    _ ≤ ∫ t : Vec d, K t * M :=
      norm_integral_le_of_norm_le (hK.mul_const _) (Eventually.of_forall fun t => by
        change ‖K t * g (x - t)‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg ((brownianMollifier δ n).nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hg _) ((brownianMollifier δ n).nonneg_normed t))
    _ = _ := by rw [integral_mul_const, hOne, one_mul]

end SpontaneousStochasticity.Brown
