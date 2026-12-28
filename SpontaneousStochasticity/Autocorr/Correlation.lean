module

public import SpontaneousStochasticity.Interfaces.Autocorr
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Deterministic estimates for the scalar autocorrelation -/

public section

namespace SpontaneousStochasticity.Autocorr

open Homogenization MeasureTheory
open Interfaces.Autocorr

variable {d : ℕ}

private noncomputable def translateLp (y : Vec d) :
    Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) :=
  Lp.compMeasurePreservingₗ ℝ (fun x => x + y)
    (by simpa only [Measure.restrict_univ] using measurePreserving_add_right volume y)

private theorem translateLp_ae (y : Vec d)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) :
    translateLp y f =ᵐ[volume] fun x => f (x + y) := by
  have h : translateLp y f =ᵐ[volume.restrict Set.univ] fun x => f (x + y) :=
    Lp.coeFn_compMeasurePreserving f _
  exact ae_mono (le_of_eq Measure.restrict_univ.symm) h

private theorem translateLp_norm (y : Vec d)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) :
    ‖translateLp y f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f _

private theorem scalarAutocorrelation_inner
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (y : Vec d) :
    scalarAutocorrelation f y = inner ℝ f (translateLp y f) := by
  rw [scalarAutocorrelation, L2.inner_def]
  rw [show (∫ x, inner ℝ (f x) (translateLp y f x) ∂volume.restrict Set.univ) =
      ∫ x, inner ℝ (f x) (translateLp y f x) from by
    exact congrArg (fun μ => ∫ x, inner ℝ (f x) (translateLp y f x) ∂μ) Measure.restrict_univ]
  apply integral_congr_ae
  filter_upwards [translateLp_ae y f] with x hx
  rw [hx, Real.inner_apply]

/-- Reflection of the separation leaves the real autocorrelation unchanged. -/
theorem scalarAutocorrelation_neg
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (y : Vec d) :
    scalarAutocorrelation f (-y) = scalarAutocorrelation f y := by
  unfold scalarAutocorrelation
  rw [← integral_add_right_eq_self (fun x => f x * f (x + -y)) y]
  simp only [add_neg_cancel_right, mul_comm]

/-- Cauchy–Schwarz bounds the real autocorrelation uniformly in the separation. -/
theorem scalarAutocorrelation_abs_le
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (y : Vec d) :
    |scalarAutocorrelation f y| ≤ ‖f‖ ^ 2 := by
  rw [scalarAutocorrelation_inner, ← Real.norm_eq_abs, sq]
  exact (norm_inner_le_norm f _).trans_eq (by rw [translateLp_norm])

/-- The uniform estimate for changing the datum in the autocorrelation. -/
theorem scalarAutocorrelation_abs_sub_le
    (f g : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (y : Vec d) :
    |scalarAutocorrelation f y - scalarAutocorrelation g y| ≤
      ‖f - g‖ * (‖f‖ + ‖g‖) := by
  rw [scalarAutocorrelation_inner, scalarAutocorrelation_inner, ← Real.norm_eq_abs]
  have h :
      inner ℝ f (translateLp y f) - inner ℝ g (translateLp y g) =
        inner ℝ (f - g) (translateLp y f) + inner ℝ g (translateLp y (f - g)) := by
    rw [map_sub, inner_sub_left, inner_sub_right, sub_add_sub_cancel]
  rw [h]
  calc
    _ ≤ ‖inner ℝ (f - g) (translateLp y f)‖ +
        ‖inner ℝ g (translateLp y (f - g))‖ := norm_add_le _ _
    _ ≤ ‖f - g‖ * ‖f‖ + ‖g‖ * ‖f - g‖ := by
      simpa only [translateLp_norm] using
        add_le_add (norm_inner_le_norm (f - g) (translateLp y f))
          (norm_inner_le_norm g (translateLp y (f - g)))
    _ = _ := by rw [mul_add, mul_comm ‖g‖]

/-- The spatial integral of the shifted product gives the correlation at the separation. -/
theorem integral_autocorr_shifted_product
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (a b : Vec d) :
    (∫ x, f (x + a) * f (x + b)) = scalarAutocorrelation f (a - b) := by
  rw [scalarAutocorrelation, ← integral_add_right_eq_self (fun x => f x * f (x + (a - b))) b]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change f (x + a) * f (x + b) = f (x + b) * f ((x + b) + (a - b))
    rw [show (x + b) + (a - b) = x + a by abel, mul_comm]

/-- At every pair of shifts the product is absolutely integrable, uniformly in the shifts. -/
theorem integrable_autocorr_shifted_product
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (a b : Vec d) :
    Integrable (fun x => f (x + a) * f (x + b)) ∧
      (∫ x, ‖f (x + a) * f (x + b)‖) ≤ ‖f‖ ^ 2 := by
  let μ : Measure (Vec d) := volume.restrict Set.univ
  let g (y : Vec d) : Lp ℝ 2 μ := translateLp y f
  have he (y : Vec d) : g y =ᵐ[volume] fun x => f (x + y) := translateLp_ae y f
  have hi : Integrable (fun x => inner ℝ (g a x) (g b x)) μ := L2.integrable_inner _ _
  have hv : (volume : Measure (Vec d)) = μ := Measure.restrict_univ.symm
  have hi' : Integrable (fun x => inner ℝ (g a x) (g b x)) volume :=
    hi.mono_measure (le_of_eq hv)
  have he' : (fun x => inner ℝ (g a x) (g b x)) =ᵐ[volume]
      (fun x => f (x + a) * f (x + b)) := by
    filter_upwards [he a, he b] with x ha hb
    rw [Real.inner_apply, ha, hb]
  refine ⟨hi'.congr he', ?_⟩
  let ha (y : Vec d) : MemLp (fun x => ‖g y x‖) 2 μ := (Lp.memLp (g y)).norm
  let u (y : Vec d) : Lp ℝ 2 μ := (ha y).toLp _
  have hun (y : Vec d) : ‖u y‖ = ‖f‖ := by
    change ‖(ha y).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, ← translateLp_norm y f, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (ha y).aestronglyMeasurable
      (Lp.aestronglyMeasurable (g y)) (ae_of_all _ fun x => norm_norm (g y x))
  have hue (y : Vec d) : u y =ᵐ[volume] fun x => ‖g y x‖ :=
    ae_mono (le_of_eq hv) (MemLp.coeFn_toLp (ha y))
  have heq : (∫ x, ‖f (x + a) * f (x + b)‖) = inner ℝ (u a) (u b) := by
    rw [L2.inner_def]
    have hm : (∫ x, inner ℝ (u a x) (u b x) ∂μ) =
        ∫ x, inner ℝ (u a x) (u b x) :=
      congrArg (fun m => ∫ x, inner ℝ (u a x) (u b x) ∂m) hv.symm
    rw [hm]
    apply integral_congr_ae
    filter_upwards [hue a, hue b, he a, he b] with x hua hub hga hgb
    rw [Real.inner_apply, hua, hub, hga, hgb, norm_mul]
  rw [heq, sq]
  have hnorm : ‖inner ℝ (u a) (u b)‖ ≤ ‖u a‖ * ‖u b‖ := norm_inner_le_norm _ _
  exact (le_abs_self _).trans (by simpa only [hun, Real.norm_eq_abs] using hnorm)

/-- The correlation is Borel in the separation. -/
theorem measurable_scalarAutocorrelation
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) :
    Measurable (scalarAutocorrelation f) := by
  have hf : Measurable f := (Lp.stronglyMeasurable f).measurable
  have h : Measurable (fun p : Vec d × Vec d => f p.2 * f (p.2 + p.1)) :=
    (hf.comp measurable_snd).mul (hf.comp (measurable_snd.add measurable_fst))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

end SpontaneousStochasticity.Autocorr
