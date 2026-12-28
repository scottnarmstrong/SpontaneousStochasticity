module

public import SpontaneousStochasticity.PathResults.Interfaces.Response
import SpontaneousStochasticity.Sharp.Flip.Tails
import SpontaneousStochasticity.Sharp.Flip.HeatEnvelope
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! # Mass and exterior mass of the two Gaussian factors -/

public section

namespace SpontaneousStochasticity.PathResults.FreeResponse

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

open Flip Spectrum

variable {R t l u : ℝ}

/-- The tail retained by the localization estimate. -/
@[expose] def SmallTail (d : ℕ) (R l γ : ℝ) : Prop :=
  ∀ σ : ℝ≥0, 0 < σ → (σ : ℝ) ≤ 2*R^2 →
    heatLaw d σ (openCube 0 (l/9))ᶜ ≤ ENNReal.ofReal (γ^4)

theorem cube_iff (hl : 0 < l) (x : Vec d) :
    x ∈ openCube 0 l ↔ ‖x‖ < l/2 := by
  rw [Classical.openCube_eq_supBall _ hl, Metric.mem_ball, dist_zero_right]

theorem cube_meas (hl : 0 < l) : MeasurableSet (openCube (0 : Vec d) l) := by
  rw [Classical.openCube_eq_supBall _ hl]
  exact Metric.isOpen_ball.measurableSet

theorem SmallTail.real (htail : SmallTail d R l γ) (hu : 0 < u) (hu' : u ≤ 2*R^2) :
    (heatLaw d u.toNNReal).real (openCube 0 (l/9))ᶜ ≤ γ^4 := by
  have h := htail _ (Real.toNNReal_pos.mpr hu) (by rwa [Real.coe_toNNReal _ hu.le])
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h)

theorem SmallTail.density_tail (htail : SmallTail d R l γ) (hl : 0 < l)
    (hu : 0 < u) (hu' : u ≤ 2*R^2) :
    (∫ x in (openCube (0 : Vec d) (l/9))ᶜ, density u x) ≤ γ^4 := by
  have h := htail.real hu hu'
  rw [Measure.real, heatLaw, gaussian_product_density _ hu,
    withDensity_apply _ (cube_meas (by positivity)).compl,
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable u).restrict
      (ae_of_all _ (density_nonneg u)),
    ENNReal.toReal_ofReal (integral_nonneg (density_nonneg _))] at h
  exact h

abbrev Pair (d : ℕ) := Vec d × Vec d
abbrev pairVol (d : ℕ) : Measure (Pair d) := volume.prod volume

/-- The joint density in final and initial coordinates. -/
@[expose] def weight (R u : ℝ) (p : Pair d) : ℝ :=
  density (R^2) p.2 * density u (p.1-p.2)

theorem weight_pos (R u : ℝ) (p : Pair d) : 0 ≤ weight R u p :=
  mul_nonneg (density_nonneg ..) (density_nonneg ..)

theorem density_joint {X : Type*} [MeasurableSpace X] {f : X → ℝ} {g : X → Vec d}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => density (f x) (g x)) := by
  unfold density
  apply Finset.measurable_prod
  intro i _
  exact ProbabilityTheory.measurable_uncurry_gaussianPDFReal.comp
    (measurable_const.prodMk ((measurable_const.mul hf.real_toNNReal).prodMk
      ((measurable_pi_apply i).comp hg)))

private theorem shear {f g : Vec d → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p : Pair d => f p.2 * g (p.1-p.2)) (pairVol d) ∧
    (∫ p : Pair d, f p.2 * g (p.1-p.2) ∂pairVol d) = (∫ x, f x) * ∫ z, g z := by
  have h := hf.mul_prod hg
  have hm := measurePreserving_prod_sub_swap (volume : Measure (Vec d)) volume
  refine ⟨hm.integrable_comp_of_integrable h, ?_⟩
  have he := integral_map hm.measurable.aemeasurable
    (h.aestronglyMeasurable.mono_ac hm.map_eq.absolutelyContinuous)
  rw [hm.map_eq, integral_prod_mul] at he
  exact he.symm

theorem weight_mass (d : ℕ) (hR : 0 < R) (hu : 0 < u) :
    Integrable (weight (d := d) R u) (pairVol d) ∧
    (∫ p, weight R u p ∂pairVol d) = 1 := by
  obtain ⟨hi, h⟩ := shear (density_integrable (d := d) (R^2)) (density_integrable u)
  rw [density_integral_one _ (by positivity), density_integral_one _ hu, one_mul] at h
  exact ⟨hi, h⟩

/-- Outside the cube either the starting point or the increment is outside
the inner ninth. The two tails therefore suffice without a convolution formula. -/
theorem exterior_mass (hR : 0 < R) (hl : 0 < l) (htail : SmallTail d R l γ)
    (hu : 0 < u) (hu' : u ≤ 2*R^2) :
    let S := {p : Pair d | p.1 ∉ openCube 0 l}
    (∫ p in S, weight R u p ∂pairVol d) ≤ 2*γ^4 := by
  intro S
  let T := (openCube (0 : Vec d) (l/9))ᶜ
  have hm : MeasurableSet T := (cube_meas (by positivity)).compl
  have hs : MeasurableSet S := (cube_meas hl).compl.preimage measurable_fst
  obtain ⟨ha, he⟩ := shear ((density_integrable (R^2)).indicator hm) (density_integrable u)
  obtain ⟨hb, hf⟩ := shear (density_integrable (R^2)) ((density_integrable u).indicator hm)
  rw [integral_indicator hm, density_integral_one _ hu, mul_one] at he
  rw [integral_indicator hm, density_integral_one _ (by positivity), one_mul] at hf
  rw [← integral_indicator hs]
  apply (integral_mono (((weight_mass d hR hu).1).indicator hs) (ha.add hb) _).trans
  · simp only [Pi.add_apply]
    rw [integral_add ha hb, he, hf, two_mul]
    exact add_le_add (htail.density_tail hl (by positivity) (by nlinarith))
      (htail.density_tail hl hu hu')
  intro p
  have h1 := density_nonneg (R^2) p.2
  have h2 := density_nonneg u (p.1-p.2)
  simp only [Pi.add_apply]
  by_cases h : p ∈ S
  swap
  · rw [indicator_of_notMem h]
    exact add_nonneg (mul_nonneg (indicator_nonneg (fun _ _ => density_nonneg ..) _) h2)
      (mul_nonneg h1 (indicator_nonneg (fun _ _ => density_nonneg ..) _))
  rw [indicator_of_mem h, weight]
  by_cases h' : p.2 ∈ T
  · rw [indicator_of_mem h']
    exact le_add_of_nonneg_right (mul_nonneg h1 (indicator_nonneg (fun _ _ => density_nonneg ..) _))
  by_cases h'' : p.1-p.2 ∈ T
  · rw [indicator_of_mem h'', indicator_of_notMem h', zero_mul, zero_add]
  have hx : p.2 ∈ openCube 0 (l/9) := not_not.mp h'
  have hy : p.1 - p.2 ∈ openCube 0 (l/9) := not_not.mp h''
  rw [cube_iff (by positivity : 0 < l/9)] at hx hy
  exact False.elim (h ((cube_iff hl _).2 (by
    linarith [norm_sub_le p.1 p.2, norm_add_le (p.1-p.2) p.2,
      show ‖p.1 - p.2 + p.2‖ = ‖p.1‖ by rw [sub_add_cancel]])))

end

end SpontaneousStochasticity.PathResults.FreeResponse
