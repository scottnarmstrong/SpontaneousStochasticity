module

public import SpontaneousStochasticity.PathResults.HeatImages.Laplacian
import SpontaneousStochasticity.Sharp.Heat.Translation
import SpontaneousStochasticity.Sharp.Heat.Product
import SpontaneousStochasticity.Sharp.Heat.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Spatial derivatives and continuity of Gaussian averages -/

public section

namespace SpontaneousStochasticity.PathResults.HeatImages

open Homogenization MeasureTheory Set Filter Sharp
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {z : Vec d} {r : ℝ} {f : Wave d}

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def average (s : ℝ) (g : Vec d → E) (x : Vec d) : E :=
  ∫ y, g (x + y) ∂Spectrum.heatLaw d s.toNNReal

theorem standard (s : ℝ) {g : Vec d → E} (hg : Continuous g) (x : Vec d) :
    average s g x = ∫ y, g (x + Real.sqrt (2 * s.toNNReal : NNReal) • y)
      ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
  let σ : Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  have hrate : Brown.brownianVarianceRate σ = 2 := by
    apply Subtype.ext
    norm_num [Brown.brownianVarianceRate, σ]
  have he : (Spectrum.heatLaw d s.toNNReal).map (fun y => x + y) =
      Brown.brownianHeatSemigroup d σ s.toNNReal x := by
    rw [Brown.brownianHeatSemigroup_apply, hrate]
    exact Heat.heat_translate_measure s x
  unfold average
  rw [← integral_map (by fun_prop : Measurable (fun y => x + y)).aemeasurable
    hg.aestronglyMeasurable, he, Brown.brownianHeatSemigroup_apply_map, hrate,
    integral_map (by fun_prop : Measurable (fun y : Vec d =>
      x + Real.sqrt (2 * s.toNNReal : NNReal) • y)).aemeasurable hg.aestronglyMeasurable]

theorem average_zero [CompleteSpace E] {g : Vec d → E} (hg : Continuous g) (x : Vec d) :
    average 0 g x = g x := by
  rw [standard 0 hg]
  simp

theorem joint {g : Vec d → E} (hg : Continuous g) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B) :
    Continuous (fun p : ℝ × Vec d => average p.1 g p.2) := by
  simp_rw [standard _ hg]
  exact Heat.continuous_standard_average g hg B hb

omit [NormedSpace ℝ E] in
theorem shift_int {g : Vec d → E} (hg : Continuous g) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B)
    (s : ℝ) (x : Vec d) :
    Integrable (fun y => g (x+y)) (Spectrum.heatLaw d s.toNNReal) :=
  Integrable.of_bound (hg.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    B (ae_of_all _ fun _ => hb _)

theorem average_le {g : Vec d → E} {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B) (s : ℝ) (x : Vec d) :
    ‖average s g x‖ ≤ B := Heat.translation_average_norm_le _ g x B hb

/-- Smoothness with global bounds at each derivative order. -/
structure Regular (g : Wave d) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) g
  bounds : ∀ n : ℕ, ∃ B, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ B

theorem regular_images (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    (A : Set (Tile d)) : Regular (images z r A f) := by
  refine ⟨smooth_images hr hf A, fun n => ?_⟩
  obtain ⟨B,hB⟩ := (hf.1.continuous_iteratedFDeriv (m := n) (by simp)
    ).bounded_above_of_compact_support (hf.2.1.iteratedFDeriv n)
  exact ⟨B, iterated_images_le hr hf A n hB⟩

theorem Regular.bound (h : Regular f) : ∃ B, ∀ x, ‖f x‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_zero] using h.bounds 0

theorem Regular.deriv_bound (h : Regular f) : ∃ B, ∀ x, ‖fderiv ℝ f x‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_one] using h.bounds 1

theorem Regular.deriv_eq (h : Regular f) (s : ℝ) :
    fderiv ℝ (average s f) = average s (fderiv ℝ f) := by
  funext x
  obtain ⟨B,hB⟩ := h.bound
  obtain ⟨D,hD⟩ := h.deriv_bound
  exact (Heat.hasFDerivAt_translation_average (Spectrum.heatLaw d s.toNNReal)
    f (fderiv ℝ f) h.smooth.continuous (h.smooth.continuous_fderiv (by simp))
    (fun y => (h.smooth.differentiable (by simp) y).hasFDerivAt) B D hB hD x).fderiv

private theorem Regular.deriv_step (h : Regular f) (s : ℝ) (n : ℕ) (x : Vec d) :
    HasFDerivAt (average s (iteratedFDeriv ℝ n f))
      (average s (fderiv ℝ (iteratedFDeriv ℝ n f)) x) x := by
  obtain ⟨B,hB⟩ := h.bounds n
  obtain ⟨D,hD⟩ := h.bounds (n+1)
  have hd := h.smooth.differentiable_iteratedFDeriv
    (m := n) (by exact_mod_cast ENat.natCast_lt_top n)
  have hc : Continuous (fderiv ℝ (iteratedFDeriv ℝ n f)) := by
    rw [fderiv_iteratedFDeriv]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Vec d) ℂ).continuous.comp
      (h.smooth.continuous_iteratedFDeriv (by simp))
  exact Heat.hasFDerivAt_translation_average (Spectrum.heatLaw d s.toNNReal)
    _ _ (h.smooth.continuous_iteratedFDeriv (by simp)) hc (fun y => (hd y).hasFDerivAt) B D hB
    (fun y => by rw [norm_fderiv_iteratedFDeriv]; exact hD y) x

theorem Regular.iterated_eq (h : Regular f) (s : ℝ) (n : ℕ) :
    iteratedFDeriv ℝ n (average s f) = average s (iteratedFDeriv ℝ n f) := by
  induction n with
  | zero =>
    funext x
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, average]
    exact ((continuousMultilinearCurryFin0 ℝ (Vec d) ℂ).symm.toLinearIsometry.integral_comp_comm
      (fun y => f (x+y))).symm
  | succ n ih =>
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, (h.deriv_step s n x).fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, average]
    exact (LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := Spectrum.heatLaw d s.toNNReal)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Vec d) ℂ).symm.toLinearIsometry
      (fun y => fderiv ℝ (iteratedFDeriv ℝ n f) (x+y))).symm

theorem Regular.smooth_average (h : Regular f) (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (average s f) := by
  have hd (n : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ n (average s f)) := by
    rw [h.iterated_eq]
    exact fun x => (h.deriv_step s n x).differentiableAt
  exact contDiff_iff_continuous_differentiable.mpr
    ⟨fun n _ => (hd n).continuous, fun n _ => hd n⟩

/-- The spatial Laplacian commutes with Gaussian averaging of bounded smooth data. -/
theorem Regular.lap_average (h : Regular f) (s : ℝ) :
    lap (average s f) = average s (lap f) := by
  funext x
  rw [lap_apply (h.smooth_average s), h.iterated_eq]
  obtain ⟨B,hB⟩ := h.bounds 2
  have hi := shift_int (h.smooth.continuous_iteratedFDeriv (by simp)) hB s x
  unfold average
  simp_rw [ContinuousMultilinearMap.integral_apply hi, lap_apply h.smooth]
  rw [integral_finsetSum]
  intro i _
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Vec d) ℂ
    (fun _ => basisVec i)).integrable_comp hi

end

end SpontaneousStochasticity.PathResults.HeatImages
