module

public import SpontaneousStochasticity.PathResults.HeatImages.Spatial
import SpontaneousStochasticity.Sharp.Heat.Generator
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The time derivative through the initial time by finite image approximations -/

public section

namespace SpontaneousStochasticity.PathResults.HeatImages

open Homogenization MeasureTheory Set Filter Sharp
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {z : Vec d} {r : ℝ} {f : Wave d}

theorem average_continuous (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    (A : Set (Tile d)) (x : Vec d) : Continuous (fun t => average t (images z r A f) x) := by
  obtain ⟨_,hb⟩ := (regular_images hr hf A).bound
  exact (joint (smooth_images hr hf A).continuous hb).comp
    (continuous_id.prodMk continuous_const)

private theorem component (h : Regular f) (s : ℝ) (x : Vec d) (L : ℂ →L[ℝ] ℝ) :
    heat s (L ∘ f) x = L (average s f x) := by
  obtain ⟨_,hb⟩ := h.bound
  exact L.integral_comp_comm (shift_int h.smooth.continuous hb s x)

private theorem finite_deriv (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    (A : Finset (Tile d)) (x : Vec d) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => average t (images z r A f) x)
      (average s (images z r A (lap f)) x) (Ici 0) s := by
  let g := images z r A f
  have hg : Regular g := regular_images hr hf A
  have hl : Regular (lap g) := by
    unfold g
    rw [lap_images hr hf]
    exact regular_images hr (test_lap hf) A
  have h (L : ℂ →L[ℝ] ℝ) (he : euclideanCoordLaplacian (L ∘ g) = L ∘ lap g) :
      HasDerivWithinAt (fun t => L (average t g x))
        (L (average s (lap g) x)) (Ici 0) s := by
    have H := Heat.heat_hasDerivWithinAt (L ∘ g) (L.contDiff.comp hg.smooth)
      ((compact_images hf A.finite_toSet).comp_left (map_zero L)) s hs x
    rw [he, component hl] at H
    simpa only [component hg] using H
  have hR := h Complex.reCLM (by funext y; simp [lap, Function.comp_def])
  have hI := h Complex.imCLM (by funext y; simp [lap, Function.comp_def])
  have H := hR.ofReal_comp.add (hI.ofReal_comp.mul_const Complex.I)
  rw [← lap_images hr hf A]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_add_im] at H
  exact H.congr_of_mem (fun t _ => (Complex.re_add_im _).symm) hs

private theorem finite_increment (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    (A : Finset (Tile d)) (x : Vec d) (s : ℝ) (hs : 0 ≤ s) :
    (∫ t in (0 : ℝ)..s, average t (images z r A (lap f)) x) =
      average s (images z r A f) x - average 0 (images z r A f) x := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
    (average_continuous hr hf A x).continuousOn
  · intro t ht
    exact (finite_deriv hr hf A x t ht.1.le).mono (fun u hu => ht.1.le.trans (le_of_lt hu))
  · exact (average_continuous hr (test_lap hf) A x).intervalIntegrable _ _

theorem images_bound (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) (A : Set (Tile d)) (x : Vec d) :
    ‖images z r A f x‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_zero] using
    iterated_images_le hr hf A 0 (B := B) (by simpa only [norm_iteratedFDeriv_zero]) x

private theorem limit_images (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    (x : Vec d) (s : ℝ) :
    Tendsto (fun A : Finset (Tile d) => average s (images z r A f) x) atTop
      (𝓝 (average s (images z r univ f) x)) := by
  obtain ⟨B,hB⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2.1
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Eventually.of_forall fun A =>
      (shift_int (smooth_images hr hf A).continuous (images_bound hr hf hB A) s x).1
  · exact Eventually.of_forall fun A => ae_of_all _ fun _ => images_bound hr hf hB A _
  · exact integrable_const _
  · refine ae_of_all _ fun y => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_finset_mem_atTop (index z r (x+y))] with A hA
    simp only [images, indicator_of_mem (mem_univ _), indicator_of_mem
      (show index z r (x+y) ∈ (A : Set (Tile d)) from hA)]

private theorem increment (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    (x : Vec d) (s : ℝ) (hs : 0 ≤ s) :
    (∫ t in (0 : ℝ)..s, average t (images z r univ (lap f)) x) =
      average s (images z r univ f) x - average 0 (images z r univ f) x := by
  have hl := test_lap hf
  obtain ⟨B,hB⟩ := hl.1.continuous.bounded_above_of_compact_support hl.2.1
  have h : Tendsto (fun A : Finset (Tile d) =>
      ∫ t in (0 : ℝ)..s, average t (images z r A (lap f)) x) atTop
      (𝓝 (∫ t in (0 : ℝ)..s, average t (images z r univ (lap f)) x)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · exact Eventually.of_forall fun A => (average_continuous hr hl A x).aestronglyMeasurable
    · exact Eventually.of_forall fun A => ae_of_all _ fun t _ =>
        average_le (images_bound hr hl hB A) t x
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun t _ => limit_images hr hl x t
  simp_rw [fun A => finite_increment hr hf A x s hs] at h
  exact tendsto_nhds_unique h ((limit_images hr hf x s).sub (limit_images hr hf x 0))

/-- The right derivative at zero follows from the same integral identity as at positive times. -/
theorem time_deriv (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    (x : Vec d) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => average t (images z r univ f) x)
      (average s (images z r univ (lap f)) x) (Ici 0) s := by
  have hc := average_continuous hr (test_lap hf) univ x
  have H := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine (H.add_const (average 0 (images z r univ f) x)).hasDerivWithinAt.congr_of_mem ?_ hs
  intro t ht
  exact (eq_sub_iff_add_eq.mp (increment hr hf x t ht)).symm

end

end SpontaneousStochasticity.PathResults.HeatImages
