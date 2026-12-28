module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.PathResults.HeatImages.Time
import SpontaneousStochasticity.PathResults.HeatImages.Boundary
import SpontaneousStochasticity.PathResults.HeatImages.Green
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PenalizationEverywhere

/-! # Dirichlet heat on cubes by the method of images -/

public section

namespace SpontaneousStochasticity.PathResults.HeatImages

open Homogenization MeasureTheory Set Filter Sharp
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {z : Vec d} {r : ℝ} {f : Wave d}

private theorem sup_bound (hf : smoothTest (openCube z r) f) (x : Vec d) :
    ‖f x‖ ≤ (eLpNorm f ∞ (volume.restrict (openCube z r))).toReal := by
  by_cases hx : x ∈ openCube z r
  · have hQ : IsOpen (openCube z r) :=
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    have hm : MemLp f ∞ (volume.restrict (openCube z r)) :=
      (hf.1.continuous.memLp_of_hasCompactSupport hf.2.1).restrict _
    refine DivergenceFormProcess.Form.le_of_ae_le_of_continuousOn hQ
      hf.1.continuous.norm.continuousOn continuousOn_const ?_ x hx
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (openCube z r))]
      with y hy
    have h : ‖f y‖ₑ ≤ eLpNorm f ∞ (volume.restrict (openCube z r)) := by
      rwa [eLpNorm_exponent_top hm.aestronglyMeasurable]
    simpa only [toReal_enorm] using ENNReal.toReal_mono hm.eLpNorm_ne_top h
  · have hz : f x = 0 := by
      by_contra hn
      exact hx (hf.2.2 (subset_closure hn))
    rw [hz,norm_zero]
    exact ENNReal.toReal_nonneg

private theorem gradient_bound (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ x ∈ openCube z r, ‖fderiv ℝ f x‖ ≤ B)
    (s : ℝ) (x : Vec d) :
    ‖fderiv ℝ (average s (images z r univ f)) x‖ ≤ B := by
  have he (y : Vec d) : ‖fderiv ℝ f y‖ ≤ B := by
    by_cases hy : y ∈ openCube z r
    · exact h y hy
    · rw [fderiv_of_notMem_tsupport ℝ (fun ht => hy (hf.2.2 ht)), norm_zero]
      exact hb
  rw [(regular_images hr hf univ).deriv_eq]
  apply average_le
  simpa only [norm_iteratedFDeriv_one] using iterated_images_le hr hf univ 1 (B := B)
    (by simpa only [norm_iteratedFDeriv_one])

private theorem lap_iterate (hr : 0 < r) (hf : smoothTest (openCube z r) f) (k : ℕ) :
    smoothTest (openCube z r) (lap^[k] f) ∧
    ∀ t : ℝ, lap^[k] (average t (images z r univ f)) =
      average t (images z r univ (lap^[k] f)) := by
  induction k with
  | zero => exact ⟨hf, fun _ => rfl⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨test_lap ih.1, fun t => ?_⟩
    rw [ih.2, (regular_images hr ih.1 univ).lap_average, lap_images hr ih.1]

private theorem scaled_deriv (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (x : Vec d) :
    HasDerivWithinAt (fun t => average (a*t) (images z r univ f) x)
      ((a : ℂ) * lap (average (a*s) (images z r univ f)) x) (Ici 0) s := by
  have h : HasDerivWithinAt (fun t : ℝ => a*t) a (Ici 0) s := by
    simpa using ((hasDerivAt_id s).const_mul a).hasDerivWithinAt
  have hm : MapsTo (fun t : ℝ => a*t) (Ici 0) (Ici 0) :=
    fun _ ht => mul_nonneg ha.le ht
  rw [(regular_images hr hf univ).lap_average, lap_images hr hf, ← Complex.real_smul]
  exact (time_deriv hr hf x _ (hm hs)).scomp s h hm

/-- The Dirichlet evolution in Lemma 9.1 has the heat equation and the Green
identity at every Laplacian order, with the gradient bound used in Lemma 9.8. -/
theorem dirichletHeat : dirichletHeatStmt := by
  intro d _ z r a hr ha Q f hf H
  have he (g : Wave d) : PathResults.dirichletHeat z r a g =
      fun s => average (a*s) (images z r univ g) := by
    unfold PathResults.dirichletHeat
    rw [odd_eq hr]
    rfl
  have hH : H = fun s => average (a*s) (images z r univ f) := he f
  have hreg := regular_images hr hf univ
  have hclock : Continuous (fun p : ℝ × Vec d => (a*p.1,p.2)) :=
    (continuous_const.mul continuous_fst).prodMk continuous_snd
  rw [hH]
  refine ⟨?_, ?_, fun _ _ => hreg.smooth_average _, ?_, ?_, ?_⟩
  · intro x hx
    simp only [mul_zero]
    by_cases h : x ∈ Q
    · rw [average_zero hreg.smooth.continuous, images_inside hr x h]
    · have hz : f x = 0 := by
        by_contra hn
        exact h (hf.2.2 (subset_closure hn))
      rw [average_boundary hr hf 0 x hx h, hz]
  · intro s _ x
    rw [odd_eq hr]
    obtain ⟨_,hb⟩ := hreg.bound
    exact shift_int hreg.smooth.continuous hb (a*s) x
  · simp_rw [hreg.deriv_eq]
    obtain ⟨_,hb⟩ := hreg.deriv_bound
    exact ((joint (hreg.smooth.continuous_fderiv (by simp)) hb).comp hclock).continuousOn
  · exact fun _ hb h s _ x _ => gradient_bound hr hf hb h (a*s) x
  · intro k D
    obtain ⟨hk,heq⟩ := lap_iterate hr hf k
    have hD : D = fun s => average (a*s) (images z r univ (lap^[k] f)) :=
      funext fun _ => heq _
    rw [hD]
    have hR := regular_images hr hk univ
    constructor
    · obtain ⟨_,hb⟩ := hR.bound
      exact ((joint hR.smooth.continuous hb).comp hclock).continuousOn
    intro s hs
    have hz := average_boundary hr hk (a*s)
    refine ⟨?_, hz, ?_, fun x _ => scaled_deriv hr hk ha hs x,
      green hr (hR.smooth_average _) hz a⟩
    · rw [he]
      exact fun _ _ => rfl
    · exact fun x _ => average_le (images_bound hr hk (sup_bound hk) univ) (a*s) x

end

end SpontaneousStochasticity.PathResults.HeatImages
