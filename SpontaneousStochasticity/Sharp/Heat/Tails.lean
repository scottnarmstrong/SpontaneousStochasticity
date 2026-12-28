module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Heat.Product
import SpontaneousStochasticity.Gauss.BrownianExit
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Gaussian endpoint tails in the cube metric -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization MeasureTheory ProbabilityTheory MarkovProcess Brown Gauss Set
open scoped NNReal ENNReal

noncomputable section

variable {d : ℕ}

/-- The probability of a Gaussian increment outside a cube is bounded by the Brownian exit probability. -/
theorem heat_increment_tail (s R : ℝ) (hs : 0 < s) (hR : 0 < R) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))
      {y : Vec d | R ≤ ‖y‖} ≤
      (2 * d : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(R ^ 2 / (4 * s)))) := by
  let σ : Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  let t := s.toNNReal
  let μ := (brownianPathLaw σ (0 : Vec d)).toMeasure
  have hrate : brownianVarianceRate σ = 2 := by
    apply Subtype.ext
    norm_num [brownianVarianceRate, σ]
  have heval := brownianPathLaw_map_eval_pi σ (0 : Vec d) t
  rw [hrate] at heval
  simp only [Pi.zero_apply] at heval
  have hmeas : MeasurableSet {y : Vec d | R ≤ ‖y‖} :=
    isClosed_le continuous_const continuous_norm |>.measurableSet
  have hm : Measurable (fun p : ContinuousPath (Vec d) => p t) :=
    (ContinuousPath.continuous_eval t).measurable
  rw [← heval, Measure.map_apply hm hmeas]
  have hsub : (fun p : ContinuousPath (Vec d) => p t) ⁻¹' {y : Vec d | R ≤ ‖y‖} ⊆
      {p | ContinuousPath.exitTime (openCube (0 : Vec d) (2 * R)) p ≤ (t : ℝ≥0∞)} := by
    intro p hp
    by_contra hn
    have hmem := ContinuousPath.mem_of_lt_exitTime (openCube (0 : Vec d) (2 * R)) p t (lt_of_not_ge hn)
    rw [Classical.openCube_eq_supBall 0 (by positivity), Metric.mem_ball, dist_zero_right] at hmem
    change R ≤ ‖p t‖ at hp
    linarith
  refine (measure_mono hsub).trans ?_
  have ht : 0 < t := Real.toNNReal_pos.mpr hs
  have htail := gaussian_brownian_exit_tail d σ (r := 2 * R) (by positivity) ht
  have hform : (2 * R) ^ 2 / (16 * σ.1 * (t : ℝ)) = R ^ 2 / (4 * s) := by
    dsimp [σ, t]
    rw [max_eq_left hs.le]
    ring
  rwa [hform] at htail

/-- An average of bounded data that are small near the starting point is small up to a Gaussian tail. -/
theorem translation_average_tail_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (f : Vec d → E) (hf : Continuous f)
    (x : Vec d) (B ε : ℝ) (hB0 : 0 ≤ B) (hε : 0 ≤ ε)
    (hB : ∀ y, ‖f y‖ ≤ B) (hsmall : ∀ y, ‖y‖ < R → ‖f (x + y)‖ ≤ ε) :
    ‖∫ y, f (x + y) ∂Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))‖ ≤
      ε + B * (2 * d) * Real.exp (-(R ^ 2 / (4 * s))) := by
  let μ : Measure (Vec d) := Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))
  let A : Set (Vec d) := {y | R ≤ ‖y‖}
  have hA : MeasurableSet A := (isClosed_le continuous_const continuous_norm).measurableSet
  have hI : Integrable (fun y => f (x + y)) μ :=
    Integrable.of_bound (hf.comp (by fun_prop)).aestronglyMeasurable B (ae_of_all _ fun y => hB _)
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := A) (f := fun y => f (x + y))
    (measure_lt_top _ _) (fun y _ => hB _)
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := Aᶜ) (f := fun y => f (x + y))
    (measure_lt_top _ _) (fun y hy => hsmall y (lt_of_not_ge hy))
  have hμ : (μ Aᶜ).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (by simpa using (measure_mono (subset_univ Aᶜ) : μ Aᶜ ≤ μ univ))
  have htail : (μ A).toReal ≤ (2 * d : ℝ) * Real.exp (-(R ^ 2 / (4 * s))) := by
    have H := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top d)) ENNReal.ofReal_ne_top)
      (heat_increment_tail (d := d) s R hs hR)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using H
  change ‖∫ y, f (x + y) ∂μ‖ ≤ _
  rw [← integral_add_compl hA hI]
  calc
    _ ≤ ‖∫ y in A, f (x + y) ∂μ‖ + ‖∫ y in Aᶜ, f (x + y) ∂μ‖ := norm_add_le _ _
    _ ≤ (μ A).toReal * B + (μ Aᶜ).toReal * ε := by simpa only [measureReal_def, mul_comm] using add_le_add h1 h2
    _ ≤ ((2 * d : ℝ) * Real.exp (-(R ^ 2 / (4 * s)))) * B + 1 * ε :=
      add_le_add (mul_le_mul_of_nonneg_right htail hB0) (mul_le_mul_of_nonneg_right hμ hε)
    _ = _ := by ring

end
end SpontaneousStochasticity.Sharp.Heat
