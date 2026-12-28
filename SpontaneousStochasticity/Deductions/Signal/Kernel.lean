module

public import SpontaneousStochasticity.Deductions.Interfaces
public import SpontaneousStochasticity.PathResults.FreeResponse.Kernel

/-! # The real cosine kernel in Proposition 2.12 -/

public section

namespace SpontaneousStochasticity.Deductions.Signal

open Homogenization MeasureTheory Set Sharp Sharp.Spectrum PathResults PathResults.FreeResponse
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {R t : ℝ}

/-- Cosine modulation after removal of the terminal damping. -/
@[expose] def wave (i : Fin d) (n R t s : ℝ) (z : Vec d) : ℝ :=
  Real.exp (n^2 * (s/t)) * Real.cos (n * z i / R)

/-- The signed density in time, terminal point and starting point. -/
@[expose] def signedDensity (i : Fin d) (R t : ℝ) (p : Cylinder d) : ℝ :=
  base R t p * (wave i 2 R t p.1 (p.2.1-p.2.2) - wave i 1 R t p.1 (p.2.1-p.2.2))

/-- The spatial kernel obtained by integrating out the starting point and time. -/
@[expose] def kappa (i : Fin d) (R t : ℝ) (y : Vec d) : ℝ :=
  ∫ s in Ioc 0 t, ∫ x, signedDensity i R t (s,y,x)

theorem wave_bound (i : Fin d) (n R : ℝ) (ht : 0 < t) {s : ℝ} (hs : s ≤ t)
    (z : Vec d) : |wave i n R t s z| ≤ Real.exp (n^2) := by
  rw [wave, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right (sq_nonneg _) ((div_le_one ht).mpr hs)))

/-- The total variation cost per unit time for the two frequencies. -/
@[expose] def costBound := Real.exp (2^2) + Real.exp (1^2)

theorem costBound_pos : 0 < costBound := by unfold costBound; positivity

theorem signedDensity_bound (i : Fin d) (R : ℝ) (ht : 0 < t) :
    ∀ᵐ p ∂cyl d t, ‖signedDensity i R t p‖ ≤ costBound * base R t p := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := pairVol d)).ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t)))] with p hp
  have hb : 0 ≤ base R t p := weight_pos ..
  rw [signedDensity, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb, mul_comm]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (wave_bound _ _ _ ht hp.2 _) (wave_bound _ _ _ ht hp.2 _))) hb

theorem signedDensity_integrable (i : Fin d) (hR : 0 < R) (ht : 0 < t) :
    Integrable (signedDensity i R t) (cyl d t) := by
  have hm (n : ℝ) : Measurable (fun p : Cylinder d =>
      wave i n R t p.1 (p.2.1-p.2.2)) := by
    simp only [wave, Pi.sub_apply]
    fun_prop
  exact ((base_mass d hR ht).1.const_mul costBound).mono'
    ((base_meas d R t).mul ((hm 2).sub (hm 1))).aestronglyMeasurable
    (signedDensity_bound i R ht)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem inner_integrable {F : Cylinder d → E} (h : Integrable F (cyl d t)) :
    Integrable (fun z : ℝ × Vec d => ∫ x, F (z.1,z.2,x))
      ((volume.restrict (Ioc 0 t)).prod volume) :=
  ((measurePreserving_prodAssoc (volume.restrict (Ioc 0 t)) volume volume
    ).integrable_comp_of_integrable h).integral_prod_left

/-- Fubini with the terminal coordinate left outermost. -/
theorem marginal_eq [CompleteSpace E] {F : Cylinder d → E} (h : Integrable F (cyl d t)) :
    (∫ p, F p ∂cyl d t) = ∫ y, ∫ s in Ioc 0 t, ∫ x, F (s,y,x) := by
  rw [integral_prod _ h, ← integral_integral_swap
    (f := fun s y => ∫ x, F (s,y,x)) (inner_integrable h)]
  apply integral_congr_ae
  filter_upwards [h.prod_right_ae] with s hs using integral_prod _ hs

private theorem marginal_bound {F : Cylinder d → ℝ} (h : Integrable F (cyl d t)) :
    (∫ y, |∫ s in Ioc 0 t, ∫ x, F (s,y,x)|) ≤ ∫ p, ‖F p‖ ∂cyl d t := by
  rw [marginal_eq h.norm]
  apply integral_mono_ae (inner_integrable h).integral_prod_right.abs
    (inner_integrable h.norm).integral_prod_right
  filter_upwards [(inner_integrable h).prod_left_ae, (inner_integrable h.norm).prod_left_ae]
    with y hy hy'
  refine (norm_integral_le_integral_norm _).trans (integral_mono hy.norm hy' ?_)
  exact fun s => norm_integral_le_integral_norm _

/-- The spatial kernel has L¹ norm at most a constant times the elapsed time. -/
theorem kappa_bound (i : Fin d) (hR : 0 < R) (ht : 0 < t) :
    Integrable (kappa i R t) ∧ (∫ y, |kappa i R t y|) ≤ costBound * t := by
  have h := signedDensity_integrable i hR ht
  obtain ⟨hb, he⟩ := base_mass d hR ht
  refine ⟨(inner_integrable h).integral_prod_right, (marginal_bound h).trans ?_⟩
  apply (integral_mono_ae h.norm (hb.const_mul costBound) (signedDensity_bound i R ht)).trans_eq
  rw [integral_const_mul, he]

end

end SpontaneousStochasticity.Deductions.Signal
