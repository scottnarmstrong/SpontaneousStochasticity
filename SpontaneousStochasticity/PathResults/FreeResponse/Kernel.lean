module

public import SpontaneousStochasticity.PathResults.FreeResponse.Mass
import SpontaneousStochasticity.PathResults.FreeResponse.Data
import SpontaneousStochasticity.Sharp.Spectrum.Moments

/-! # Absolute integrability of the complex first variation -/

public section

namespace SpontaneousStochasticity.PathResults.FreeResponse

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

open Spectrum

abbrev Cylinder (d : ℕ) := ℝ × Pair d
abbrev cyl (d : ℕ) (t : ℝ) : Measure (Cylinder d) :=
  (volume.restrict (Ioc 0 t)).prod (pairVol d)

variable {R t : ℝ}

@[expose] def base (R t : ℝ) (p : Cylinder d) :=
  weight R (p.1 * (R^2/t)) p.2

/-- A nonnegative majorant obtained by integrating the squared velocity
against the two Gaussian factors. -/
@[expose] def energy (i : Fin d) (R t : ℝ) (j : ShellSequence d) (p : Cylinder d) :=
  base R t p * |drift j p.2.1 i|^2

@[expose] def cost (i : Fin d) (R t : ℝ) (j : ShellSequence d) :=
  ∫ p, energy i R t j p ∂cyl d t

theorem cost_nonneg (i : Fin d) (R t : ℝ) (j : ShellSequence d) : 0 ≤ cost i R t j :=
  integral_nonneg fun _ => mul_nonneg (weight_pos ..) (sq_nonneg _)

theorem base_meas (d : ℕ) (R t : ℝ) : Measurable (base (d := d) R t) :=
  (density_joint measurable_const measurable_snd.snd).mul
    (density_joint (measurable_fst.mul_const _) (measurable_snd.fst.sub measurable_snd.snd))

theorem time_mass (ht : 0 < t) : (volume : Measure ℝ).real (Ioc 0 t) = t := by
  rw [Real.volume_real_Ioc_of_le ht.le, sub_zero]

theorem base_mass (d : ℕ) (hR : 0 < R) (ht : 0 < t) :
    Integrable (base R t) (cyl d t) ∧ (∫ p, base R t p ∂cyl d t) = t := by
  have ha : ∀ᵐ s ∂volume.restrict (Ioc 0 t), Integrable (fun p => base R t (s,p))
      (pairVol d) ∧ (∫ p, base R t (s,p) ∂pairVol d) = 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hu : 0 < s * (R^2/t) := mul_pos hs.1 (by positivity)
    dsimp only [base]
    exact weight_mass d hR hu
  have hi : Integrable (base R t) (cyl d t) := by
    refine (integrable_prod_iff (base_meas d R t).aestronglyMeasurable).2
      ⟨ha.mono fun _ h => h.1, (integrable_const (1 : ℝ)).congr ?_⟩
    filter_upwards [ha] with s hs
    simp only [base, Real.norm_eq_abs, abs_of_nonneg (weight_pos ..)]
    exact hs.2.symm
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi, integral_congr_ae (ha.mono fun _ h => h.2)]
  simp [time_mass ht]

theorem energy_meas (i : Fin d) (R t : ℝ) :
    Measurable (fun p : ShellSequence d × Cylinder d => energy i R t p.1 p.2) :=
  ((base_meas d R t).comp measurable_snd).mul
    (((measurable_drift_joint i).comp
      (measurable_fst.prodMk measurable_snd.snd.fst)).abs.pow_const 2)

/-- The mean energy is bounded by the stationary second moment times
the length of the time interval. -/
theorem mean_cost {c : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ c P) (hd : 1 ≤ d) (i : Fin d) (hR : 0 < R) (ht : 0 < t) :
    (∀ᵐ j ∂P.toMeasure, Integrable (energy i R t j) (cyl d t)) ∧
    Integrable (cost i R t) P.toMeasure ∧
    (∫ j, cost i R t j ∂P.toMeasure) ≤ t * ((d : ℝ)*24)^2 := by
  let F (z : ShellSequence d × Cylinder d) := energy i R t z.1 z.2
  have hm : Measurable F := energy_meas i R t
  obtain ⟨hi, he⟩ := base_mass d hR ht
  have hb (p : Cylinder d) : (∫ j, ‖F (j,p)‖ ∂P.toMeasure) ≤
      base R t p * ((d : ℝ)*24)^2 := by
    have h := (drift_moment hP hd (n := 2) (by norm_num) p.2.1 i).2
    norm_num only [Nat.cast_ofNat, show (12:ℝ)*2 = 24 by norm_num] at h
    have hp : 0 ≤ base R t p := weight_pos ..
    simp only [F, energy, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_pow, abs_abs,
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left h hp
  have hj : Integrable F (P.toMeasure.prod (cyl d t)) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun p =>
      (drift_moment hP hd (n := 2) (by norm_num) p.2.1 i).1.const_mul (base R t p), ?_⟩
    refine (hi.mul_const (((d : ℝ)*24)^2)).mono'
      (hm.norm.stronglyMeasurable.integral_prod_left' (μ := P.toMeasure)).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hb p
  refine ⟨hj.prod_right_ae, hj.integral_prod_left, ?_⟩
  change (∫ j, ∫ p, F (j,p) ∂cyl d t ∂P.toMeasure) ≤ _
  rw [integral_integral_swap hj]
  apply (integral_mono hj.integral_prod_right (hi.mul_const (((d : ℝ)*24)^2))
    (fun p => (le_abs_self _).trans
      ((norm_integral_le_integral_norm _).trans (hb p)))).trans_eq
  rw [integral_mul_const, he]

abbrev kernel (i : Fin d) (n R t : ℝ) (j : ShellSequence d) (p : Cylinder d) :=
  variationKernel i n R t j p.1 p.2.1 p.2.2

theorem measurable_kernel (i : Fin d) (n R t : ℝ) :
    Measurable (fun z : ShellSequence d × Cylinder d => kernel i n R t z.1 z.2) := by
  have hm : Measurable (fun p : Cylinder d =>
      Complex.exp (Complex.I * ↑(n * (p.2.1 i - p.2.2 i) / R))) := by fun_prop
  have he : Measurable (fun p : Cylinder d => Real.exp (-(n^2) * (1-p.1/t))) := by fun_prop
  unfold kernel variationKernel
  simp only [mul_assoc (Real.exp _)]
  exact ((((he.mul (base_meas d R t)).complex_ofReal.mul hm).comp measurable_snd).mul
    ((measurable_drift_joint i).comp (measurable_fst.prodMk measurable_snd.snd.fst)).complex_ofReal)

theorem measurable_variation (i : Fin d) (n R t : ℝ) :
    Measurable (firstVariation i n R t) := by
  have hm : Measurable (fun z : ((ShellSequence d × ℝ) × Vec d) × Vec d =>
      variationKernel i n R t z.1.1.1 z.1.1.2 z.1.2 z.2) :=
    by
      have hh : Measurable (fun z : ((ShellSequence d × ℝ) × Vec d) × Vec d =>
          (z.1.1.1,z.1.1.2,z.1.2,z.2)) :=
        measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk
          (measurable_fst.snd.prodMk measurable_snd))
      have h := (measurable_kernel i n R t).comp hh
      exact h
  have h := (((hm.stronglyMeasurable.integral_prod_right' (ν := volume)).integral_prod_right'
    (ν := volume)).integral_prod_right' (ν := volume.restrict (Ioc 0 t))).measurable
  exact h.const_mul _

theorem decay_le (n : ℝ) (ht : 0 < t) {s : ℝ} (hs : s ≤ t) :
    Real.exp (-(n^2) * (1-s/t)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (sub_nonneg.mpr ((div_le_one ht).mpr hs)))

/-- Young's inequality bounds the velocity contribution on any exceptional
set by a small multiple of the energy plus a multiple of its Gaussian mass. -/
theorem kernel_bound (i : Fin d) (n : ℝ) (ht : 0 < t) (hg : 0 < γ)
    (j : ShellSequence d) (p : Cylinder d) (hs : p.1 ≤ t) :
    ‖kernel i n R t j p‖ ≤ γ * energy i R t j p + γ⁻¹ * base R t p := by
  have hp : 0 ≤ base R t p := weight_pos ..
  have hv (v : ℝ) : |v| ≤ γ * |v|^2 + γ⁻¹ := by
    apply le_of_mul_le_mul_left _ hg
    rw [mul_add, mul_inv_cancel₀ hg.ne']
    nlinarith [sq_nonneg (γ * |v| - 1), mul_nonneg hg.le (abs_nonneg v)]
  simp only [kernel, variationKernel, norm_mul, norm_phase, mul_one, Complex.norm_real,
    Real.norm_eq_abs, mul_assoc (Real.exp _), abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Flip.density_nonneg ..)]
  rw [← mul_assoc]
  change Real.exp _ * base R t p * _ ≤ _
  apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp (decay_le n ht hs))
    (abs_nonneg _)).trans
  exact (mul_le_mul_of_nonneg_left (hv _) hp).trans_eq (by unfold energy; ring)

theorem integrable_variation {i : Fin d} (n : ℝ) (hR : 0 < R) (ht : 0 < t)
    {j : ShellSequence d} (hj : Integrable (energy i R t j) (cyl d t)) :
    variationIntegrable i n R t j := by
  have hm : Measurable (kernel i n R t j) :=
    by
      have h := (measurable_kernel i n R t).comp ((measurable_const (a := j)).prodMk
        (measurable_id (α := Cylinder d)))
      exact h
  have hk : Integrable (kernel i n R t j) (cyl d t) := by
    apply (hj.add (base_mass d hR ht).1).mono' hm.aestronglyMeasurable
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := pairVol d)).ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t)))] with p hp
    simpa only [one_mul, inv_one, Pi.add_apply] using kernel_bound (R := R) i n ht zero_lt_one j p hp.2
  refine ⟨hk, ?_, ?_⟩
  · filter_upwards [hk.prod_right_ae] with s hs
    exact ⟨hs.prod_right_ae, hs.integral_prod_left⟩
  · apply hk.integral_prod_left.congr
    filter_upwards [hk.prod_right_ae] with s hs
    exact integral_prod _ hs

end

end SpontaneousStochasticity.PathResults.FreeResponse
