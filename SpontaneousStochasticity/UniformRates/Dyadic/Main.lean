module

public import SpontaneousStochasticity.UniformRates.Dyadic.Moments
import SpontaneousStochasticity.UniformRates.Dyadic.Average
import SpontaneousStochasticity.UniformRates.Dyadic.Signed
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # Expected oscillation on a dyadic interval of viscosities -/

public section

namespace SpontaneousStochasticity.UniformRates

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set Pairing
open scoped ENNReal

namespace Dyadic

private theorem log_time {a μ : Ioi (0 : ℝ)} (hμ : μ.1 ∈ Icc (a.1 / 2) a.1) :
    ∃ t ∈ Icc (0 : ℝ) 1, logViscosity a t = μ := by
  have hc : Continuous (fun t => (logViscosity a t).1) :=
    continuous_subtype_val.comp (continuous_logViscosity a)
  have he : (logViscosity a 1).1 = a.1 / 2 := by
    simp [logViscosity, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
  have hz : (logViscosity a 0).1 = a.1 := by simp [logViscosity]
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show μ.1 ∈ Icc (logViscosity a 1).1 (logViscosity a 0).1 by rwa [he, hz])
  exact ⟨t, ht, Subtype.ext h⟩

private theorem compare_means {u v m n c : ℝ} (hc : 0 ≤ c) {A B : ℝ≥0∞}
    (hu : ENNReal.ofReal |u - m| ≤ ENNReal.ofReal c * A)
    (hv : ENNReal.ofReal |v - n| ≤ ENNReal.ofReal c * A)
    (hm : ENNReal.ofReal |m - n| ≤ B) :
    ENNReal.ofReal |u - v| ≤ ENNReal.ofReal (c + c) * A + B := by
  have h : |u - v| ≤ |u - m| + |v - n| + |m - n| := by
    linarith only [abs_sub_le u m v, abs_sub_le m n v, abs_sub_comm n v]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ENNReal.ofReal_add hc hc, add_mul]
  exact add_le_add (add_le_add hu hv) hm

private theorem pathwise (hmeans : logMeansStmt) (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ D : ℝ, 0 < D ∧ ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
      (a : Ioi (0 : ℝ)), a.1 ≤ 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ j : OmegaReg d γ,
      dyadicOscillation hd hg a j.1 ≤
        ENNReal.ofReal (D * r ^ (3 / 8 : ℝ)) * logAverage hd hg a j.1 +
        ENNReal.ofReal ((r ^ d)⁻¹) * resolventSup hg 1 ⟨1, zero_lt_one⟩ a j.1 := by
  obtain ⟨C, hC, h⟩ := hmeans d hd
  refine ⟨C + C, add_pos hC hC, ?_⟩
  intro γ hg a ha r hr hr' j
  refine iSup_le fun μ => iSup_le fun ν => iSup_le fun hμ => iSup_le fun hν =>
    iSup_le fun b => iSup_le fun f => iSup_le fun x => ?_
  obtain ⟨s, hs, rfl⟩ := log_time (a := a) (μ := μ) hμ
  obtain ⟨t, ht, rfl⟩ := log_time (a := a) (μ := ν) hν
  rw [add_mul]
  exact compare_means (by positivity) (h γ hg a ha j b s hs r hr hr' f x)
    (h γ hg a ha j b t ht r hr hr' f x)
    (signed_mean_bound hd hg j b (a := a) (μ := logViscosity a s) (ν := logViscosity a t)
      hμ.2 hν.2 hr hr' f x)

private theorem balanced_radius (d : ℕ) {κ a : ℝ} (hk : 0 < κ) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      r ^ (3 / 8 : ℝ) = a ^ (3 * κ / (8 * (d : ℝ) + 3)) ∧
      (r ^ d)⁻¹ * a ^ κ = a ^ (3 * κ / (8 * (d : ℝ) + 3)) := by
  let e := 8 * κ / (8 * (d : ℝ) + 3)
  have he : 0 < e := by unfold e; positivity
  refine ⟨a ^ e, Real.rpow_pos_of_pos ha _, Real.rpow_le_one ha.le ha' he.le, ?_, ?_⟩
  · rw [← Real.rpow_mul ha.le]
    congr 1
    unfold e
    ring
  · rw [← Real.rpow_mul_natCast ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]
    congr 1
    unfold e
    field_simp
    ring

end Dyadic

/-- Proposition 7.3, Step 3. The expected two-sign operator oscillation on
one dyadic viscosity interval decays with exponent 3κ/(8d + 3). -/
theorem dyadicRate (hmes : supremaMeasurableStmt) (hmeans : logMeansStmt) : dyadicRateStmt := by
  intro d inst hd cstar hc κ hκ
  obtain ⟨hk, _, _, γ₁, _, h₁, hcap, hrate⟩ := hκ
  obtain ⟨B, γ₂, hB, h₂, _, hmean⟩ := Dyadic.logAverage_bound hmes hd hc
  obtain ⟨D, hD, hpath⟩ := Dyadic.pathwise hmeans d hd
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, (min_le_left _ _).trans hcap, ?_⟩
  intro γ hg hs
  let hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32 :=
    ⟨hg, hs.trans ((min_le_left _ _).trans hcap)⟩
  let l : Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  obtain ⟨K, hK, hres⟩ := (hrate γ hg (hs.trans (min_le_left _ _))).2 1 l
  refine ⟨D * B + K, by positivity, ?_⟩
  intro P hP a ha
  have hA := hmean γ hg (hs.trans (min_le_right _ _)) P hP a
  have hR := (hres l le_rfl P hP).2 a ha
  obtain ⟨r, hr, hr', he, he'⟩ := Dyadic.balanced_radius d hk a.2 ha
  have hfull : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  have hm := ((hmes d hd γ hγ).1 1 l).2 a
  calc
    _ ≤ ∫⁻ j, ENNReal.ofReal (D * r ^ (3 / 8 : ℝ)) * logAverage hd hγ a j +
          ENNReal.ofReal ((r ^ d)⁻¹) * resolventSup hγ 1 l a j ∂P.toMeasure := by
      apply lintegral_mono_ae
      filter_upwards [hfull] with j hj
      exact hpath γ hγ a ha r hr hr' ⟨j, hj⟩
    _ ≤ ENNReal.ofReal (D * r ^ (3 / 8 : ℝ)) * ENNReal.ofReal B +
          ENNReal.ofReal ((r ^ d)⁻¹) * ENNReal.ofReal (K * a.1 ^ κ) := by
      have hm' : Measurable (fun j => ENNReal.ofReal ((r ^ d)⁻¹) *
          resolventSup hγ 1 l a j) := measurable_const.mul hm
      rw [lintegral_add_right _ hm',
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul _ hm]
      exact add_le_add (mul_le_mul_right hA _) (mul_le_mul_right hR _)
    _ = _ := by
      have ha₀ : 0 < a.1 := a.2
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), he,
        mul_left_comm ((r ^ d)⁻¹) K, he']
      congr 1
      ring

end SpontaneousStochasticity.UniformRates
