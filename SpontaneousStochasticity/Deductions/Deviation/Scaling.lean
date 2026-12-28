module

public import SpontaneousStochasticity.Deductions.Deviation.Unit
import SpontaneousStochasticity.Gauss.Variance
import SpontaneousStochasticity.Model.OmegaReg.Measurable
import SpontaneousStochasticity.Shell.Actions

/-! # Triadic covariance of the two-frequency mean -/

public section

namespace SpontaneousStochasticity.Deductions.Deviation

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp Sharp.Flip PathResults
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

variable {d : ℕ} {γ cstar : ℝ}

variable {P : ProbabilityMeasure (ShellSequence d)} {A : Set (ShellSequence d)}

/-- The rescaled clock places the spreading length in the level-zero interval. -/
theorem clock (hg : 0 < γ ∧ γ ≤ 1/32) (hc : 0 < cstar)
    (t : ℝ≥0) (ht : 0 < t) (m : ℤ)
    (hm : Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc t) m) :
    let a := Real.rpow 3 ((2 - γ) * m)
    let u := ((t : ℝ) / a).toNNReal
    0 < u ∧ Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc u) 0 ∧
      (inviscidSpreadingLength hg hc u)⁻¹ = (3 : ℝ)^m / inviscidSpreadingLength hg hc t := by
  intro a u
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ht' : 0 < (t : ℝ) := ht
  have hu : 0 < u := Real.toNNReal_pos.mpr (div_pos ht' ha)
  have he : 0 < 2 - γ := by linarith [hg.2]
  have hl : 0 < (3 : ℝ)^m := by positivity
  have eq : inviscidSpreadingLength hg hc u = inviscidSpreadingLength hg hc t / (3 : ℝ)^m := by
    change (Real.sqrt (cstar / γ) * (u : ℝ)) ^ (1 / (2 - γ)) =
      (Real.sqrt (cstar / γ) * (t : ℝ)) ^ (1 / (2 - γ)) / _
    have hclock : (u : ℝ) = t / a := Real.coe_toNNReal _ (by positivity)
    rw [hclock, ← mul_div_assoc, Real.div_rpow (by positivity) ha.le]
    have hpow : a = ((3 : ℝ)^m) ^ (2 - γ) := by
      rw [← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
      rfl
    rw [hpow, ← Real.rpow_mul hl.le, mul_one_div_cancel he.ne', Real.rpow_one]
  rw [eq, inv_div]
  refine ⟨hu, ?_, rfl⟩
  have hx := hm.2
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm] at hx
  simp only [Interfaces.Gauss.isGaussianTimeScale, zero_add, zpow_zero, zpow_one,
    le_div_iff₀ hl, div_lt_iff₀ hl, one_mul]
  exact ⟨hm.1,hx⟩

theorem dilate_preserving (hP : ShellLaw d γ cstar P)
    (hA : A ⊆ OmegaReg d γ) (hm : MeasurableSet A) (hf : P.toMeasure A = 1) (m : ℤ) :
    MeasurePreserving (fun j : A => Gauge.dilateOmegaReg m ⟨j.1, hA j.2⟩)
      (P.toMeasure.comap ((↑) : A → ShellSequence d)) (regLaw γ P) := by
  have hp := (Shell.measurePreserving_dilate hP m).comp (full_subtype hm hf)
  let f := fun j : A => Gauge.dilateOmegaReg m ⟨j.1, hA j.2⟩
  have hm' : Measurable f := hp.measurable.subtype_mk
  refine ⟨hm', (MeasurableEmbedding.subtype_coe (Model.omegaReg_measurableSet γ)).map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hm', (reg_preserving hP).map_eq]
  exact hp.map_eq

/-- Step 1, returning from level zero on an arbitrary full carrier. -/
theorem rescale_lower (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32) (hc : 0 < cstar)
    (dil : Dilation hd hg) (hP : ShellLaw d γ cstar P)
    (hA : A ⊆ OmegaReg d γ) (ha : MeasurableSet A) (hf : P.toMeasure A = 1)
    (t : ℝ≥0) (ht : 0 < t) (m : ℤ)
    (hm : Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc t) m)
    (i : Fin d) (b : ℝ) (lower : ∀ u : ℝ≥0, 0 < u →
      Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc u) 0 →
      ∀ ν : Ioi (0 : ℝ), ν.val ≤ 1 → ∀ k : Fin d,
        b * Real.sqrt γ ≤ ∫ j, detector k
          (endpoint hd hg ν u (inviscidSpreadingLength hg hc u) j 0) ∂regLaw γ P)
    (ν : Ioi (0 : ℝ)) (hν : ν.val ≤ Real.rpow 3 (γ * m)) :
    b * Real.sqrt γ ≤ ∫ j : A, detector i (rescaledTimeLaw hg hc t ht
      (livePathLawFor hd hg ⟨j.1, hA j.2⟩ ν 0))
        ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)) := by
  let a := Real.rpow 3 ((2 - γ) * m)
  let u := ((t : ℝ) / a).toNNReal
  let ν' : Ioi (0 : ℝ) := ⟨Real.rpow 3 (-γ * m) * ν.val, (normalized_viscosity m ν hν).1⟩
  obtain ⟨hu, hs, hk⟩ := clock hg hc t ht m hm
  let R := inviscidSpreadingLength hg hc u
  have hl := lower u hu hs ν' (normalized_viscosity m ν hν).2 i
  have hp := dilate_preserving hP hA ha hf m
  let : MeasurableSpace (ProbabilityMeasure (Vec d)) := borel _
  let : BorelSpace (ProbabilityMeasure (Vec d)) := ⟨rfl⟩
  have hme : Measurable (fun j => detector i (endpoint hd hg ν' u R j 0)) :=
    (detector_continuous i).measurable.comp ((endpoint_meas hd hg ν' u R).comp
      (measurable_id.prodMk measurable_const))
  have he := integral_map (μ := P.toMeasure.comap ((↑) : A → ShellSequence d))
    hp.measurable.aemeasurable hme.aestronglyMeasurable
  rw [hp.map_eq] at he
  refine hl.trans_eq (he.trans ?_)
  apply integral_congr_ae
  apply ae_of_all
  intro j
  simp only [endpoint]
  rw [show R⁻¹ = _ from hk]
  exact congrArg (detector i) (dilate_endpoint hd hg dil hc ⟨j.1, hA j.2⟩ ν m t ht).symm

end
end SpontaneousStochasticity.Deductions.Deviation
