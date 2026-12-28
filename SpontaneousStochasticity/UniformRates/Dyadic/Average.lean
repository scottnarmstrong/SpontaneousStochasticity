module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
import SpontaneousStochasticity.UniformRates.Dyadic.Moments
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

/-! # Expectation of the Hölder envelope averaged in logarithmic viscosity -/

public section

namespace SpontaneousStochasticity.UniformRates.Dyadic

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open scoped ENNReal

variable {d : ℕ} [NeZero d] {γ : ℝ}

/-- The logarithmic parametrization is continuous on the whole real line. -/
theorem continuous_logViscosity (a : Ioi (0 : ℝ)) : Continuous (logViscosity a) := by
  unfold logViscosity
  exact Continuous.subtype_mk (continuous_const.mul
    (continuous_const.rpow (continuous_id.neg) (fun _ => Or.inl (by norm_num)))) _

omit [NeZero d] in
private theorem envelope_power {C : ℝ} (hC : 0 < C) (n : ℕ) {H : ℝ≥0∞}
    (hH : H ≤ ENNReal.ofReal (C * (1 + (1 : ℝ)⁻¹) * (3 : ℝ) ^ ((n : ℝ) / 4))) :
    (1 + H) ^ (8 * d : ℕ) ≤ ENNReal.ofReal ((1 + 2 * C) ^ (8 * d : ℕ)) *
      ENNReal.ofReal ((3 : ℝ) ^ (2 * (d : ℝ) * (n : ℝ))) := by
  let Z := (3 : ℝ) ^ ((n : ℝ) / 4)
  have hZ : 1 ≤ Z := Real.one_le_rpow (by norm_num) (by positivity)
  have h : 1 + H ≤ ENNReal.ofReal ((1 + 2 * C) * Z) := by
    refine (add_le_add le_rfl hH).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_one]
    change 1 + C * (1 + 1) * Z ≤ _
    linarith only [hZ]
  refine (pow_le_pow_left' h (8 * d)).trans_eq ?_
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ENNReal.ofReal_mul (by positivity)]
  unfold Z
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  push_cast
  ring_nf

private theorem mean_root_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Ω → ℝ≥0∞} (hF : Measurable F) {p : ℝ} (hp : 1 < p) :
    (∫⁻ j, F j ^ (1 / p) ∂P) ≤ (∫⁻ j, F j ∂P) ^ (1 / p) := by
  have he (j : Ω) : (F j ^ (1 / p)) ^ p = F j := by
    rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ (zero_lt_one.trans hp).ne', ENNReal.rpow_one]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P (Real.HolderConjugate.conjExponent hp)
    (hF.pow_const (1 / p)).aemeasurable (g := fun _ => 1) aemeasurable_const
  simpa only [Pi.mul_apply, mul_one, he, ENNReal.one_rpow, lintegral_const,
    measure_univ] using h

/-- In Proposition 7.3 the mean of the logarithmic average is bounded
uniformly in the upper endpoint and the shell law. -/
theorem logAverage_bound (hmes : supremaMeasurableStmt) (hd : 2 ≤ d)
    {cstar : ℝ} (hc : 0 < cstar) :
    ∃ B γ₀ : ℝ, 0 < B ∧ 0 < γ₀ ∧ ∃ hcap : γ₀ ≤ 1 / 32,
    ∀ (γ : ℝ) (hg : 0 < γ) (hs : γ ≤ γ₀)
      (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
    ∀ a : Ioi (0 : ℝ),
      (∫⁻ j, logAverage hd ⟨hg, hs.trans hcap⟩ a j ∂P.toMeasure) ≤ ENNReal.ofReal B := by
  obtain ⟨C, γ₀, hC, h₀, hcap, hreg⟩ := holderMoments d cstar hd hc
  let K := (1 + 2 * C) ^ (8 * d : ℕ)
  let p := 8 * (d : ℝ)
  have hp : 1 < p := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    unfold p
    linarith
  have hK : 0 < K := by unfold K; positivity
  refine ⟨(K * C) ^ (1 / p), γ₀, by positivity, h₀, hcap, ?_⟩
  intro γ hg hs P hP a
  let hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32 := ⟨hg, hs.trans hcap⟩
  let F (j : ShellSequence d) (t : ℝ) :=
    holderEnvelope hd hγ (logViscosity a t) j ^ (8 * d : ℕ)
  have hfixed (t : ℝ) : (∫⁻ j, F j t ∂P.toMeasure) ≤ ENNReal.ofReal (K * C) := by
    let ν := logViscosity a t
    obtain ⟨_, hm, hr⟩ := hreg γ hg hs P hP ν
    rw [ENNReal.ofReal_mul hK.le]
    refine le_trans ?_ (mul_le_mul_right hm _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hr] with j hj
    obtain ⟨hj, hb⟩ := hj
    apply envelope_power hC (halfDepth hc hP ν j)
    refine iSup_le fun b => iSup_le fun f => ?_
    simp only [unitRep, killedExtendRegular, dite_eq_left hj]
    exact (hb b ⟨1, zero_lt_one⟩ f.1).trans (mul_le_of_le_one_right' f.2)
  have hF : Measurable (Function.uncurry F) := by
    have hm := (hmes d hd γ hγ).2.1
    exact (hm.comp (measurable_fst.prodMk
      ((continuous_logViscosity a).measurable.comp measurable_snd))).pow_const _
  let m := (volume : Measure ℝ).restrict (Icc 0 1)
  have hroot := mean_root_le P.toMeasure
    (Measurable.lintegral_prod_right (ν := m) (f := F) hF) hp
  have hp' : 0 ≤ 1 / p := by have := zero_lt_one.trans hp; positivity
  refine hroot.trans ?_
  rw [lintegral_lintegral_swap (f := F) hF.aemeasurable,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp']
  apply ENNReal.rpow_le_rpow _ hp'
  refine (lintegral_mono hfixed).trans_eq ?_
  simp [m, Real.volume_Icc]

end SpontaneousStochasticity.UniformRates.Dyadic
