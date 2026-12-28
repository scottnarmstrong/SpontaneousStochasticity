module
public import SpontaneousStochasticity.Deductions.Shells.Bounds
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsGaussianZeroShellLaw

/-! # Exponential square integrability and the small-amplitude tail -/

open MeasureTheory ProbabilityTheory Homogenization SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions ShellField
open scoped Matrix.Norms.Elementwise ENNReal Topology
noncomputable section
namespace SpontaneousStochasticity.Deductions.Shells
variable {d : ℕ}

private theorem markov_exp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hp : ∀ w, 0 < f w) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      P {w | Real.exp (C * t ^ 2) ≤ f w} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2))) := by
  let M := ∫ w, f w ∂P
  obtain ⟨C, hc⟩ := exists_gt (max 1 (1 + Real.log M))
  have hc1 := (le_max_left _ _).trans_lt hc
  have hc2 := (le_max_right _ _).trans_lt hc
  refine ⟨C, by linarith, fun t ht => ?_⟩
  let S := {w | Real.exp (C * t ^ 2) ≤ f w}
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun w => (hp w).le)
    hf (Real.exp (C * t ^ 2))
  have he : M ≤ Real.exp (C * t ^ 2) * Real.exp (-(t ^ 2)) := by
    rw [← Real.exp_add]
    refine (Real.le_exp_log M).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1.le) (sub_nonneg.mpr (one_le_pow₀ ht (n := 2)))]
  have hs : P.real S ≤ Real.exp (-(t ^ 2)) :=
    le_of_mul_le_mul_left (hm.trans he) (Real.exp_pos _)
  exact (ENNReal.ofReal_toReal (measure_ne_top P S)).symm.le.trans (ENNReal.ofReal_le_ofReal hs)

private theorem small_factor {b D C : ℝ} (hb : 0 < b) (hd : 0 < D) (hc : 0 < C) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ t u : ℝ,
      1 ≤ t → t < D * (a * u) → C * t ^ 2 ≤ b * u ^ 2 := by
  refine ⟨Real.sqrt (b / C) / D, by positivity, fun a ha ha₀ t u ht htu => ?_⟩
  have hu : 0 < u := pos_of_mul_pos_right (pos_of_mul_pos_right
    (lt_trans (by linarith : 0 < t) htu) hd.le) ha.le
  have ht' : t ≤ Real.sqrt (b / C) * u := by
    rw [← mul_assoc] at htu
    exact htu.le.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀' hd).mp ha₀) hu.le)
  calc
    _ ≤ C * (Real.sqrt (b / C) * u) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ht' _) hc.le
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp

private theorem noise_tail {ψ : Vec d → ℝ} (h : IsShellProfile d ψ)
    {b : ℝ} (hb : 0 < b)
    (hi : Integrable (fun w => Real.exp (b * ‖field 1 ψ w‖ ^ 2))
      (noiseLaw (GaussianNoiseIndex d))) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ t : ℝ, 1 ≤ t →
      noiseLaw (GaussianNoiseIndex d)
        {w | t < j2Observable d (gaussianZeroShellField d a ψ w)} ≤
        ENNReal.ofReal (Real.exp (-(t ^ 2))) := by
  obtain ⟨D, hd, hD⟩ := observable_bound d
  obtain ⟨C, hc, hC⟩ := markov_exp hi (fun _ => Real.exp_pos _)
  obtain ⟨a₀, ha₀, hsmall⟩ := small_factor hb hd hc
  refine ⟨a₀, ha₀, fun a ha hle t ht => (measure_mono_ae ?_).trans (hC t ht)⟩
  filter_upwards [field_scale h a] with w hw
  intro hw'
  have hu : t < D * ‖field a ψ w‖ := lt_of_lt_of_le hw' (hD _)
  rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hu
  exact Real.exp_le_exp.mpr (hsmall a ha hle t _ ht hu)

/-- White-noise construction of the characterized law. -/
public abbrev Realization := ∀ {d : ℕ} {ψ : Vec d → ℝ}, IsShellProfile d ψ → ∀ a : ℝ,
    IsGaussianZeroShellLaw d a ψ
      (ProbabilityMeasure.map
        (⟨noiseLaw (GaussianNoiseIndex d), inferInstance⟩ : ProbabilityMeasure _)
        (gaussianZeroShellField d a ψ))

/-- Uniqueness from the Gaussian finite-dimensional distributions. -/
public abbrev Uniqueness := ∀ {d : ℕ} {a : ℝ} {ψ : Vec d → ℝ}
    {μ ν : ProbabilityMeasure (ShellField d)},
    IsGaussianZeroShellLaw d a ψ μ → IsGaussianZeroShellLaw d a ψ ν → μ = ν

/-- The zero marginal of the scaled product law. -/
public abbrev Marginal := ∀ {d : ℕ} (γ : ℝ) (μ : ProbabilityMeasure (ShellField d)),
    zeroShellLaw (shellSequenceLawOf γ μ) = μ

private theorem realized (hr : Realization) (hu : Uniqueness) {ψ : Vec d → ℝ}
    (h : IsShellProfile d ψ) (a : ℝ) :
    (gaussianZeroShellLaw d a ψ).toMeasure =
      (noiseLaw (GaussianNoiseIndex d)).map (gaussianZeroShellField d a ψ) := by
  have hex : ∃! μ, IsGaussianZeroShellLaw d a ψ μ :=
    ⟨_, hr h a, fun _ hμ => hu hμ (hr h a)⟩
  rw [gaussianZeroShellLaw, dite_eq_left hex, hu hex.choose_spec.1 (hr h a)]
  rfl

private theorem jet_law (hr : Realization) (hu : Uniqueness) {ψ : Vec d → ℝ}
    (h : IsShellProfile d ψ) (a : ℝ) :
    (gaussianZeroShellLaw d a ψ).toMeasure.map shellJet =
      (noiseLaw (GaussianNoiseIndex d)).map (field a ψ) := by
  rw [realized hr hu h a, Measure.map_map measurable_jet (measurable_gaussianZeroShellField _ _ _)]
  rfl

private theorem moment {ψ : Vec d → ℝ} (h : IsShellProfile d ψ) :
    ∃ b : ℝ, 0 < b ∧ Integrable (fun w => Real.exp (b * ‖field 1 ψ w‖ ^ 2))
      (noiseLaw (GaussianNoiseIndex d)) := by
  have := field_gaussian h 1
  obtain ⟨b, hb, hi⟩ := IsGaussian.exists_integrable_exp_sq
    ((noiseLaw (GaussianNoiseIndex d)).map (field 1 ψ))
  exact ⟨b, hb, hi.comp_measurable (measurable_field 1 ψ)⟩

private theorem amplitude_moment {ψ : Vec d → ℝ} (h : IsShellProfile d ψ)
    {b : ℝ} (hb : 0 < b)
    (hi : Integrable (fun w => Real.exp (b * ‖field 1 ψ w‖ ^ 2))
      (noiseLaw (GaussianNoiseIndex d))) (a : ℝ) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun w => Real.exp (c * ‖field a ψ w‖ ^ 2))
      (noiseLaw (GaussianNoiseIndex d)) := by
  by_cases ha : a = 0
  · subst a
    refine ⟨1, one_pos, (integrable_const (1 : ℝ)).congr ?_⟩
    filter_upwards [field_scale h 0] with w hw
    simp [hw]
  refine ⟨b / a ^ 2, by positivity, hi.congr ?_⟩
  filter_upwards [field_scale h a] with w hw
  rw [hw, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  field_simp

/-- Lemma A.1. The jet is Gaussian at every amplitude. Its exponential
square moment at amplitude one gives a single threshold for all shell scales. -/
public theorem shellFernique (hr : Realization) (hu : Uniqueness) (hm : Marginal) :
    shellFerniqueStmt := by
  intro d _ ψ h
  obtain ⟨b, hb, hi⟩ := moment h
  refine ⟨measurable_jet, fun a => ?_, ?_⟩
  · dsimp only
    rw [jet_law hr hu h a]
    obtain ⟨c, hc, hc'⟩ := amplitude_moment h hb hi a
    refine ⟨field_gaussian h a, c, hc, ?_⟩
    rw [realized hr hu h a]
    exact (integrable_map_measure (by
      have := measurable_jet (d := d)
      apply Measurable.aestronglyMeasurable
      fun_prop)
      (measurable_gaussianZeroShellField d a ψ).aemeasurable).mpr hc'
  obtain ⟨a₀, ha₀, htail⟩ := noise_tail h hb hi
  refine ⟨a₀, ha₀, fun a ha hle γ => ⟨fun t ht => ?_⟩⟩
  have hz := congrArg ProbabilityMeasure.toMeasure (hm γ (gaussianZeroShellLaw d a ψ))
  rw [zeroShellLaw, ProbabilityMeasure.toMeasure_map, realized hr hu h a] at hz
  have hs := measurableSet_lt measurable_const (j2Observable_measurable d) (f := fun _ => t)
  change (shellSequenceLawOf γ (gaussianZeroShellLaw d a ψ)).toMeasure
    ((fun F => F 0) ⁻¹' {j | t < j2Observable d j}) ≤ _
  rw [← Measure.map_apply (measurable_pi_apply (0 : ℤ)) hs, hz,
    Measure.map_apply (measurable_gaussianZeroShellField d a ψ) hs]
  exact htail a ha hle t ht
