module

public import SpontaneousStochasticity.BlockExpansion.Conditioning.Tail
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-! # Product norms and conditional moment bounds -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Conditioning

open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
  [SFinite ν] [TopologicalSpace E] [ContinuousENorm E]
  {p : ℝ≥0∞}

theorem join_ae (law : ShellLaw d γ cstar P) (m : ℤ) {r : ShellSequence d → Prop}
    (h : ∀ᵐ ω ∂P.toMeasure, r ω) :
    ∀ᵐ ω ∂P.toMeasure, ∀ᵐ η ∂P.toMeasure, r (joinAt m ω η) :=
  Measure.ae_ae_of_ae_prod ((joinAt_mp law m).quasiMeasurePreserving.ae h)

/-- For equal exponents, the iterated norm agrees with the norm on the product. -/
theorem slice_norm {f : A × B → E} (hf : AEStronglyMeasurable f (μ.prod ν))
    (hp : p ≠ 0) (ht : p ≠ ∞) :
    AEStronglyMeasurable (fun x => eLpNorm (fun y => f (x, y)) p ν) μ ∧
    eLpNorm (fun x => eLpNorm (fun y => f (x, y)) p ν) p μ = eLpNorm f p (μ.prod ν) := by
  let g := fun z => ‖f z‖ₑ ^ p.toReal
  have hg : AEMeasurable g (μ.prod ν) := hf.enorm.pow_const _
  have hs : (fun x => eLpNorm (fun y => f (x, y)) p ν) =ᵐ[μ]
      fun x => (∫⁻ y, g (x, y) ∂ν) ^ (1 / p.toReal) := by
    filter_upwards [hf.prodMk_left] with x hx
    exact eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hx
  have hm := (hg.lintegral_prod_right'.pow_const (1 / p.toReal)).aestronglyMeasurable
  refine ⟨hm.congr hs.symm, ?_⟩
  rw [eLpNorm_congr_ae hs, eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hf, lintegral_prod g hg]
  simp only [enorm_eq_self, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ (ENNReal.toReal_pos hp ht).ne', ENNReal.rpow_one]

theorem finite_ae {f : A → ℝ≥0∞} (h : eLpNorm f 2 μ < ∞) : ∀ᵐ x ∂μ, f x < ∞ := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top h.ne
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm] at h
  have ht := ae_lt_top' (hm.enorm.pow_const (2 : ℝ≥0∞).toReal)
    (show (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) ≠ ∞ by
      intro he
      rw [he, ENNReal.top_rpow_of_pos (by norm_num)] at h
      exact lt_irrefl _ h)
  filter_upwards [ht] with x hx
  by_contra! h'
  rw [enorm_eq_self, top_unique h', ENNReal.top_rpow_of_pos (by norm_num)] at hx
  exact lt_irrefl _ hx

theorem slices_mem {f : A × B → E} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
  have h := (slice_norm hf.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num)).2
  exact (finite_ae (h.trans_lt hf.eLpNorm_lt_top)).mono fun _ hx => memLp_iff.mpr hx

theorem join_memLp (law : ShellLaw d γ cstar P) (m : ℤ) {f : ShellSequence d → E}
    (hf : MemLp f 2 P.toMeasure) :
    ∀ᵐ ω ∂P.toMeasure, MemLp (fun η => f (joinAt m ω η)) 2 P.toMeasure :=
  slices_mem (hf.comp_measurePreserving (joinAt_mp law m))

/-- A conditional root mean square preserves every moment bound of order at least two. -/
theorem conditional_bound (law : ShellLaw d γ cstar P) (m : ℤ)
    {f g : ShellSequence d → ℝ≥0∞} (hp : 2 ≤ p) (ht : p ≠ ∞)
    (hg : AEStronglyMeasurable g P.toMeasure) (hf : AEStronglyMeasurable f P.toMeasure)
    (h : ∀ᵐ ω ∂P.toMeasure, f ω ≤ eLpNorm (fun η => g (joinAt m ω η)) 2 P.toMeasure) :
    eLpNorm f p P.toMeasure ≤ eLpNorm g p P.toMeasure := by
  have mp := joinAt_mp law m
  rw [← eLpNorm_comp_measurePreserving hg mp,
    ← (slice_norm (hg.comp_quasiMeasurePreserving mp.quasiMeasurePreserving)
      (by exact ne_of_gt (lt_of_lt_of_le (by norm_num) hp)) ht).2]
  apply eLpNorm_mono_enorm_ae hf
  filter_upwards [h] with ω hw
  simp only [enorm_eq_self]
  exact hw.trans (eLpNorm_le_eLpNorm_of_exponent_le hp)

theorem enorm_mean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsProbabilityMeasure μ] (f : A → V) :
    ‖∫ x, f x ∂μ‖ₑ ≤ eLpNorm f 2 μ :=
  (enorm_integral_le_lintegral_enorm f).trans
    (lintegral_enorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)))

theorem scale_bound {V : Type*} [TopologicalSpace V] [ESeminormedAddMonoid V] {f : A → V} {g : A → ℝ≥0∞} (hf : AEStronglyMeasurable f μ)
    {c : ℝ≥0∞} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ c * g x) :
    eLpNorm f p μ ≤ c * eLpNorm g p μ := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hf
  simpa only [enorm_eq_self] using h

theorem real_norm {f : A → ℝ≥0∞} (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) :
    eLpNorm (fun x => (f x).toReal) p μ ≤ eLpNorm f p μ := by
  apply eLpNorm_mono_enorm_ae hf.aemeasurable.ennreal_toReal.aestronglyMeasurable
  filter_upwards with x
  rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
  exact ENNReal.ofReal_toReal_le

theorem product_bound [IsProbabilityMeasure μ] {f g : A → ℝ≥0∞} {q r : ℝ≥0∞}
    [p.HolderTriple q r] (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    eLpNorm (fun x => f x * g x) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have hm := hf.aestronglyMeasurable.aemeasurable
  have hn := hg.aestronglyMeasurable.aemeasurable
  have he := eLpNorm_le_eLpNorm_mul_eLpNorm_of_enorm (p := p) (q := q) (r := r)
    (fun x y : ℝ => x * y) 1 continuous_mul hm.ennreal_toReal.aestronglyMeasurable
    hn.ennreal_toReal.aestronglyMeasurable (by simp [enorm_mul])
  rw [one_mul] at he
  refine le_trans (eLpNorm_mono_enorm_ae (hm.mul hn).aestronglyMeasurable ?_)
    (he.trans (mul_le_mul' (real_norm hf.aestronglyMeasurable p)
      (real_norm hg.aestronglyMeasurable q)))
  filter_upwards [finite_ae (hf.mono_exponent hp).eLpNorm_lt_top,
    finite_ae (hg.mono_exponent hq).eLpNorm_lt_top] with x hx hy
  rw [enorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne,
    ENNReal.ofReal_toReal hy.ne]

/-- The spatial L² norm of an average is bounded by the root mean square of the spatial norms. -/
theorem avg_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsProbabilityMeasure μ] {f : A × B → V} (hf : StronglyMeasurable f) :
    eLpNorm (fun y => ∫ x, f (x, y) ∂μ) 2 ν ≤
      eLpNorm (fun x => eLpNorm (fun y => f (x, y)) 2 ν) 2 μ := by
  let g := f ∘ Prod.swap
  have hg := hf.comp_measurable measurable_swap
  rw [(slice_norm hf.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).2,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (Measure.measurePreserving_swap),
    ← (slice_norm hg.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).2]
  apply eLpNorm_mono_enorm_ae hg.integral_prod_right'.aestronglyMeasurable
  filter_upwards with y
  rw [enorm_eq_self]
  exact enorm_mean _

end SpontaneousStochasticity.BlockExpansion.Conditioning
