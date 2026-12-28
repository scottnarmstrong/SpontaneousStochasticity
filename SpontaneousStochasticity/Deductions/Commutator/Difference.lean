module

public import SpontaneousStochasticity.Deductions.Commutator.Tests
import SpontaneousStochasticity.Endpoint.Young
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # Kernel differences and their square integral estimates -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open scoped SchwartzMap Convolution ContDiff
open ENNReal MeasureTheory.Measure Function LineDeriv TemperedDistribution

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

@[expose] def comm (a b : E → ℝ) (g : E → ℂ) (x : E) : ℂ :=
  ∫ y, (a (x-y) * (b y - b x)) • g y

theorem comm_eq {a b : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (hb : Continuous b) {g : E → ℂ} (hg : LocallyIntegrable g volume) (x : E) :
    comm a b g x = (a ⋆[mulℝ, volume] (fun y => b y • g y)) x -
      b x • (a ⋆[mulℝ, volume] g) x := by
  let k := fun y => a (x-y)
  have hk : Continuous k := ha.comp (show Continuous (fun y : E => x-y) by fun_prop)
  have hs : HasCompactSupport k := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hi (c : E → ℝ) (h : Continuous c) :
      Integrable (fun y => (a (x-y) * c y) • g y) volume :=
    hg.integrable_smul_left_of_hasCompactSupport (hk.mul h) (hs.mul_right (f' := c))
  simp only [comm, convolution_lsmul_swap, mul_sub, sub_smul]
  rw [integral_sub (hi b hb) (hi (fun _ => b x) continuous_const), ← integral_smul]
  simp only [mul_smul, smul_comm (a _ : ℝ) (b x)]

theorem comm_continuous {a b : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (hb : Continuous b) {g : E → ℂ} (hg : LocallyIntegrable g volume) :
    Continuous (comm a b g) := by
  rw [funext (comm_eq ha hc hb hg)]
  exact (hc.continuous_convolution_left mulℝ ha (hg.continuous_smul hb)).sub
    (hb.smul (hc.continuous_convolution_left mulℝ ha hg))

/-- The kernel acts on L² with norm at most its L¹ mass. -/
theorem young_bound {a : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (u : L²) {f : E → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∀ x, ‖f x‖ ≤ (∫ y, a (x-y) * ‖u y‖)) :
    MemLp f 2 volume ∧ lpNorm f 2 volume ≤ (∫ y, ‖a y‖) * ‖u‖ := by
  have hi : Integrable a volume := ha.integrable_of_hasCompactSupport hc
  have he : (∫⁻ y, ‖a y‖ₑ) = ENNReal.ofReal (∫ y, ‖a y‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => norm_nonneg _)]
    simp only [ofReal_norm]
  have ht := lintegral_convolution_enorm_sq_le (m := (volume : Measure E))
    ha.stronglyMeasurable (Lp.stronglyMeasurable u).norm (by rw [he]; finiteness)
  have hh : eLpNorm f 2 volume ^ 2 ≤
      (ENNReal.ofReal (∫ y, ‖a y‖) * ‖u‖ₑ) ^ 2 := by
    rw [← Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ hf, mul_pow]
    simp only [he, enorm_norm, Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable u),
      ← Lp.enorm_def] at ht
    refine le_trans (lintegral_mono fun x => ?_) ht
    apply pow_le_pow_left' _ 2
    rw [convolution_lsmul_swap, ← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    exact (h x).trans (le_abs_self _)
  have hn := (ENNReal.pow_le_pow_left_iff (by decide : (2 : ℕ) ≠ 0)).mp hh
  refine ⟨hn.trans_lt (by finiteness), ?_⟩
  have ht' := ENNReal.toReal_mono (by finiteness) hn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), toReal_enorm] at ht'
  exact ht'

/-- The low-frequency estimate uses only the coefficient difference on the support. -/
theorem comm_bound {a b : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (hb : Continuous b) (v : L²) {Ω : ℝ} (hΩ : 0 ≤ Ω)
    (h : ∀ x y, a (x-y) ≠ 0 → ‖b y - b x‖ ≤ Ω) :
    MemLp (comm a b v) 2 volume ∧
      lpNorm (comm a b v) 2 volume ≤ Ω * (∫ y, ‖a y‖) * ‖v‖ := by
  have hv := (Lp.memLp v).locallyIntegrable (by norm_num)
  have hc' : HasCompactSupport (fun y => Ω * ‖a y‖) := hc.norm.mul_left
  have he : (∫ y, ‖Ω * ‖a y‖‖) = Ω * ∫ y, ‖a y‖ := by
    simp only [norm_mul, Real.norm_of_nonneg hΩ, norm_norm, integral_const_mul]
  rw [← he]
  apply young_bound (continuous_const.mul ha.norm) hc' v
    (comm_continuous ha hc hb hv).aestronglyMeasurable
  intro x
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
  · exact hc'.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) (continuous_const.mul ha.norm)
      ((Lp.memLp v).norm.locallyIntegrable (by norm_num)) x |>.integrable_swap
  · filter_upwards with y
    rw [norm_smul, norm_mul]
    by_cases hz : a (x-y) = 0
    · simp [hz]
    · simp only [Pi.mul_apply, mul_comm Ω]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h x y hz) (norm_nonneg _)) (norm_nonneg _)

end

end SpontaneousStochasticity.Deductions.Commutator
