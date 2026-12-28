module

public import SpontaneousStochasticity.Deductions.Commutator.Duality
public import SpontaneousStochasticity.Deductions.Commutator.Estimate
import SpontaneousStochasticity.Endpoint.EndpointSeries

/-! # Evaluation and passage from band estimates to full L² estimates -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open scoped SchwartzMap Convolution ContDiff
open MeasureTheory.Measure Function LineDeriv TemperedDistribution

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

open Filter
open scoped Topology Real

theorem norm_ae {f : E → ℂ} {g : L²} (h : (g : E → ℂ) =ᵐ[volume] f) :
    lpNorm f 2 volume = ‖g‖ := by
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae h, Lp.norm_def]

theorem eval_series {v : ℕ → L²} {J : 𝓢'(E, ℂ)} (h : HasSum (fun l => ι₂ (v l)) J)
    (ψ : 𝓢(E, ℂ)) : HasSum (fun l => ι₂ (v l) ψ) (J ψ) := by
  have hc : Continuous (fun F : 𝓢'(E, ℂ) => F ψ) := continuous_eval_const ψ
  have ht := hc.continuousAt.tendsto.comp h
  apply ht.congr
  intro s
  change (∑ l ∈ s, ι₂ (v l)) ψ = ∑ l ∈ s, ι₂ (v l) ψ
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.sum_insert hl, ← ih]
    rfl

theorem sum_norm {f : E → ℂ} {F : ℕ → E → ℂ} (hm : ∀ l, Measurable (F l))
    (hf : ∀ x, HasSum (fun l => F l x) (f x)) (hF : ∀ l, MemLp (F l) 2 volume)
    {K : ℝ} (hK : 0 ≤ K) {c : ℕ → ℝ} (hc : ∀ l, 0 ≤ c l) (hs : Summable c)
    (he : ∀ l, lpNorm (F l) 2 volume ≤ K * c l) :
    MemLp f 2 volume ∧ lpNorm f 2 volume ≤ K * ∑' l, c l := by
  have ht := eLpNorm_le_of_tendsto_partial_sum F f hm (fun x => (hf x).tendsto_sum_nat)
    K c hK hc hs (fun l => by rw [← ofReal_lpNorm (hF l)]; exact ENNReal.ofReal_le_ofReal (he l))
  have hnn : 0 ≤ ∑' l, c l := tsum_nonneg hc
  exact ⟨ht.1, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    (by rw [ofReal_lpNorm ht.1]; exact ht.2)⟩

theorem series_comm {a b : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hb : Continuous b) {u : L²} {v w : ℕ → L²} {m : E} {J : 𝓢'(E, ℂ)}
    (hw : ∀ l, ∀ᵐ x ∂volume, w l x = b x • v l x)
    (hv : HasSum (fun l => ι₂ (v l)) (lineDerivOp m (ι₂ u)))
    (hj : HasSum (fun l => ι₂ (w l)) J) (x : E) :
    HasSum (fun l => comm a b (v l) x)
      (J (test ha hc x) - b x • fderiv ℝ (fun w => ∫ y, a (w-y) • u y) x m) := by
  rw [← test_gradient ha hc]
  have ht := (eval_series hj (test ha hc x)).sub
    ((eval_series hv (test ha hc x)).const_smul (b x))
  refine ht.congr_fun (fun l => ?_)
  rw [comm_eq ha.continuous hc hb ((Lp.memLp (v l)).locallyIntegrable (by norm_num)),
    test_density, test_density, convolution_congr mulℝ EventuallyEq.rfl (hw l)]

end

end SpontaneousStochasticity.Deductions.Commutator
