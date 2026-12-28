module

public import SpontaneousStochasticity.Deductions.Commutator.Series

/-! # Scalar estimates and Sobolev representatives in Lemma 10.8 -/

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

open scoped Real

local notation "B" => besselPotential E ℂ

@[expose] def grad (a : E → ℝ) (u : L²) (m x : E) :=
  fderiv ℝ (fun w => ∫ y, a (w-y) • u y) x m

theorem grad_eq {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (u : L²) (m : E) : grad a u m = derivKernel a m ⋆[mulℝ, volume] (u : E → ℂ) := by
  funext x
  have he : (fun w => ∫ y, a (w-y) • u y) = a ⋆[mulℝ, volume] (u : E → ℂ) := by
    rw [← convolution_flip]
    rfl
  rw [grad, he, convolution_deriv ha hc ((Lp.memLp u).locallyIntegrable (by norm_num))]

theorem lp_representative {u : L²} {f : E → ℂ} (h : (u : E → ℂ) =ᵐ[volume] f) :
    MemLp f 2 volume ∧ lpNorm f 2 volume = ‖u‖ :=
  ⟨by rw [MemLp, ← eLpNorm_congr_ae h]; exact Lp.memLp u, norm_ae h⟩

theorem grad_series {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (u : L²) {v : ℕ → L²} {m : E}
    (hv : HasSum (fun l => ι₂ (v l)) (lineDerivOp m (ι₂ u))) (x : E) :
    HasSum (fun l => (a ⋆[mulℝ, volume] (v l : E → ℂ)) x) (grad a u m x) := by
  simpa only [test_density, test_gradient, grad] using eval_series hv (test ha hc x)

theorem grad_estimate {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {γ : ℝ} (hg : γ ≤ 1) (u : L²) (n : ℕ) {m : E} (hm : ‖m‖ ≤ 1)
    {C : ℝ} (hC : 0 < C)
    (hdec : ∀ l, ∀ ξ ∈ shell l, ‖𝓕 (Complex.ofReal ∘ a) ξ‖ ≤ C * ((2 : ℝ)⁻¹ ^ (l - n)) ^ 2)
    (hs : Summable (fun l => endpointKernel γ (endpointLag n l) * coeff γ u l)) :
    MemLp (grad a u m) 2 volume ∧ lpNorm (grad a u m) 2 volume ≤
      C * (4 * π) * freq γ n * envelope γ (coeff γ u) n := by
  have he (l : ℕ) := smooth_band ha hc u l hm (by positivity) (hdec l)
  choose v w hv hn hw _hw' hnorm using he
  have ht := (sum_bands u).map (lineDerivOpCLM ℂ 𝓢'(E, ℂ) m ∘L ι₂)
    (lineDerivOpCLM ℂ 𝓢'(E, ℂ) m ∘L ι₂).continuous
  change HasSum (fun l => lineDerivOp m (ι₂ (band u l))) (lineDerivOp m (ι₂ u)) at ht
  simp_rw [hv] at ht
  have hi (l : ℕ) := lp_representative (hw l)
  have hc' (l : ℕ) : 0 ≤ endpointKernel γ (endpointLag n l) * coeff γ u l := by
    unfold endpointKernel coeff; positivity
  unfold envelope
  apply sum_norm (K := C * (4 * π) * freq γ n) (F := fun l => a ⋆[mulℝ, volume] (v l : E → ℂ)) (fun l =>
    (hc.continuous_convolution_left mulℝ ha.continuous
      ((Lp.memLp (v l)).locallyIntegrable (by norm_num))).measurable)
    (grad_series ha hc u ht) (fun l => (hi l).1) (by unfold freq; positivity) hc' hs
  intro l
  rw [(hi l).2]
  refine (hnorm l).trans ((mul_le_mul_of_nonneg_left (hn l) (by positivity)).trans ?_)
  rw [mul_assoc (4 * π), freq_coeff]
  convert mul_le_mul_of_nonneg_left (scale_decay hg n l)
    (show 0 ≤ C * (4 * π) * coeff γ u l by unfold coeff; positivity) using 1 <;> ring

/-- For each entry, the product distribution and the sharp series bound
hold at every smoothing scale with the same constant. -/
theorem scalar_flux {a b : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Metric.closedBall 0 1) (hn : ∀ x, 0 ≤ a x) (hi : (∫ x, a x) = 1)
    (hb : Continuous b) {γ A M : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) (hA : 0 ≤ A)
    (h : ∀ l x y, ‖y-x‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖b y - b x‖ ≤ A * endpointModulus γ l)
    (hM : ∀ x, ‖b x‖ ≤ M)
    {T : L² →L[ℂ] L²} (hT : Multiplies (3 * γ / 4) b T)
    (hdual : (∀ (D : 𝓢'(E, ℂ)) (v : L²), B (-(3 * γ / 4)) D = ι₂ v →
        ∃ J : 𝓢'(E, ℂ), B (-(3 * γ / 4)) J = ι₂ (ContinuousLinearMap.adjoint T v)))
    {u : L²} (hu : MemLogarithmicEndpoint γ u) {m : E} (hm : ‖m‖ ≤ 1) :
    let θ := 3 * γ / 4
    ∃ (J : 𝓢'(E, ℂ)) (z : L²), B (-θ) (lineDerivOp m (ι₂ u)) = ι₂ z ∧
      B (-θ) J = ι₂ (ContinuousLinearMap.adjoint T z) ∧
      ∀ n : ℕ,
        let F := fun x => J (test (kernel_smooth ha n) (kernel_compact hs n) x) -
          b x • grad (kernel a n) u m x
        MemLp F 2 volume ∧ lpNorm F 2 volume ≤
          commCost a A m * cost γ n * envelope γ (coeff γ u) n := by
  intro θ
  choose v hv _hvf hnv using fun l => bernstein u l hm
  obtain ⟨J, z, w, hz, hj, hw, hv', hj'⟩ :=
    flux_series (by unfold θ; linarith : 1 - θ < 1 - γ / 2) hb hM hT hdual hu v hv
  refine ⟨J, z, hz, hj, fun n => ?_⟩
  have hc := kernel_compact hs n
  have hk := kernel_smooth ha n
  have he (l : ℕ) := comm_scale ha hs hn hi hb hg' hA h u n l (hv l) (hnv l)
  have ht := (summable_endpoint_weighted_convolution hg (coeff γ u)
    (coeff_nonneg γ u) (scale_sum hg' hu).1).1 n
  have hd := derivCost_nonneg a m
  unfold envelope
  apply sum_norm (F := fun l => comm (kernel a n) b (v l)) (K := commCost a A m * cost γ n)
    (fun l => (comm_continuous hk.continuous hc hb
      ((Lp.memLp (v l)).locallyIntegrable (by norm_num))).measurable)
    (series_comm hk hc hb hw hv' hj') (fun l => (he l).1)
    (by unfold commCost cost; positivity)
    (fun l => by unfold endpointKernel coeff; positivity) ht (fun l => (he l).2)

end

end SpontaneousStochasticity.Deductions.Commutator
