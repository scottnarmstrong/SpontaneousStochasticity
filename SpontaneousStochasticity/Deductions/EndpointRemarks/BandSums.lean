module

public import SpontaneousStochasticity.Deductions.Commutator.Scalar
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Summing the two Fourier estimates at a fixed smoothing scale -/

public section

namespace SpontaneousStochasticity.Deductions.EndpointRemarks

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

open Commutator Filter
open scoped Topology

/-- A summable majorant for the norms of the bands controls the norm
of the distributional sum evaluated on translated smoothing kernels. -/
private theorem band_series_bound {f : E → ℂ} {F : ℕ → E → ℂ} (hm : ∀ l, Measurable (F l))
    (hf : ∀ x, HasSum (fun l => F l x) (f x)) (hF : ∀ l, MemLp (F l) 2 volume)
    {K : ℝ} (hK : 0 ≤ K) {c : ℕ → ℝ} (hc : ∀ l, 0 ≤ c l) (hs : Summable c)
    (he : ∀ l, lpNorm (F l) 2 volume ≤ K * c l) :
    MemLp f 2 volume ∧ lpNorm f 2 volume ≤ K * ∑' l, c l := by
  let S (N : ℕ) := ∑ l ∈ Finset.range N, F l
  have hmS (N : ℕ) : Measurable (S N) := by
    simp only [S, show (∑ l ∈ Finset.range N, F l) = fun x => ∑ l ∈ Finset.range N, F l x from
      funext fun _ => Finset.sum_apply _ _ _]
    exact Finset.measurable_sum _ fun l _ => hm l
  have hlim (x : E) : Tendsto (fun I => S I x) atTop (𝓝 (f x)) := by
    simpa only [S, Finset.sum_apply] using (hf x).tendsto_sum_nat
  have hmeas : Measurable f :=
    measurable_of_tendsto_metrizable hmS (tendsto_pi_nhds.mpr hlim)
  have hfin (I : ℕ) : eLpNorm (S I) 2 volume ≤ ENNReal.ofReal (K * ∑' l, c l) := by
    apply (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
    have H (l : ℕ) : eLpNorm (F l) 2 volume ≤ ENNReal.ofReal (K * c l) := by
      rw [← ofReal_lpNorm (hF l)]
      exact ENNReal.ofReal_le_ofReal (he l)
    refine (Finset.sum_le_sum fun l _ => H l).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg hK (hc l)), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun l _ => hc l)) hK)
  have ht := (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun I => (hmS I).aestronglyMeasurable) f
    hmeas.aestronglyMeasurable (ae_of_all _ hlim)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hfin))
  have hmem : MemLp f 2 volume := ht.trans_lt ENNReal.ofReal_lt_top
  have hnn : 0 ≤ ∑' l, c l := tsum_nonneg hc
  exact ⟨hmem, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    (by rw [ofReal_lpNorm hmem]; exact ht)⟩

/-- The order parameter in the gradient sum can be chosen independently
of the stream modulus. -/
theorem band_gradient {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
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
  apply band_series_bound (K := C * (4 * π) * freq γ n) (F := fun l => a ⋆[mulℝ, volume] (v l : E → ℂ)) (fun l =>
    (hc.continuous_convolution_left mulℝ ha.continuous
      ((Lp.memLp (v l)).locallyIntegrable (by norm_num))).measurable)
    (grad_series ha hc u ht) (fun l => (hi l).1) (by unfold freq; positivity) hc' hs
  intro l
  rw [(hi l).2]
  refine (hnorm l).trans ((mul_le_mul_of_nonneg_left (hn l) (by positivity)).trans ?_)
  rw [mul_assoc (4 * π), freq_coeff]
  convert mul_le_mul_of_nonneg_left (scale_decay hg n l)
    (show 0 ≤ C * (4 * π) * coeff γ u l by unfold coeff; positivity) using 1 <;> ring

/-- Sum the commutator on the differentiated sharp bands using both regimes. -/
theorem band_flux {a b : E → ℝ} (ha : ContDiff ℝ ∞ a)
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
  apply band_series_bound (F := fun l => comm (kernel a n) b (v l)) (K := commCost a A m * cost γ n)
    (fun l => (comm_continuous hk.continuous hc hb
      ((Lp.memLp (v l)).locallyIntegrable (by norm_num))).measurable)
    (series_comm hk hc hb hw hv' hj') (fun l => (he l).1)
    (by unfold commCost cost; positivity)
    (fun l => by unfold endpointKernel coeff; positivity) ht (fun l => (he l).2)

end

end SpontaneousStochasticity.Deductions.EndpointRemarks
