module

public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Domain.Close.DerivativeMollification
import SpontaneousStochasticity.Fractional.FrozenDuality
import Mathlib.Topology.MetricSpace.Thickening

/-! # Cutoff independence of the subcritical Sobolev pairing -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Filter Function Homogenization Interfaces.Domain LineDeriv MeasureTheory
open Set TemperedDistribution TopologicalSpace
open scoped Distributions ENNReal Convolution SchwartzMap ComplexInnerProductSpace Topology

variable {d : ℕ}

private theorem domain_mollify_eq_ae_ball (n : ℕ) {u v : (EuclideanSpace ℝ (Fin d)) → ℂ} {x : (EuclideanSpace ℝ (Fin d))}
    (h : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), y ∈ Metric.ball x ((2 : ℝ)⁻¹ ^ n) → u y = v y) :
    dyadicSmooth n u x = dyadicSmooth n v x := by
  rw [dyadicSmooth, dyadicSmooth, convolution_lsmul_swap, convolution_lsmul_swap]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  by_cases hb : y ∈ Metric.ball x ((2 : ℝ)⁻¹ ^ n)
  · rw [hy hb]
  · have hd : (2 : ℝ)⁻¹ ^ n ≤ ‖x - y‖ := by
      simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev y x, not_lt] using hb
    rw [dyadicMollifier_eq_zero n hd, zero_smul, zero_smul]

private theorem domain_mollify_fderiv_eq_eventually_on {u v : (EuclideanSpace ℝ (Fin d)) → ℂ} {K O : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (huv : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), x ∈ O → u x = v x) :
    ∀ᶠ n in atTop, ∀ x ∈ K,
      fderiv ℝ (dyadicSmooth n u) x = fderiv ℝ (dyadicSmooth n v) x := by
  obtain ⟨δ, hδ, hbuffer⟩ := hK.exists_cthickening_subset_open hO hKO
  have hr : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [hr.eventually_lt_const (half_pos hδ)] with n hn x hx
  have hball : Metric.ball x δ ⊆ O :=
    (Metric.ball_subset_thickening hx δ).trans ((Metric.thickening_subset_cthickening δ K).trans hbuffer)
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [Metric.ball_mem_nhds x (half_pos hδ)] with y hy
  have hy' : dist y x < δ / 2 := hy
  have hsub : Metric.ball y ((2 : ℝ)⁻¹ ^ n) ⊆ O :=
    (Metric.ball_subset_ball' (by linarith only [hn, hy'])).trans hball
  exact domain_mollify_eq_ae_ball n (huv.mono fun _ hz hyy => hz (hsub hyy))

/-- The dual pairing of a directional derivative depends only on the
primitive on an open neighborhood of the compact support of the test. -/
private theorem domain_derivative_pairing_local {θ : ℝ} (m : (EuclideanSpace ℝ (Fin d))) (u v D D' p q : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hD : besselPotential _ ℂ (-θ) (lineDerivOp m (Lp.toTemperedDistributionCLM ℂ volume 2 u)) = Lp.toTemperedDistributionCLM ℂ volume 2 D)
    (hD' : besselPotential _ ℂ (-θ) (lineDerivOp m (Lp.toTemperedDistributionCLM ℂ volume 2 v)) = Lp.toTemperedDistributionCLM ℂ volume 2 D')
    (hq : besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 p) = Lp.toTemperedDistributionCLM ℂ volume 2 q)
    {K O : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (huv : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), x ∈ O → u x = v x)
    (hp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), x ∉ K → p x = 0) :
    ⟪D, q⟫ = ⟪D', q⟫ := by
  obtain ⟨G, V, hG, hV, hlim⟩ := domain_mollified_derivative_tendsto_bessel (-θ) m u D hD
  obtain ⟨G', V', hG', hV', hlim'⟩ := domain_mollified_derivative_tendsto_bessel (-θ) m v D' hD'
  have he : (fun n => ⟪V n, q⟫) =ᶠ[atTop] fun n => ⟪V' n, q⟫ := by
    filter_upwards [domain_mollify_fderiv_eq_eventually_on hK hO hKO huv] with n hn
    rw [← Fractional.inner_eq_inner_opposite_besselPotential θ (G n) p (V n) q (hV n) hq,
      ← Fractional.inner_eq_inner_opposite_besselPotential θ (G' n) p (V' n) q (hV' n) hq,
      L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG n, hG' n, hp] with x hx hx' hpx
    by_cases h : x ∈ K
    · change G n x = _ at hx
      change G' n x = _ at hx'
      rw [hx, hx', hn x h]
    · rw [hpx h, inner_zero_right, inner_zero_right]
  exact tendsto_nhds_unique ((hlim.inner tendsto_const_nhds).congr' he)
    (hlim'.inner tendsto_const_nhds)

/-- A flux pairing on a compactly supported vector test can be transferred
to any other primitive cutoff that equals one near that support. -/
theorem domain_flux_pairing_change_cutoff {θ : ℝ} {κ : Vec d → Mat d} {u : Vec d → ℝ}
    {ζ ζ' : Vec d → ℝ} {ψ : (EuclideanSpace ℝ (Fin d)) → Fin d → ℂ} {a : ℂ}
    {K : Set (Vec d)} (hK : IsCompact K)
    (hζ : K ⊆ interior {x | ζ x = 1}) (hζ' : K ⊆ interior {x | ζ' x = 1})
    (hψ : ∀ x, WithLp.ofLp x ∉ K → ∀ i, ψ x i = 0)
    {C : ℝ} (hgrad : hasDomainGradientSobolevNormLE (-θ) (fun x => ζ' x * u x) C)
    (hpair : hasDomainFluxPairing θ κ u ζ ψ a) :
    hasDomainFluxPairing θ κ u ζ' ψ a := by
  obtain ⟨w, D, b, q, hw, hD, ha⟩ := hpair
  obtain ⟨w', D', hw', hD', _⟩ := hgrad
  let f : (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let K' : Set (EuclideanSpace ℝ (Fin d)) := f ⁻¹' K
  let O : Set (EuclideanSpace ℝ (Fin d)) := f ⁻¹' (interior {x | ζ x = 1} ∩ interior {x | ζ' x = 1})
  have hKO : K' ⊆ O := fun _ hx => ⟨hζ hx, hζ' hx⟩
  have hO : IsOpen O := (isOpen_interior.inter isOpen_interior).preimage f.continuous
  have hK' : IsCompact K' := f.toHomeomorph.isCompact_preimage.mpr hK
  have huv : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), x ∈ O → w x = w' x := by
    filter_upwards [hw, hw'] with x hx hx' hxo
    have hz : ζ (WithLp.ofLp x) = 1 := interior_subset (s := {x | ζ x = 1}) hxo.1
    have hz' : ζ' (WithLp.ofLp x) = 1 := interior_subset (s := {x | ζ' x = 1}) hxo.2
    rw [hx, hx', hz, hz']
  refine ⟨w', D', b, q, hw', fun i => ⟨hD' i, (hD i).2⟩, ha.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  refine domain_derivative_pairing_local (EuclideanSpace.single (𝕜 := ℝ) i 1) w w' (D i) (D' i) (b i) (q i)
    (hD i).1 (hD' i) (hD i).2.2 hK' hO hKO huv ?_
  filter_upwards [(hD i).2.1] with x hx h'
  rw [hx]
  exact Finset.sum_eq_zero fun j _ => by rw [hψ x h' j, mul_zero]

end SpontaneousStochasticity.Domain
