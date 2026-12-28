module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsCurrentPair
public import SpontaneousStochasticity.Statements.Defs.Yaglom.EVec
import SpontaneousStochasticity.Domain.Close.DerivativeMollification
import SpontaneousStochasticity.Endpoint.MollifierDerivative
import SpontaneousStochasticity.Fractional.FrozenDuality
import Mathlib.Topology.MetricSpace.Thickening

/-! # Independence of the local Sobolev pairing from order and cutoff -/

public section

namespace SpontaneousStochasticity.Yaglom

open Domain Endpoint Filter Homogenization LineDeriv MeasureTheory
  Set TemperedDistribution TopologicalSpace
open scoped ENNReal Convolution ComplexInnerProductSpace Topology

variable {d : ℕ}

private theorem current_smooth_eq_of_ball_ae (n : ℕ) {u v : EVec d → ℂ} {x : EVec d}
    (h : ∀ᵐ y ∂volume, y ∈ Metric.ball x ((2 : ℝ)⁻¹ ^ n) → u y = v y) :
    dyadicSmooth n u x = dyadicSmooth n v x := by
  rw [dyadicSmooth, dyadicSmooth, convolution_lsmul_swap, convolution_lsmul_swap]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  by_cases hb : y ∈ Metric.ball x ((2 : ℝ)⁻¹ ^ n)
  · rw [hy hb]
  · have hd : (2 : ℝ)⁻¹ ^ n ≤ ‖x - y‖ := by
      simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev y x, not_lt] using hb
    rw [dyadicMollifier_eq_zero n hd, zero_smul, zero_smul]

private theorem current_smooth_deriv_eq_eventually {u v : EVec d → ℂ} {K O : Set (EVec d)}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (huv : ∀ᵐ x ∂volume, x ∈ O → u x = v x) :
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
  exact current_smooth_eq_of_ball_ae n (huv.mono fun _ hz hyy => hz (hsub hyy))

/-- The opposite Bessel weights cancel on every mollified evaluation. -/
private theorem current_pairing_tendsto_unweighted (q : ℝ) (m : EVec d)
    (w D b B : Lp (α := EVec d) ℂ 2 volume)
    (hD : besselPotential _ ℂ (-q) (lineDerivOp m (Lp.toTemperedDistribution w)) =
      Lp.toTemperedDistribution D)
    (hB : besselPotential _ ℂ q (Lp.toTemperedDistribution b) =
      Lp.toTemperedDistribution B) :
    Tendsto (fun n => ∫ x, inner ℂ (fderiv ℝ (dyadicSmooth n w) x m) (b x))
      atTop (𝓝 (inner ℂ D B)) := by
  obtain ⟨F, V, hF, hV, hlim⟩ := domain_mollified_derivative_tendsto_bessel (-q) m w D hD
  refine (hlim.inner tendsto_const_nhds).congr fun n => ?_
  rw [← Fractional.inner_eq_inner_opposite_besselPotential q (F n) b (V n) B (hV n) hB,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF n] with x hx
  change F n x = _ at hx
  rw [hx]

/-- Compactly supported tests give the same value at any admissible order and cutoff. -/
theorem domainFluxPairing_eq_across_cutoffs {d : ℕ} (q q' : ℝ)
    (k : Vec d → Mat d) (u zeta zeta' : Vec d → ℝ)
    (K : Set (Vec d)) (hK : IsCompact K)
    (hzeta : K ⊆ interior {x | zeta x = 1}) (hzeta' : K ⊆ interior {x | zeta' x = 1})
    (psi : EVec d → Fin d → ℂ) (hpsi : ∀ x, WithLp.ofLp x ∉ K → ∀ i, psi x i = 0)
    (a a' : ℂ) (ha : domainFluxPairing q k u zeta psi a)
    (ha' : domainFluxPairing q' k u zeta' psi a') : a = a' := by
  obtain ⟨w, D, b, B, hw, hD, rfl⟩ := ha
  obtain ⟨w', D', b', B', hw', hD', rfl⟩ := ha'
  let f : EVec d ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let K' : Set (EVec d) := f ⁻¹' K
  let O : Set (EVec d) :=
    f ⁻¹' (interior {x | zeta x = 1} ∩ interior {x | zeta' x = 1})
  have hKO : K' ⊆ O := fun _ hx => ⟨hzeta hx, hzeta' hx⟩
  have hO : IsOpen O := (isOpen_interior.inter isOpen_interior).preimage f.continuous
  have hK' : IsCompact K' := f.toHomeomorph.isCompact_preimage.mpr hK
  have huv : ∀ᵐ x ∂volume, x ∈ O → w x = w' x := by
    filter_upwards [hw, hw'] with x hx hx' hxo
    have hz : zeta (WithLp.ofLp x) = 1 := interior_subset (s := {x | zeta x = 1}) hxo.1
    have hz' : zeta' (WithLp.ofLp x) = 1 := interior_subset (s := {x | zeta' x = 1}) hxo.2
    rw [hx, hx', hz, hz']
  apply Finset.sum_congr rfl
  intro i _
  let m := EuclideanSpace.single (𝕜 := ℝ) i 1
  have hlim := current_pairing_tendsto_unweighted q m w (D i) (b i) (B i) (hD i).1 (hD i).2.2
  have hlim' := current_pairing_tendsto_unweighted q' m w' (D' i) (b' i) (B' i)
    (hD' i).1 (hD' i).2.2
  refine tendsto_nhds_unique (hlim.congr' ?_) hlim'
  filter_upwards [current_smooth_deriv_eq_eventually hK' hO hKO huv] with n hn
  apply integral_congr_ae
  filter_upwards [(hD i).2.1, (hD' i).2.1] with x hx hx'
  by_cases h : x ∈ K'
  · rw [hn x h, hx, hx']
  · have hz : ∀ j : Fin d, psi x j = 0 := hpsi x h
    rw [hx, hx']
    simp only [hz, mul_zero, Finset.sum_const_zero, inner_zero_right]

/-- Proof of the uniqueness statement for current pairings. -/
theorem isCurrentPair_unique_proof {d : ℕ} {G : Opens (Vec d)} (gamma : ℝ) (k : Vec d → Mat d)
    (u : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) (K : Set (Vec d)) (_hK : IsCompact K)
    (psi : Vec d → Vec d) (a a' : ℝ) :
    IsCurrentPair gamma k u K psi a → IsCurrentPair gamma k u K psi a' → a = a' := by
  rintro ⟨q, zeta, _, _, hzeta, hpsi, b, hb, rfl⟩ ⟨q', zeta', _, _, hzeta', _, b', hb', rfl⟩
  refine congrArg Complex.re
    (domainFluxPairing_eq_across_cutoffs q q' k u zeta zeta' K _hK hzeta hzeta' _ ?_ b b' hb hb')
  intro x hx i
  rw [hpsi _ hx]
  rfl

/-- A real vector test against the real stream and primitive has a real pairing. -/
theorem current_pairing_ofReal_re {q : ℝ} {k : Vec d → Mat d} {u zeta : Vec d → ℝ}
    {psi : Vec d → Vec d} {a : ℂ}
    (ha : domainFluxPairing q k u zeta
      (fun x i => Complex.ofReal (psi (WithLp.ofLp x) i)) a) :
    Complex.ofReal a.re = a := by
  obtain ⟨w, D, b, B, hw, hD, rfl⟩ := ha
  apply Complex.conj_eq_iff_re.mp
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let m := EuclideanSpace.single (𝕜 := ℝ) i 1
  have hd (n : ℕ) (x : EVec d) :
      (starRingEnd ℂ) (fderiv ℝ (dyadicSmooth n w) x m) =
        fderiv ℝ (dyadicSmooth n w) x m := by
    rw [fderiv_dyadicSmooth_apply_of_locallyIntegrable n
      ((Lp.memLp w).locallyIntegrable (by norm_num)), ← integral_conj]
    apply integral_congr_ae
    filter_upwards [hw] with y hy
    simp only [hy, Complex.real_smul, map_mul, Complex.conj_ofReal]
  have hlim := current_pairing_tendsto_unweighted q m w (D i) (b i) (B i) (hD i).1 (hD i).2.2
  have hconj := (Complex.continuous_conj.tendsto _).comp hlim
  refine tendsto_nhds_unique (hconj.congr fun n => ?_) hlim
  change (starRingEnd ℂ) (∫ x, inner ℂ (fderiv ℝ (dyadicSmooth n w) x m) (b i x)) = _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [(hD i).2.1] with x hx
  change (starRingEnd ℂ) ((b i x) * (starRingEnd ℂ) (fderiv ℝ (dyadicSmooth n w) x m)) = _
  change (starRingEnd ℂ) (b i x * (starRingEnd ℂ) (fderiv ℝ (dyadicSmooth n w) x m)) =
    b i x * (starRingEnd ℂ) (fderiv ℝ (dyadicSmooth n w) x m)
  rw [map_mul, Complex.conj_conj, hd n x, hx]
  simp only [map_sum, map_mul, Complex.conj_ofReal]

end SpontaneousStochasticity.Yaglom
