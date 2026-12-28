module

public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.Fractional.BesselNorm
import SpontaneousStochasticity.Domain.CubeSubcritical
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Strong subcritical convergence of the extended potentials -/

public section

namespace SpontaneousStochasticity.Deductions.StrongTrials

open Filter FourierTransform
open MeasureTheory TemperedDistribution TopologicalSpace
open scoped ENNReal SchwartzMap Topology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ

private noncomputable def density (s : ℝ) (F : E → ℂ) (x : E) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ s) * ‖F x‖ₑ ^ (2 : ℕ)

private theorem measurable_density (s : ℝ) {F : E → ℂ} (hF : Measurable F) :
    Measurable (density s F) := by
  have hc : Continuous (fun x : E => (1 + ‖x‖ ^ 2) ^ s) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const (fun x => Or.inl (by positivity : 1 + ‖x‖ ^ 2 ≠ (0 : ℝ)))
  exact (ENNReal.continuous_ofReal.measurable.comp hc.measurable).mul (hF.enorm.pow_const _)

private theorem tendsto_density (s : ℝ) {F : ℕ → E → ℂ} {f : E → ℂ} (x : E)
    (h : Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => density s (F n) x) atTop (𝓝 (density s f x)) :=
  ENNReal.Tendsto.const_mul ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp h.enorm) (Or.inr ENNReal.ofReal_ne_top)

private theorem bessel_rep_of_fatou (t : ℝ) (U : ℕ → L²) (u : L²) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ᶠ n in atTop, ∃ V : L², B t (ι₂ (U n)) = ι₂ V ∧ ‖V‖ ≤ C)
    (hlim : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun n => (𝓕 (U n)) x) atTop (𝓝 ((𝓕 u) x))) :
    ∃ V : L², B t (ι₂ u) = ι₂ V ∧ ‖V‖ ≤ C := by
  apply (Fractional.exists_besselPotential_eq_lp_norm_le_iff t u hC).2
  change (∫⁻ x, density t (⇑(𝓕 u : L²)) x) ≤ ENNReal.ofReal C ^ (2 : ℕ)
  calc
    _ = ∫⁻ x, liminf (fun n => density t (⇑(𝓕 (U n) : L²)) x) atTop :=
      lintegral_congr_ae (hlim.mono fun x hx => (tendsto_density t x hx).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, density t (⇑(𝓕 (U n) : L²)) x) atTop :=
      lintegral_liminf_le (fun n => measurable_density t (Lp.stronglyMeasurable _).measurable)
    _ ≤ _ := liminf_le_of_frequently_le' (hU.mono fun n hn =>
      (Fractional.exists_besselPotential_eq_lp_norm_le_iff t (U n) hC).1 hn).frequently

private theorem lintegral_low_frequencies (s R K : ℝ)
    (F : ℕ → E → ℂ) (hm : ∀ n, Measurable (F n))
    (hlim : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun n => F n x) atTop (𝓝 0))
    (hbound : ∀ᵐ x ∂(volume : Measure E), ∀ n, ‖F n x‖ ≤ K) :
    Tendsto (fun n => ∫⁻ x in Metric.closedBall (0 : E) R, density s (F n) x) atTop (𝓝 0) := by
  let S := Metric.closedBall (0 : E) R
  let μ := volume.restrict S
  let A := ENNReal.ofReal ((1 + R ^ 2) ^ max s 0) * ENNReal.ofReal K ^ (2 : ℕ)
  have hμ : μ Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : E) R).measure_lt_top
  have H := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun n => density s (F n)) (f := fun _ => 0) (fun _ => A)
  rw [lintegral_zero] at H
  apply H (fun n => measurable_density s (hm n))
  · intro n
    filter_upwards [ae_restrict_mem₀ (μ := volume) Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
      ae_restrict_of_ae hbound] with x hx hKx
    have hx' : ‖x‖ ≤ R := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx
    have hW : (1 + ‖x‖ ^ 2) ^ s ≤ (1 + R ^ 2) ^ max s 0 :=
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg ‖x‖))
        (le_max_left _ _)).trans
        (Real.rpow_le_rpow (by positivity) (add_le_add_right (pow_le_pow_left₀ (norm_nonneg x) hx' 2) 1)
          (le_max_right _ _))
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hW) (pow_le_pow_left'
      (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hKx n)) 2)
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top (by dsimp [A]; finiteness) hμ.ne
  · filter_upwards [ae_restrict_of_ae hlim] with x hx
    simpa [density] using tendsto_density s (f := fun _ => 0) x hx

private theorem lintegral_high_frequencies {s t R : ℝ} (hst : s < t)
    (hR : 1 ≤ R) (F : E → ℂ) (hF : Measurable F) :
    (∫⁻ x in (Metric.closedBall (0 : E) R)ᶜ, density s F x) ≤
      ENNReal.ofReal ((1 + R ^ 2) ^ (s - t)) * ∫⁻ x, density t F x := by
  let S := Metric.closedBall (0 : E) R
  let W := ENNReal.ofReal ((1 + R ^ 2) ^ (s - t))
  calc
    _ ≤ ∫⁻ x in Sᶜ, W * density t F x := by
      apply setLIntegral_mono' Metric.isClosed_closedBall.measurableSet.compl
      intro x hx
      have hx' : R ≤ ‖x‖ := le_of_lt (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx)
      have hbase : 1 + R ^ 2 ≤ 1 + ‖x‖ ^ 2 :=
        add_le_add_right (pow_le_pow_left₀ (zero_le_one.trans hR) hx' 2) 1
      have hp : (1 + ‖x‖ ^ 2) ^ (s - t) ≤ (1 + R ^ 2) ^ (s - t) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbase (sub_nonpos.mpr hst.le)
      unfold density W
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      calc
        (1 + ‖x‖ ^ 2) ^ s =
            (1 + ‖x‖ ^ 2) ^ (s - t) * (1 + ‖x‖ ^ 2) ^ t := by
          rw [← Real.rpow_add (by positivity), sub_add_cancel]
        _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ _ := by
      rw [lintegral_const_mul _ (measurable_density t hF)]
      gcongr
      exact Measure.restrict_le_self

/-- Bounded high Sobolev norms control the Fourier tail of the potential
differences. On each frequency ball, dominated convergence controls the rest. -/
theorem bessel_strong_of_fourier {s t : ℝ} (hst : s < t) (U : ℕ → L²) (u : L²)
    {C K : ℝ} (hC : 0 ≤ C)
    (hU : ∀ᶠ n in atTop, ∃ V : L², B t (ι₂ (U n)) = ι₂ V ∧ ‖V‖ ≤ C)
    (hfourier : ∀ᵐ x ∂(volume : Measure E),
      (∀ n, ‖(𝓕 (U n)) x‖ ≤ K) ∧ ‖(𝓕 u) x‖ ≤ K ∧
        Tendsto (fun n => (𝓕 (U n)) x) atTop (𝓝 ((𝓕 u) x))) :
    ∃ (V : ℕ → L²) (v : L²),
      (∀ᶠ n in atTop, B s (ι₂ (U n)) = ι₂ (V n)) ∧ B s (ι₂ u) = ι₂ v ∧
        Tendsto V atTop (𝓝 v) := by
  obtain ⟨z, hz, hzC⟩ := bessel_rep_of_fatou t U u hC hU (hfourier.mono fun _ h => h.2.2)
  obtain ⟨v, hv, _⟩ := Domain.domain_lower_bessel_gradient hst.le hz
  change B s (ι₂ u) = ι₂ v at hv
  have hsub {n : ℕ} {a : L²} (ha : B t (ι₂ (U n)) = ι₂ a) :
      B t (ι₂ (U n - u)) = ι₂ (a - z) := by rw [map_sub, map_sub, ha, hz, map_sub]
  have htail : ∀ᶠ n in atTop, (∫⁻ x, density t (⇑(𝓕 (U n - u) : L²)) x) ≤
      ENNReal.ofReal (C + C) ^ (2 : ℕ) := by
    filter_upwards [hU] with n hn
    obtain ⟨a, ha, haC⟩ := hn
    exact (Fractional.exists_besselPotential_eq_lp_norm_le_iff t _ (add_nonneg hC hC)).1
      ⟨a - z, hsub ha, (norm_sub_le _ _).trans (add_le_add haC hzC)⟩
  let F (n : ℕ) : E → ℂ := (𝓕 (U n - u) : L²)
  have hF (n : ℕ) : F n =ᵐ[volume] fun x => (𝓕 (U n)) x - (𝓕 u) x := by
    change ((𝓕 (U n - u) : L²) : E → ℂ) =ᵐ[volume] _
    rw [show 𝓕 (U n - u) = 𝓕 (U n) - 𝓕 u from (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _]
    exact Lp.coeFn_sub _ _
  have hF' : ∀ᵐ x ∂(volume : Measure E),
      (∀ n, ‖F n x‖ ≤ K + K) ∧ Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.2 hF, hfourier] with x hx h
    simp_rw [hx]
    exact ⟨fun n => (norm_sub_le _ _).trans (add_le_add (h.1 n) h.2.1),
      sub_self ((𝓕 u) x) ▸ h.2.2.sub tendsto_const_nhds⟩
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, (∫⁻ x, density s (F n) x) ≤ ENNReal.ofReal ε ^ (2 : ℕ) := by
    let δ := ENNReal.ofReal ε ^ (2 : ℕ) / 2
    have hδ : 0 < δ := ENNReal.div_pos
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hε).ne') (by norm_num)
    have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal (R ^ (s - t)) *
        ENNReal.ofReal (C + C) ^ (2 : ℕ)) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (sub_pos.mpr hst)
      rw [neg_sub] at h
      simpa only [Function.comp_apply, ENNReal.ofReal_zero, zero_mul] using
        ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h)
          (Or.inr (by finiteness : ENNReal.ofReal (C + C) ^ (2 : ℕ) ≠ ⊤))
    obtain ⟨R, hR, hRδ⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (hlim.eventually (gt_mem_nhds hδ))).exists
    have hweight : ENNReal.ofReal ((1 + R ^ 2) ^ (s - t)) ≤ ENNReal.ofReal (R ^ (s - t)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hR)
        (by nlinarith [sq_nonneg (R - 1 / 2)]) (sub_nonpos.mpr hst.le))
    have hm (n : ℕ) : Measurable (F n) := (Lp.stronglyMeasurable _).measurable
    have hlow := lintegral_low_frequencies s R (K + K) F hm (hF'.mono fun _ h => h.2) (hF'.mono fun _ h => h.1)
    filter_upwards [htail, hlow.eventually (gt_mem_nhds hδ)] with n hn hnR
    rw [← lintegral_add_compl _ Metric.isClosed_closedBall.measurableSet]
    calc
      _ ≤ δ + δ := add_le_add hnR.le
        ((lintegral_high_frequencies hst hR (F n) (hm n)).trans
          ((mul_le_mul' hweight hn).trans hRδ.le))
      _ = _ := ENNReal.add_halves _
  classical
  have hchoose (n : ℕ) :
      ∃ V : L², (∃ w : L², B s (ι₂ (U n)) = ι₂ w) → B s (ι₂ (U n)) = ι₂ V := by
    by_cases h : ∃ w : L², B s (ι₂ (U n)) = ι₂ w
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun hh => (h hh).elim⟩
  choose V hV using hchoose
  have hV' : ∀ᶠ n in atTop, B s (ι₂ (U n)) = ι₂ (V n) := by
    filter_upwards [hU] with n hn
    obtain ⟨a, ha, _⟩ := hn
    obtain ⟨b, hb, _⟩ := Domain.domain_lower_bessel_gradient hst.le ha
    exact hV n ⟨b, hb⟩
  refine ⟨V, v, hV', hv, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [hV', hsmall (ε / 2) (by positivity : 0 < ε / 2)] with n hn hsmalln
  obtain ⟨a, ha, haε⟩ := (Fractional.exists_besselPotential_eq_lp_norm_le_iff s
    (U n - u) (by positivity : 0 ≤ ε / 2)).2 hsmalln
  change B s (ι₂ (U n - u)) = ι₂ a at ha
  have he : ι₂ (V n - v) = ι₂ a := by
    rw [← ha]
    simp only [map_sub, hn, hv]
  have hinj : Function.Injective (ι₂ : L² → 𝓢'(E, ℂ)) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  rw [dist_eq_norm, hinj he]
  exact haε.trans_lt (by linarith)

end SpontaneousStochasticity.Deductions.StrongTrials
