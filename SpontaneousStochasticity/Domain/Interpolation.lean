module

public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.Fractional.BesselNorm
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Strong local convergence by interpolation of Bessel norms -/

public section

namespace SpontaneousStochasticity.Domain

open Filter FourierTransform MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "B" => besselPotential E ℂ
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

private theorem domain_bessel_sq_norm (s : ℝ) (u v : L²) (hv : B s (ι₂ u) = ι₂ v) :
    (∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ s) * ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) ∂volume) =
      ENNReal.ofReal ‖v‖ ^ (2 : ℕ) := by
  have h := (Fractional.besselPotential_eq_lp_iff_ae_fourier s u v).mp hv
  rw [← Lp.norm_fourier_eq v, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    ← Fractional.lintegral_enorm_sq_eq_eLpNorm_sq volume _ (Lp.aestronglyMeasurable (𝓕 v))]
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  rw [hx, enorm_mul, mul_pow]
  congr 1
  symm
  rw [← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- Bessel norms interpolate with constant one between order zero and order
`s`. The paper uses `t = θ` and `s = 1 - θ`. -/
theorem domain_bessel_interpolate (u v : L²) {s t : ℝ} (ht : 0 < t) (hts : t < s)
    (hv : B s (ι₂ u) = ι₂ v) :
    ∃ w : L², B t (ι₂ u) = ι₂ w ∧
      ‖w‖ ≤ ‖u‖ ^ (1 - t / s) * ‖v‖ ^ (t / s) := by
  let a := t / s
  have hs : 0 < s := ht.trans hts
  have ha : 0 < a := div_pos ht hs
  have ha1 : a < 1 := (div_lt_one hs).mpr hts
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have hpq : Real.HolderConjugate (1 - a)⁻¹ a⁻¹ := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · exact (one_lt_inv₀ hb).2 (sub_lt_self _ ha)
    · simp
  let f (x : E) := ‖(𝓕 u) x‖ₑ ^ (2 : ℕ)
  let g (x : E) := ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ s) * f x
  have hf : AEMeasurable f volume :=
    (Lp.aestronglyMeasurable (𝓕 u)).aemeasurable.enorm.pow_const _
  have hg : AEMeasurable g volume := by
    have hc : Continuous (fun x : E => ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ s)) :=
      ENNReal.continuous_ofReal.comp
        ((continuous_const.add (continuous_norm.pow 2)).rpow_const
          (fun x => Or.inl (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)))
    exact hc.aemeasurable.mul hf
  have hz : B 0 (ι₂ u) = ι₂ u := by rw [besselPotential_zero, ContinuousLinearMap.id_apply]
  have hmass : (∫⁻ x, f x ∂volume) = ENNReal.ofReal ‖u‖ ^ (2 : ℕ) := by
    simpa only [Real.rpow_zero, ENNReal.ofReal_one, one_mul] using domain_bessel_sq_norm 0 u u hz
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hf :
      AEMeasurable (fun x => f x ^ (1 - a)) volume)
    (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hg :
      AEMeasurable (fun x => g x ^ a) volume)
  have he (x : E) : ((fun y => f y ^ (1 - a)) * (fun y => g y ^ a)) x =
      ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ t) * f x := by
    change f x ^ (1 - a) * g x ^ a = _
    have hbase : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hsa : s * a = t := by dsimp [a]; field_simp
    dsimp only [g]
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, mul_left_comm,
      ← ENNReal.rpow_add_of_nonneg _ _ hb.le ha.le, sub_add_cancel, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hbase.le _) ha.le,
      ← Real.rpow_mul hbase.le, hsa]
  have hfg (x : E) : (f x ^ (1 - a)) ^ (1 - a)⁻¹ = f x := by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hb.ne', ENNReal.rpow_one]
  have hgg (x : E) : (g x ^ a) ^ a⁻¹ = g x := by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ ha.ne', ENNReal.rpow_one]
  change (∫⁻ x, ((fun y => f y ^ (1 - a)) * (fun y => g y ^ a)) x ∂volume) ≤
    (∫⁻ x, (f x ^ (1 - a)) ^ (1 - a)⁻¹ ∂volume) ^ (1 / (1 - a)⁻¹) *
      (∫⁻ x, (g x ^ a) ^ a⁻¹ ∂volume) ^ (1 / a⁻¹) at hholder
  simp only [he, hfg, hgg, one_div, inv_inv, hmass, show (∫⁻ x, g x ∂volume) = _ from
    domain_bessel_sq_norm s u v hv] at hholder
  refine (Fractional.exists_besselPotential_eq_lp_norm_le_iff t u (by positivity)).2 ?_
  refine hholder.trans_eq ?_
  have hswap (x : ℝ≥0∞) (r : ℝ) : (x ^ (2 : ℕ)) ^ r = (x ^ r) ^ (2 : ℕ) := by
    simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    rw [mul_comm]
  change _ = ENNReal.ofReal (‖u‖ ^ (1 - a) * ‖v‖ ^ a) ^ (2 : ℕ)
  rw [hswap, hswap, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg u) hb.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg v) ha.le, ← mul_pow,
    ← ENNReal.ofReal_mul (by positivity)]

/-- Strong L² convergence and a uniform bound at order `1 - θ`
imply strong convergence at order `θ`. -/
theorem domain_tendsto_local_Htheta {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (u v : ℕ → L²) (u₀ v₀ : L²) (hu : Tendsto u atTop (𝓝 u₀))
    (hv : ∀ n, B (1 - θ) (ι₂ (u n)) = ι₂ (v n))
    (hv₀ : B (1 - θ) (ι₂ u₀) = ι₂ v₀)
    (C : ℝ) (hC : ∀ n, ‖v n‖ ≤ C) :
    ∃ (w : ℕ → L²) (w₀ : L²), (∀ n, B θ (ι₂ (u n)) = ι₂ (w n)) ∧
      B θ (ι₂ u₀) = ι₂ w₀ ∧ Tendsto w atTop (𝓝 w₀) := by
  have hlt : θ < 1 - θ := by linarith only [hθ']
  obtain ⟨w₀, hw₀, _⟩ := domain_bessel_interpolate u₀ v₀ hθ hlt hv₀
  have hdiff (n : ℕ) : B (1 - θ) (ι₂ (u n - u₀)) = ι₂ (v n - v₀) := by
    rw [map_sub, map_sub, hv n, hv₀, map_sub]
  choose w hw hbound using fun n => domain_bessel_interpolate _ _ hθ hlt (hdiff n)
  refine ⟨fun n => w n + w₀, w₀, fun n => ?_, hw₀, ?_⟩
  · have he := hw n
    change B θ ((Lp.toTemperedDistributionCLM ℂ volume 2) (u n - u₀)) = ι₂ (w n) at he
    rw [map_sub, map_sub, hw₀] at he
    change B θ (ι₂ (u n)) = (Lp.toTemperedDistributionCLM ℂ volume 2) (w n + w₀)
    rw [map_add, ← he, sub_add_cancel]
  have hpos : 0 < θ / (1 - θ) := div_pos hθ (hθ.trans hlt)
  have hpow : 0 < 1 - θ / (1 - θ) := sub_pos.mpr ((div_lt_one (hθ.trans hlt)).mpr hlt)
  have hlarge (n : ℕ) : ‖v n - v₀‖ ≤ C + ‖v₀‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (hC n) _)
  have hsmall : Tendsto (fun n => ‖u n - u₀‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hu.sub (tendsto_const_nhds (x := u₀))).norm
  have ht := (Real.continuousAt_rpow_const (x := 0) _ (Or.inr hpow.le)).tendsto.comp hsmall
  have ht' : Tendsto (fun n => ‖u n - u₀‖ ^ (1 - θ / (1 - θ)) *
      (C + ‖v₀‖) ^ (θ / (1 - θ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hpow.ne', zero_mul] using
      ht.mul (tendsto_const_nhds (x := (C + ‖v₀‖) ^ (θ / (1 - θ))))
  have hwlim : Tendsto w atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (hbound n).trans ?_) ht'
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hlarge n) hpos.le) (Real.rpow_nonneg (norm_nonneg _) _)
  simpa only [zero_add] using hwlim.add (tendsto_const_nhds (x := w₀))

end SpontaneousStochasticity.Domain
