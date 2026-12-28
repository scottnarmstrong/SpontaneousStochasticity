module

public import SpontaneousStochasticity.Radial.HarmonicMean
public import SpontaneousStochasticity.Radial.Young

/-! # Local Young estimates after subtracting a harmonic replacement -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory Metric Set
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal Convolution

/-- On the window where a radial kernel fixes a weak harmonic function, the
mollification error is bounded by twice the L² error of harmonic replacement.
All norms in this estimate use restricted Lebesgue measure. -/
theorem radial_local_mollification_error {d : ℕ} [NeZero d]
    {U V W : Set (Vec d)} (hU : IsOpen U) (hV : MeasurableSet V) (hVU : V ⊆ U)
    (hW : MeasurableSet W) (hVW : V ⊆ W) (hWU : W ⊆ U)
    {ε ρ : ℝ} (hε : 0 < ε) (hwin : W ⊆ innerRegion U ε)
    (hball : ∀ x ∈ V, ball (toEuc x) ρ ⊆ (toEuc : Vec d → EuclideanSpace ℝ (Fin d)) '' W)
    (w h : H1Function U) (hh : IsWeaklyHarmonicOn U h)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Continuous K) (hcs : HasCompactSupport K)
    (hKnonneg : ∀ x, 0 ≤ K x) (hrad : ∀ {a b}, ‖a‖ = ‖b‖ → K a = K b)
    (hsupp : ∀ y, ρ ≤ ‖y‖ → K y = 0) (hmass : ∫ y, K y = 1) :
    let κ := K ∘ (toEuc : Vec d → EuclideanSpace ℝ (Fin d))
    let L := ContinuousLinearMap.lsmul ℝ ℝ
    eLpNorm (fun x => w.toFun x - (κ ⋆[L, volume] U.indicator w.toFun) x)
        2 (volume.restrict V) ≤
      2 * eLpNorm (fun x => w.toFun x - h.toFun x) 2 (volume.restrict U) := by
  intro κ L
  let w₀ := U.indicator w.toFun
  let h₀ := U.indicator h.toFun
  let f := fun x => w₀ x - h₀ x
  have hw : MemLp w₀ 2 volume := (memLp_indicator_iff_restrict hU.measurableSet).mpr w.memL2
  have hhL : MemLp h₀ 2 volume := (memLp_indicator_iff_restrict hU.measurableSet).mpr h.memL2
  have hf : MemLp f 2 volume := hw.sub hhL
  have hκc : Continuous κ := hK.comp toEuc.continuous
  have hκs : HasCompactSupport κ := hcs.comp_homeomorph toEuc.toHomeomorph
  have hκint : Integrable κ := hκc.integrable_of_hasCompactSupport hκs
  have hκ₁ : eLpNorm κ 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_enorm hκint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hκint]
    have hκnn (x : Vec d) : 0 ≤ κ x := hKnonneg _
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hκnn _)]
    change ENNReal.ofReal (∫ x, K (toEuc x)) = 1
    rw [(measurePreserving_toEuc d).integral_comp (measurableEmbedding_toEuc d) K, hmass,
      ENNReal.ofReal_one]
  have hsuppW (x : Vec d) (hx : x ∈ V) (y : Vec d) (hy : y ∉ W) :
      κ (x - y) = 0 := by
    change K (toEuc (x - y)) = 0
    rw [map_sub]
    apply hsupp
    by_contra! hlt
    have hb : toEuc y ∈ ball (toEuc x) ρ := by
      rwa [mem_ball, dist_comm, dist_eq_norm]
    obtain ⟨p, hp, he⟩ := hball x hx hb
    exact hy (toEuc.injective he ▸ hp)
  have hfix := radial_weak_harmonic_mollification_ae hU hV hW hVW hε hwin hball hh hK hcs hrad hsupp hmass
  have hfix' : (κ ⋆[L, volume] h₀) =ᵐ[volume.restrict V] h.toFun := by
    filter_upwards [hfix, ae_restrict_mem hV] with x hx hVx
    rw [← hx, convolution_lsmul_swap]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ U
      · simp only [h₀, indicator_of_mem hy, κ, Function.comp_apply, map_sub, smul_eq_mul]
      · change κ (x - y) • U.indicator h.toFun y = _
        rw [indicator_of_notMem hy, smul_zero]
        change 0 = K (toEuc x - toEuc y) * h.toFun y
        rw [← map_sub, ← show κ (x - y) = K (toEuc (x - y)) from rfl,
          hsuppW x hVx y (fun h => hy (hWU h)), zero_mul]
  have hdif : (κ ⋆[L, volume] f) =ᵐ[volume] fun x =>
      (κ ⋆[L, volume] w₀) x - (κ ⋆[L, volume] h₀) x := by
    let v := fun x y => κ (x - y)
    have hκ₂ : MemLp κ 2 volume := hκc.memLp_of_hasCompactSupport hκs
    apply Filter.Eventually.of_forall
    intro x
    have hInt (u : Vec d → ℝ) (hu : MemLp u 2 volume) : Integrable (fun y => v x y * u y) volume :=
      (hκ₂.comp_measurePreserving (volume.measurePreserving_sub_left x)).integrable_mul hu
    simp only [L, convolution_lsmul_swap, smul_eq_mul]
    simp_rw [f, mul_sub]
    rw [integral_sub (hInt _ hw) (hInt _ hhL)]
  have hEq : (fun x => w.toFun x - (κ ⋆[L, volume] w₀) x) =ᵐ[volume.restrict V]
      fun x => f x - (κ ⋆[L, volume] f) x := by
    filter_upwards [ae_restrict_mem hV, hfix', ae_restrict_of_ae hdif] with x hx h1 h2
    rw [h2, h1, show f x = w.toFun x - h.toFun x by
      simp only [f, w₀, h₀, indicator_of_mem (hVU hx)]]
    ring
  have hy := radial_young_l1_l2 (memLp_one_iff_integrable.mpr hκint) hf.aestronglyMeasurable
  rw [hκ₁, one_mul] at hy
  have he : eLpNorm f 2 volume = eLpNorm (fun x => w.toFun x - h.toFun x) 2 (volume.restrict U) := by
    rw [show f = U.indicator (fun x => w.toFun x - h.toFun x) by
      ext x
      by_cases hx : x ∈ U <;> simp [f, w₀, h₀, hx], eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet]
  rw [eLpNorm_congr_ae hEq, ← he, two_mul]
  refine (eLpNorm_sub_le (p := 2) (by norm_num)).trans ?_
  exact add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self)
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hy)

end SpontaneousStochasticity.Radial
