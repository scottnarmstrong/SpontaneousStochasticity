module

public import SpontaneousStochasticity.CurrentResults.Angular.Images
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import SpontaneousStochasticity.Endpoint.DyadicPieces
import SpontaneousStochasticity.Fractional.BesselNorm
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Real compact smooth approximation without a support restriction

At each fixed smoothing scale the weighted symbol is bounded. We can therefore
replace the input to that smoothing by a compact real approximation in L².
-/

@[expose] public section

namespace SpontaneousStochasticity.CurrentResults.Angular

noncomputable section

open Filter Homogenization MeasureTheory TemperedDistribution TopologicalSpace Yaglom
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ}

local notation "E" => EVec d
local notation "L²" => Lp ℂ 2 (volume : Measure E)
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

open Domain Endpoint FourierTransform
open scoped Convolution

private theorem symbol_bound (q : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : E,
      ‖Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ (q / 2)) * dyadicMollifierSymbol n ξ‖ ≤ C := by
  let k : 𝓢(E, ℂ) :=
    ((hasCompactSupport_dyadicMollifier n).comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (dyadicMollifier_contDiff n))
  let a := fun ξ : E => Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ (q / 2))
  have ha : a.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (q / 2))
  let p := SchwartzMap.smulLeftCLM ℂ a (𝓕 k)
  refine ⟨SchwartzMap.seminorm ℝ 0 0 p + 1, by positivity, fun ξ => ?_⟩
  have he : p ξ = a ξ * dyadicMollifierSymbol n ξ := by
    rw [SchwartzMap.smulLeftCLM_apply_apply ha, SchwartzMap.fourier_coe]
    rfl
  exact (congrArg norm he).symm.trans_le ((SchwartzMap.norm_le_seminorm ℝ p ξ).trans
    (le_add_of_nonneg_right zero_le_one))

private theorem smooth_fourier (q : ℝ) (n : ℕ) (u v : L²)
    (h : ∃ t : L², (⇑t) =ᵐ[volume] dyadicSmooth n u ∧ besselPotential E ℂ q (ι₂ t) = ι₂ v) :
    (𝓕 v : L²) =ᵐ[volume] fun ξ => Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ (q / 2)) *
      dyadicMollifierSymbol n ξ * (𝓕 u) ξ := by
  obtain ⟨t, ht, hv⟩ := h
  obtain ⟨r, hr, hR⟩ := (existsUnique_dyadicSmooth_fourier u n).exists
  have he : t = r := Lp.ext (ht.trans hr.symm)
  subst r
  filter_upwards [(Fractional.besselPotential_eq_lp_iff_ae_fourier q t v).mp hv, hR]
    with ξ hx hy
  rw [hx, hy, mul_assoc]

private theorem smooth_bound (q : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v u' v' : L²,
    (∃ t : L², (⇑t) =ᵐ[volume] dyadicSmooth n u ∧ besselPotential E ℂ q (ι₂ t) = ι₂ v) →
    (∃ t : L², (⇑t) =ᵐ[volume] dyadicSmooth n u' ∧ besselPotential E ℂ q (ι₂ t) = ι₂ v') →
    ‖v' - v‖ ≤ C * ‖u' - u‖ := by
  obtain ⟨C, hC, h⟩ := symbol_bound (d := d) q n
  refine ⟨C, hC, fun u v u' v' hv hv' => ?_⟩
  rw [← Lp.norm_fourier_eq (v' - v), ← Lp.norm_fourier_eq (u' - u)]
  change ‖Lp.fourierTransformₗᵢ E ℂ (v' - v)‖ ≤ C * ‖Lp.fourierTransformₗᵢ E ℂ (u' - u)‖
  rw [map_sub, map_sub]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (𝓕 v' : L²) (𝓕 v), Lp.coeFn_sub (𝓕 u' : L²) (𝓕 u),
    smooth_fourier q n u v hv, smooth_fourier q n u' v' hv'] with ξ h₁ h₂ h₃ h₄
  change ‖(𝓕 v' - 𝓕 v : L²) ξ‖ ≤ C * ‖(𝓕 u' - 𝓕 u : L²) ξ‖
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₄, h₃, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (h ξ) (norm_nonneg _)

private theorem compact_input (u : L²) (f : E → ℝ)
    (hu : ∀ᵐ x ∂volume, u x = Complex.ofReal (f x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : E → ℝ) (v : L²), HasCompactSupport g ∧ Continuous g ∧
      (∀ᵐ x ∂volume, v x = Complex.ofReal (g x)) ∧ ‖v - u‖ ≤ ε := by
  have hf : MemLp f 2 volume :=
    MemLp.ae_eq (hu.mono fun x hx => by
      change Complex.re (u x) = f x
      rw [hx, Complex.ofReal_re]) (Complex.reCLM.comp_memLp u)
  obtain ⟨g, hc, hg, he⟩ := hf.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hε
  let φ : 𝓢(E, ℂ) := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  let v := φ.toLp 2 volume
  have hv : ∀ᵐ x ∂volume, v x = Complex.ofReal (g x) := φ.coeFn_toLp 2 volume
  refine ⟨g, v, hc, hg.continuous, hv, ?_⟩
  have heq : eLpNorm (⇑(u - v)) 2 volume = eLpNorm (f - g) 2 volume := by
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (hf.aestronglyMeasurable.sub hg.continuous.aestronglyMeasurable)
    filter_upwards [Lp.coeFn_sub u v, hu, hv] with x hx h₁ h₂
    rw [hx, Pi.sub_apply, h₁, h₂, ← Complex.ofReal_sub, Complex.norm_real]
    rfl
  rw [norm_sub_rev, Lp.norm_def, heq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hε.le)

private theorem compact_smoothing (q : ℝ) (n : ℕ) (g : E → ℝ) (v : L²)
    (hc : HasCompactSupport g) (hg : Continuous g)
    (hv : ∀ᵐ x ∂volume, v x = Complex.ofReal (g x)) :
    ∃ (f : Vec d → ℝ) (w : L²), HasCompactSupport f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
      Image q f w ∧ ∃ t : L², (⇑t) =ᵐ[volume] dyadicSmooth n v ∧
        besselPotential E ℂ q (ι₂ t) = ι₂ w := by
  let e : E ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let f := dyadicSmooth n g
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_dyadicSmooth_of_locallyIntegrable n hg.locallyIntegrable
  have hfc : HasCompactSupport f := (hasCompactSupport_dyadicMollifier n).convolution
    (ContinuousLinearMap.lsmul ℝ ℝ) hc
  let φ : 𝓢(E, ℂ) := (hfc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf)
  obtain ⟨w, hw⟩ := φ.memSobolev (s := q) (p := 2)
  let t := φ.toLp 2 volume
  have ht : besselPotential E ℂ q (ι₂ t) = ι₂ w := by
    change besselPotential E ℂ q (Lp.toTemperedDistribution (φ.toLp 2 volume)) = _
    rwa [Lp.toTemperedDistribution_toLp_eq]
  have hr : ∀ᵐ x ∂volume, t x = Complex.ofReal (f x) := φ.coeFn_toLp 2 volume
  refine ⟨f ∘ e.symm, w, hfc.comp_homeomorph e.symm.toHomeomorph, hf.comp e.symm.contDiff,
    ⟨t, ?_, ht⟩, t, ?_, ht⟩
  · filter_upwards [hr] with x hx
    change t x = Complex.ofReal (f (e.symm (e x)))
    rw [e.symm_apply_apply, hx]
  · filter_upwards [hr] with x hx
    rw [hx, show f = dyadicSmooth n g from rfl, ← domain_ofReal_dyadic_smooth]
    exact (congrFun (convolution_congr _ EventuallyEq.rfl hv) x).symm

/-- A real Bessel test of any order can be approximated in that order
by smooth compact real functions on the whole space. -/
theorem density {f : Vec d → ℝ} {q N : ℝ} (hf : HasSobolevNormLE q f N) :
    ∃ (F : ℕ → Vec d → ℝ) (err : ℕ → ℝ), Tendsto err atTop (𝓝 0) ∧
      ∀ n, ContDiff ℝ (⊤ : ℕ∞) (F n) ∧ HasCompactSupport (F n) ∧
        HasSobolevNormLE q (fun x => F n x - f x) (err n) := by
  obtain ⟨u, v, hu, hv, _⟩ := hf
  obtain ⟨S, V, hS, hV, hlim⟩ := domain_exists_mollify_tendsto_bessel q u v hv
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have step (n : ℕ) : ∃ F : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      HasSobolevNormLE q (fun x => F x - f x) (ε n + ‖V n - v‖) := by
    obtain ⟨C, hC, h⟩ := smooth_bound (d := d) q n
    obtain ⟨g, w, hc, hg, hw, hwu⟩ := compact_input u (fun x => f (WithLp.ofLp x)) hu
      (show 0 < ε n / C by unfold ε; positivity)
    obtain ⟨F, W, hFc, hF, hW, hW'⟩ := compact_smoothing q n g w hc hg hw
    have h₁ := h u (V n) w W ⟨S n, hS n, hV n⟩ hW'
    have h₂ : ‖W - V n‖ ≤ ε n := h₁.trans (by
      rw [mul_comm]
      exact (le_div_iff₀ hC).mp hwu)
    have h₃ : ‖W - v‖ ≤ ε n + ‖V n - v‖ :=
      (norm_sub_le_norm_sub_add_norm_sub W (V n) v).trans (add_le_add h₂ le_rfl)
    obtain ⟨t, ht, ht'⟩ := hW.sub (show Image q f v from ⟨u, hu, hv⟩)
    exact ⟨F, hF, hFc, t, W - v, ht, ht', h₃⟩
  choose F hF using step
  refine ⟨F, fun n => ε n + ‖V n - v‖, ?_, hF⟩
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [sub_self, norm_zero, add_zero] using
    he.add (hlim.sub (tendsto_const_nhds (x := v))).norm

end

end SpontaneousStochasticity.CurrentResults.Angular
