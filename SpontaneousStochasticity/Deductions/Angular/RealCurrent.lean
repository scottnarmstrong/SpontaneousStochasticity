module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.Domain.Close.BesselTest
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Yaglom.Current.Pairing

/-! # Real Bessel representatives of localized currents -/

public section

namespace SpontaneousStochasticity.Deductions.Angular

open CurrentResults Domain Filter FourierTransform Homogenization Interfaces.Domain MeasureTheory
  TemperedDistribution TopologicalSpace Yaglom
open scoped Distributions ENNReal SchwartzMap

variable {d : ℕ} {G : Opens (Vec d)}

local notation "E" => EVec d
local notation "L²" => Lp ℂ 2 (volume : Measure E)
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

noncomputable section

/-- Bessel weighting of Schwartz tests uses the same symbol as the distributional weighting. -/
@[expose] def weightedTest (q : ℝ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun x : E =>
    Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (q / 2)))

theorem weightedTest_image (q : ℝ) (φ : 𝓢(E, ℂ)) :
    besselPotential E ℂ q (ι₂ (φ.toLp 2 volume)) =
      ι₂ ((weightedTest q φ).toLp 2 volume) :=
  domain_bessel_schwartz_toLp q φ

private theorem fourier_conj_neg (f : E → ℂ) (x : E) :
    (starRingEnd ℂ) (𝓕 f (-x)) = 𝓕 ((starRingEnd ℂ) ∘ f) x := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  simp only [Function.comp_apply, smul_eq_mul, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
  congr 2
  push_cast
  ring

private theorem weightedTest_real (q : ℝ) (φ : 𝓢(E, ℂ))
    (hφ : ∀ x, (starRingEnd ℂ) (φ x) = φ x) (x : E) :
    (starRingEnd ℂ) (weightedTest q φ x) = weightedTest q φ x := by
  let a := fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (q / 2))
  let ψ := SchwartzMap.smulLeftCLM ℂ a (𝓕 φ)
  have ha : a.HasTemperateGrowth := by fun_prop
  have hψ : (starRingEnd ℂ) ∘ (⇑ψ) = (⇑ψ) ∘ LinearIsometryEquiv.neg ℝ := by
    funext y
    change (starRingEnd ℂ) (ψ y) = ψ (-y)
    rw [SchwartzMap.smulLeftCLM_apply_apply ha, SchwartzMap.smulLeftCLM_apply_apply ha]
    simp only [a, smul_eq_mul, map_mul, Complex.conj_ofReal, norm_neg, SchwartzMap.fourier_coe]
    have h := fourier_conj_neg (⇑φ) (-y)
    rw [neg_neg, show (starRingEnd ℂ) ∘ (⇑φ) = (⇑φ) from funext hφ] at h
    rw [h]
  change (starRingEnd ℂ) ((𝓕⁻ ψ : 𝓢(E, ℂ)) x) = (𝓕⁻ ψ : 𝓢(E, ℂ)) x
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, fourier_conj_neg,
    hψ, Real.fourier_comp_linearIsometry]
  rfl

theorem weightedTest_cancel (q : ℝ) (φ : 𝓢(E, ℂ)) :
    weightedTest q (weightedTest (-q) φ) = φ := by
  unfold weightedTest
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  have he : (fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (q / 2))) *
      (fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (-q / 2))) = fun _ => 1 := by
    funext x
    rw [Pi.mul_apply, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show q / 2 + -q / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  rw [he, SchwartzMap.fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply]

private theorem localized_real_test {q : ℝ} {K : Vec d → Mat d} {u : Vec d → ℝ}
    {η : 𝓓(G, ℝ)} {J : Fin d → 𝓢'(E, ℂ)} (hJ : isLocalizedDomainFlux q K u η J)
    (i : Fin d) (φ : 𝓢(E, ℂ)) (hφ : ∀ x, (starRingEnd ℂ) (φ x) = φ x) :
    (J i φ).im = 0 := by
  classical
  obtain ⟨ζ, hζ⟩ := domain_exists_supported_cutoff G η.hasCompactSupport η.tsupport_subset
  let ψ (x : Vec d) (j : Fin d) := if j = i then η x * (φ (WithLp.toLp 2 x)).re else 0
  have he : (fun x j => if j = i then Complex.ofReal (η (WithLp.ofLp x)) * φ x else 0) =
      fun x j => Complex.ofReal (ψ (WithLp.ofLp x) j) := by
    funext x j
    by_cases hj : j = i
    · simp only [ψ, hj, ite_true, WithLp.toLp_ofLp, Complex.ofReal_mul]
      rw [Complex.conj_eq_iff_re.mp (hφ x)]
    · simp [ψ, hj]
  have hp := hJ.2 ζ hζ i φ
  rw [he] at hp
  have hr := current_pairing_ofReal_re (show domainFluxPairing q K u (⇑ζ) _ (J i φ) from hp)
  simpa only [Complex.ofReal_im] using (congrArg Complex.im hr).symm

/-- The order-$-q$ Bessel representatives supplied by the graph current are real. -/
theorem localized_represents {q : ℝ} {K : Vec d → Mat d} {u : Vec d → ℝ}
    {η : 𝓓(G, ℝ)} {J : Fin d → 𝓢'(E, ℂ)} (hJ : isLocalizedDomainFlux q K u η J) :
    ∃ a : CurrentImage d, RepresentsCurrent (1 - q) J a := by
  choose a ha using hJ.1
  refine ⟨a, fun i => ⟨?_, ?_⟩⟩
  · rw [show 1 - q - 1 = -q by ring]
    exact ha i
  · apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Complex.imCLM.comp_memLp (a i)).locallyIntegrable (by norm_num))
    intro f hf hc
    let φ := (hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
    let ψ := weightedTest (-q) φ
    have hψ := weightedTest_real (-q) φ (fun x => Complex.conj_ofReal (f x))
    have hr := localized_real_test hJ i ψ hψ
    let c := Complex.conjCLE.toContinuousLinearMap.compLp (a i)
    have hcc : Complex.conjCLE.toContinuousLinearMap.compLp c = a i := by
      apply Lp.ext
      filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (a i),
        Complex.conjCLE.toContinuousLinearMap.coeFn_compLp c] with x hx hy
      change c x = (starRingEnd ℂ) (a i x) at hx
      rw [hy, show Complex.conjCLE.toContinuousLinearMap (c x) = (starRingEnd ℂ) (c x) from rfl,
        hx, Complex.conj_conj]
    have hj : J i = besselPotential E ℂ q (Lp.toTemperedDistribution (a i)) :=
      ((besselPotential_neg_apply_eq_iff q _ _).mp (ha i)).symm
    rw [hj, ← hcc, domain_bessel_conj_lp_eval, show (SchwartzMap.fourierMultiplierCLM ℂ
        (fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (q / 2)))) ψ = φ from
        weightedTest_cancel q φ] at hr
    have hInt := L2.integrable_inner (𝕜 := ℂ) c (φ.toLp 2 volume)
    rw [L2.inner_def] at hr
    change Complex.imCLM (∫ x, inner ℂ (c x) ((φ.toLp 2 volume) x)) = 0 at hr
    rw [← Complex.imCLM.integral_comp_comm hInt] at hr
    refine (integral_congr_ae ?_).trans hr
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (a i),
      φ.coeFn_toLp 2 volume] with x hx hy
    change c x = (starRingEnd ℂ) (a i x) at hx
    change f x * (a i x).im = (inner ℂ (c x) ((φ.toLp 2 volume) x)).im
    rw [RCLike.inner_apply, hx, Complex.conj_conj, hy]
    simp [show φ x = Complex.ofReal (f x) from rfl, Complex.mul_im]

end

end SpontaneousStochasticity.Deductions.Angular
