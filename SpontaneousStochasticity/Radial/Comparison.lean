module

public import SpontaneousStochasticity.Radial.Centered
public import SpontaneousStochasticity.Radial.CutoffData
public import SpontaneousStochasticity.Radial.PhysicalComparison
public import SpontaneousStochasticity.Radial.ReadoutTransport
public import SpontaneousStochasticity.Radial.PhysicalLaplace
public import SpontaneousStochasticity.Tiling.CubeCoordinates

/-! # The radial comparison for the signed cutoff fields

The finite cutoffs are taken from the same regular shell sample as
`anchoredStream`. The identity with the unanchored signed cutoffs is
`radial_cutoff_coeffs_translate`; the gauge limit is
`Gauge.recenteredCutoff_tendstoLocallyUniformly`. The physical domains are
`openCube` at all integer scales, with the positive centered scales also
represented by `triadicCube` through `Tiling.tiling_cubeDomain_origin_eq_triadicCube`.
-/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory FractionalNecas
open Algsuperdiff.Section4.Support Algsuperdiff.Section3 Cutoff
open SpontaneousStochasticity.Gauge SpontaneousStochasticity.CoarseObservables
open SpontaneousStochasticity.ZeroTraceNegativeNorm
open scoped ENNReal Convolution

/-- Lemma 4.12: comparison with a radial average, on every cube and for both signs. -/
theorem exists_radial_cutoff_comparison (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ) (hnn : ∀ x, 0 ≤ ζ x)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hsupp : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {gamma cstar : ℝ}
      (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
      (ν : {s : ℝ // 0 < s}) (negative : Bool) (m k : ℤ) (z : Vec d),
      let j' := if negative then negateOmegaReg j else j
      let a := coefficientCutoffCoeffOn (cutoffABKModel P hP ν) m
        (cutoffSampleOfOmegaReg hgamma.1 (translateOmegaReg z j')) (originCube d k)
      let A : CoeffField d := (coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hgamma.1 j')).toFun
      let σ := (effectiveDiffusivity P hP m ν : ℝ)
      let r := (3 : ℝ) ^ k
      let Q := openCube z r
      ∀ (g : Vec d → Vec d),
      MemLp (fun x => HilbertVec.ofVec (g x)) 2 (necasCubeMeasure z r) →
      MemLp (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g) 2
        ((necasCubeMeasure z r).prod (volume.restrict Q)) →
      ∀ w v : H1Function Q,
      IsDivFormWeakSolutionOn A Q w g →
      IsDivFormWeakSolutionOn (fun _ => scalarMatrix σ) Q v g →
      (∃ u : H10Function Q, u.toH1Function.toFun =ᵐ[volumeMeasureOn Q] fun x => w.toFun x - v.toFun x) →
      let b := radialPhysicalBudget z k a ν.1 σ w g
      (ENNReal.ofReal r)⁻¹ * eLpNorm (fun x => w.toFun x - v.toFun x) 2 (necasCubeMeasure z r) ≤ C * b ∧
      (k = m + 1 →
        let F := fun x => HilbertVec.ofVec (matVecMul (A x - scalarMatrix σ) (w.grad x))
        (ENNReal.ofReal σ)⁻¹ * ‖(radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          Q.indicator F) z‖ₑ ≤ C * b) ∧
      (k = m + 3 →
        let rV := (3 : ℝ) ^ (m + 2)
        let V := openCube z rV
        let M := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator w.toFun
        (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ *
          eLpNorm (fun x => w.toFun x - M x) 2 (necasCubeMeasure z rV) ≤ C * b ∧
        (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ *
          eLpNorm (fun x => w.toFun x - volumeAverage V w.toFun) 2 (necasCubeMeasure z rV) ≤
            C * (eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i))) 2
              (necasCubeMeasure z rV) + b)) := by
  let : NeZero d := ⟨by omega⟩
  have hzero (x : Vec d) (hx : (1 / 2 : ℝ) ≤ euclideanNorm x) : ζ x = 0 := by
    by_contra h
    exact (not_lt_of_ge hx) (hsupp (subset_tsupport ζ h))
  obtain ⟨C, hC, hcenter⟩ := exists_radial_comparison_centered d hd ζ hζ hcs hnn hrad hzero hmass
  refine ⟨C, hC, ?_⟩
  intro gamma cstar P hP hgamma j ν negative m k z j' a A σ r Q g hg hgs w v hw hv htr b
  let S := originCube d k
  let hQ := openCube_eq_translateSet_originCube z k
  let w₀ := (w.castDomain hQ).untranslate z
  let v₀ := (v.castDomain hQ).untranslate z
  let g₀ := fun x => g (x + z)
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hA (x : Vec d) : a.toCoeffField x = A (x + z) := by
    change (coefficientCutoffCoeffOn (cutoffABKModel P hP ν) m
      (cutoffSampleOfOmegaReg hgamma.1 (translateOmegaReg z j')) S).toCoeffField x = _
    rw [coefficientCutoffCoeffOn_toCoeffField, coefficientCutoff_apply, cutoff_translate_omegaReg]
    rfl
  have hsym : ∀ᵐ x ∂normalizedCubeMeasure S, symmPart (a.toCoeffField x) = scalarMatrix ν.1 :=
    Filter.Eventually.of_forall fun x => by
      rw [hA]
      exact symmPart_coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hgamma.1 j') (x + z)
  have hw₀ : IsForcedEquation S a w₀ g₀ := by
    have h := radial_untranslate_weak z k A w g hw
    simpa only [IsDivFormWeakSolutionOn, IsForcedEquation, hA] using h
  have hv₀ : IsScalarForcedEquation S σ v₀ g₀ := by
    have he := radial_untranslate_weak z k (fun _ => scalarMatrix σ) v g hv
    exact he
  have htr₀ : HasH10Difference S w₀ v₀ := radial_untranslate_sameTrace z k w v htr
  have hg₀ := radial_physical_load_centered z k ⟨3 / 8, by norm_num, by norm_num⟩ hg hgs
  have hb : radialComparisonBudget k a ν.1 σ w₀ g₀ = b := radial_budget_centered_eq z k a ν.1 σ w g hgs
  have ⟨hbasic, hflux, hosc⟩ := hcenter m k a ν.1 σ ν.2 hσ hsym g₀ hg₀ w₀ v₀ hw₀ hv₀ htr₀
  rw [hb] at hbasic hflux hosc
  refine ⟨?_, ?_, ?_⟩
  · simp only [w₀, v₀, H1Function.untranslate_toFun, H1Function.toFun_castDomain] at hbasic
    rw [radial_translate_l2 z k (fun x => w.toFun x - v.toFun x)] at hbasic
    exact hbasic
  · intro hk F
    have he := radial_translate_flux_readout z m k ζ hζ.continuous hcs σ a A hA w
    dsimp only at he
    rw [show (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator F) z = _ from he]
    exact hflux hk
  · intro hk rV V M
    have ⟨ho, hm⟩ := hosc hk
    have ⟨he, hemean, hegrad⟩ := radial_translate_oscillation_readout z m k ζ w
    constructor
    · exact (by rw [← he]; exact ho)
    · exact (by rw [← hemean, ← hegrad]; exact hm)

end SpontaneousStochasticity.Radial
