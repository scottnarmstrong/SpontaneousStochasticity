module

public import SpontaneousStochasticity.EuclideanProjection.FourierTests
public import Homogenization.Sobolev.WeakDerivatives
import SpontaneousStochasticity.EuclideanProjection.CutoffTests
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Real compact tests for explicitly represented Fourier data

This bridge accepts a complex L² class given by its real spatial
representative, so it applies to the Fourier data constructed from
the window integrals.
-/

public section

namespace SpontaneousStochasticity.Riesz

open Homogenization MeasureTheory EuclideanProjection Filter
open scoped ENNReal FourierTransform LineDeriv SchwartzMap Topology

variable {d : ℕ} {ι : Type*} [Fintype ι]

private theorem realSchwartz_pairing_eq_zero
    (g : ι → Vec d → ℝ) (hg : ∀ i, MemLp (g i) 2 volume) (k : ι → Fin d)
    (htest : ∀ (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∑ i, ∫ x, g i x * fderiv ℝ φ x (basisVec (k i)) = 0)
    (φ : 𝓢(Vec d, ℝ)) :
    ∑ i, ∫ x, g i x * (∂_{basisVec (k i)} φ) x = 0 := by
  obtain ⟨ψ, hs, hc, hlim⟩ := exists_compact_projectionTests volume (φ.smooth ⊤)
    (φ.memLp 2 volume)
  have ht := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    hlim (basisVec (k i)) (g i) (hg i) (by
      simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using
        (∂_{basisVec (k i)} φ).memLp 2 volume)
  simp_rw [← SchwartzMap.lineDerivOp_apply_eq_fderiv] at ht
  have hz : Tendsto (fun n => ∑ i, ∫ x, g i x * fderiv ℝ (ψ n) x (basisVec (k i)))
      atTop (𝓝 0) := tendsto_const_nhds.congr' (.of_forall fun n => (htest _ (hs n) (hc n)).symm)
  exact tendsto_nhds_unique ht hz

private theorem complexSchwartz_pairing_eq_zero
    (g : ι → Vec d → ℝ) (hg : ∀ i, MemLp (g i) 2 volume) (k : ι → Fin d)
    (htest : ∀ (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∑ i, ∫ x, g i x * fderiv ℝ φ x (basisVec (k i)) = 0)
    (φ : 𝓢(Vec d, ℂ)) :
    ∑ i, ∫ x, (∂_{basisVec (k i)} φ) x * (g i x : ℂ) = 0 := by
  have hp (L : ℂ →L[ℝ] ℝ) (hL : ∀ (a : ℝ) (z : ℂ), L (z * a) = a * L z) :
      L (∑ i, ∫ x, (∂_{basisVec (k i)} φ) x * (g i x : ℂ)) = 0 := by
    have he (i : ι) (x : Vec d) :
        (∂_{basisVec (k i)} (φ.postcompCLM L)) x = L ((∂_{basisVec (k i)} φ) x) := by
      simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact congrArg (fun D : Vec d →L[ℝ] ℝ => D (basisVec (k i)))
        ((L.hasFDerivAt.comp x (φ.differentiable x).hasFDerivAt).fderiv)
    have hI (i : ι) : Integrable (fun x => (∂_{basisVec (k i)} φ) x * (g i x : ℂ)) :=
      ((∂_{basisVec (k i)} φ).memLp 2 volume).integrable_mul
        (Complex.ofRealCLM.comp_memLp' (hg i))
    rw [map_sum]
    simp_rw [← L.integral_comp_comm (hI _), hL, ← he]
    exact realSchwartz_pairing_eq_zero g hg k htest _
  exact Complex.ext (hp Complex.reCLM (fun a z => by simp [Complex.mul_re, mul_comm z.re a]))
    (hp Complex.imCLM (fun a z => by simp [Complex.mul_im, mul_comm z.im a]))

/-- The frequency equation associated with a real compact-test identity
holds on complex L² classes with the supplied spatial representatives. -/
theorem ae_frequency_identity_of_real_compact_tests
    (g : ι → Vec d → ℝ) (hg : ∀ i, MemLp (g i) 2 volume)
    (F : ι → ProjectionComplexL2 d)
    (hF : ∀ i, (⇑(F i)) =ᵐ[volume] fun x => (g i x.ofLp : ℂ)) (k : ι → Fin d)
    (htest : ∀ (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∑ i, ∫ x, g i x * fderiv ℝ φ x (basisVec (k i)) = 0) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∑ i, x (k i) • (𝓕 (F i)) x = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let t : Vec d ≃L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have ht : MeasurePreserving t volume volume := PiLp.volume_preserving_toLp (Fin d)
  let v : ι → E := fun i => t (basisVec (k i))
  have he (x : E) (i : ι) : inner ℝ x (v i) = x (k i) := by
    change inner ℝ x (EuclideanSpace.single (k i) 1) = _
    simpa only [RCLike.conj_to_real, one_mul] using
      EuclideanSpace.inner_single_right (k i) (1 : ℝ) x
  have hpair (φ : 𝓢(E, ℂ)) : ∑ i, ∫ x, (∂_{v i} φ) x * F i x = 0 := by
    let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ t φ
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (complexSchwartz_pairing_eq_zero g hg k htest ψ)
    have hcomp (x : Vec d) : (∂_{basisVec (k i)} ψ) x = (∂_{v i} φ) (t x) := by
      rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
      rfl
    rw [← ht.integral_comp t.toHomeomorph.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [ht.quasiMeasurePreserving.ae_eq_comp (hF i)] with x hx
    change F i (t x) = (g i x : ℂ) at hx
    rw [hcomp, hx]
  simpa only [he] using ae_sum_inner_smul_fourier_eq_zero F v hpair

end SpontaneousStochasticity.Riesz
