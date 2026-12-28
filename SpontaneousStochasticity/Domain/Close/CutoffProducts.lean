module

public import Homogenization.Sobolev.L2Ambient
public import Homogenization.Sobolev.WeakDerivatives
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import SpontaneousStochasticity.Domain.CutoffL2

/-! # The scalar and vector cutoff products in the local energy limit -/

public section

namespace SpontaneousStochasticity.Domain

open Algsuperdiff.Section4.Provider.ExcessDecay (zeroExtend)
open CurrentOperatorLimit Filter Function Homogenization MeasureTheory Set TopologicalSpace
open scoped ComplexInnerProductSpace Distributions ENNReal Topology

variable {d : ℕ}

/-- Pairing two strongly convergent potentials against a compact smooth
cutoff converges to the corresponding localized L² pairing. -/
theorem domain_cutoff_product_tendsto {G : Opens (Vec d)} (χ : 𝓓(G, ℝ))
    {u g : ℕ → ScalarL2 (G : Set (Vec d))} {u₀ g₀ : ScalarL2 (G : Set (Vec d))}
    (hu : Tendsto u atTop (𝓝 u₀)) (hg : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n => ∫ x in (G : Set (Vec d)), χ x * u n x * g n x) atTop
      (𝓝 (∫ x in (G : Set (Vec d)), χ x * u₀ x * g₀ x)) := by
  obtain ⟨C, hC⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.continuous
  obtain ⟨T, _, hT⟩ := domain_cutoff_l2 G.isOpen.measurableSet (⇑χ) χ.continuous
    (subset_closure.trans χ.tsupport_subset) (max C 0) (le_max_right ..)
    (fun x => (hC x).trans (le_max_left ..))
  let H := oplimitZeroExtendL2 G.isOpen.measurableSet
  have hH := (isometry_oplimitZeroExtendL2 G.isOpen.measurableSet).continuous
  have he (v w : ScalarL2 (G : Set (Vec d))) :
      ⟪T v, H w⟫ = Complex.ofReal (∫ x in (G : Set (Vec d)), χ x * v x * w x) := by
    let e : (EuclideanSpace ℝ (Fin d)) ≃ᵐ Vec d := (MeasurableEquiv.toLp 2 (Vec d)).symm
    have hm : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
    let F (x : Vec d) := χ x * v x * w x
    have hF (x : Vec d) (hx : x ∉ (G : Set (Vec d))) : F x = 0 := by
      have hχ : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun H => hx (χ.tsupport_subset H))
      simp only [F, hχ, zero_mul]
    rw [L2.inner_def]
    calc
      _ = ∫ x : (EuclideanSpace ℝ (Fin d)), Complex.ofReal (F (e x)) := by
        apply integral_congr_ae
        filter_upwards [hT v, oplimitZeroExtendL2_ae G.isOpen.measurableSet w] with x hx hy
        change ⟪T v x, H w x⟫ = _
        rw [hx, show H w x = _ from hy, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
        apply congrArg Complex.ofReal
        change (zeroExtend (G : Set (Vec d)) (⇑w) (e x)) * (χ (e x) * v (e x)) = F (e x)
        by_cases h : e x ∈ (G : Set (Vec d))
        · rw [zeroExtend, indicator_of_mem h, mul_comm]
        · rw [zeroExtend, indicator_of_notMem h, zero_mul, hF _ h]
      _ = ∫ x : Vec d, Complex.ofReal (F x) := hm.integral_comp e.measurableEmbedding
        (fun x => Complex.ofReal (F x))
      _ = _ := by rw [integral_complex_ofReal, ← setIntegral_eq_integral_of_forall_compl_eq_zero hF]
  have h : Tendsto (fun n => ⟪T (u n), H (g n)⟫) atTop (𝓝 ⟪T u₀, H g₀⟫) :=
    ((T.continuous.tendsto u₀).comp hu).inner ((hH.tendsto g₀).comp hg)
  have hr := (Complex.continuous_re.tendsto _).comp h
  change Tendsto (fun n => (⟪T (u n), H (g n)⟫ : ℂ).re) atTop _ at hr
  simpa only [he, Complex.ofReal_re] using hr

/-- The molecular cross test consists of a potential multiplied by a bounded
gradient, and its vector L² norm is bounded uniformly in the potential. -/
theorem domain_cutoff_molecular_test {G : Opens (Vec d)} (χ : 𝓓(G, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ScalarL2 (G : Set (Vec d)),
      let ψ (x : Vec d) (i : Fin d) := v x * fderiv ℝ (⇑χ) x (basisVec i)
      ∃ hψ : MemVectorL2 (G : Set (Vec d)) ψ,
        ‖toHilbertVectorL2OfVecField hψ‖ ≤ C * ‖v‖ := by
  let D (x : Vec d) : (EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 (fun i => fderiv ℝ (⇑χ) x (basisVec i))
  have hDS : ContDiff ℝ (⊤ : ℕ∞) D :=
    contDiff_piLp' 2 (fun i => (χ.contDiff.fderiv_right (by simp)).clm_apply
      (contDiff_const (c := basisVec i)))
  have hD : Continuous D := hDS.continuous
  have hDc : HasCompactSupport D := by
    apply χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport (f := D))
    apply closure_minimal _ (isClosed_tsupport (⇑χ))
    intro x hx
    by_contra hn
    exact (notMem_support.mpr (by simp [D, Pi.zero_def, fderiv_of_notMem_tsupport ℝ hn])) hx
  obtain ⟨M, hM⟩ := hDc.exists_bound_of_continuous hD
  let C := max M 0
  refine ⟨C, le_max_right .., fun v => ?_⟩
  let H (x : Vec d) : (EuclideanSpace ℝ (Fin d)) := v x • D x
  have hH : MemLp H 2 (volume.restrict (G : Set (Vec d))) := by
    apply MemLp.of_le_mul (c := C) (Lp.memLp v)
      ((Lp.aestronglyMeasurable v).smul hD.aestronglyMeasurable)
    filter_upwards with x
    change ‖v x • D x‖ ≤ C * ‖v x‖
    rw [norm_smul, mul_comm C]
    exact mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left ..)) (norm_nonneg _)
  let ψ (x : Vec d) (i : Fin d) := v x * fderiv ℝ (⇑χ) x (basisVec i)
  have hψ : MemVectorL2 (G : Set (Vec d)) ψ :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' hH
  refine ⟨hψ, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [coeFn_toHilbertVectorL2OfVecField hψ] with x hx
  change (toHilbertVectorL2OfVecField hψ) x = H x at hx
  rw [hx, show H x = v x • D x from rfl, norm_smul, mul_comm C]
  exact mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left ..)) (norm_nonneg _)

end SpontaneousStochasticity.Domain
