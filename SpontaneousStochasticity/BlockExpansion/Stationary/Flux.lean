module

public import SpontaneousStochasticity.BlockExpansion.FluxTest.Interface
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Grad.FluxDuality
import SpontaneousStochasticity.LimitSelection.Compactness
import Homogenization.Sobolev.PotentialSolenoidalL2

/-! # Spatial and stationary tests of the skew flux -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Stationary

open MeasureTheory Homogenization Grad Filter
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ cstar ρ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {κ : ShellSequence d → Vec d → Mat d} {ν : ℝ} {e : Vec d} {F : ShellGradientL2 P}

/-- The full flux of a square-integrable affine gradient is integrable. -/
theorem flux_integrable (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (e : Vec d) (F : ShellGradientL2 P) :
    Integrable (shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)) P.toMeasure := by
  have hG : MemLp (fun ω => HilbertVec.ofVec e + F ω) 2 P.toMeasure :=
    (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using
    memLp_shellSkewFlux hκ ν hG (q := 1) le_rfl one_lt_two

/-- The stationary equation implies the zero-trace Sobolev test identity
on every cube of the exhaustion on a single full-measure event. -/
theorem solenoidal_of_stationary (hP : ShellLaw d γ cstar P)
    (hκ : Blocks.IsStationarySkewField P κ ρ)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F) :
    SolenoidalRealization P (shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)) := by
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  have hm : StronglyMeasurable G := stronglyMeasurable_const.add (Lp.stronglyMeasurable F)
  have hi : MemLp G 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  filter_upwards [ae_memLp_two_shellSkewFlux hP hκ ν hm.measurable hi,
    ae_stationary_gradient_flux_divergence_free hP hκ ν e F hF] with ω hl hd
  intro N
  let : IsFiniteMeasure (volumeMeasureOn (triadicCube d N)) := by
    apply isFiniteMeasure_restrict.mpr
    change volume (openCube (0 : Vec d) ((3 : ℝ) ^ N.val)) ≠ ∞
    rw [Classical.volume_openCube_side _ (by positivity)]
    exact ENNReal.ofReal_ne_top
  have hL : MemVectorL2 (triadicCube d N)
      (fun x => (shellRealization (shellSkewFlux ν κ G) ω x).toVec) :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (hl N)
  exact ⟨hL, IsSolenoidalOn.of_test_of_contDiff_of_memVectorL2 hL (triadicCube d N).isOpen (hd N)⟩

private theorem spatial_test {f : Vec d → HilbertVec d}
    (hf : ∀ N : ℕ+, IsSolenoidalOn (triadicCube d N) (fun x => (f x).toVec))
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    (∫ x, ⟪f x, shellKernelGradient ψ x⟫_ℝ) = 0 := by
  obtain ⟨N, hN⟩ := (LimitSelection.eventually_subset_selectionCube hc).exists
  have h := (hf N).test_of_contDiff (triadicCube d N).isOpen hψ hc hN
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (triadicCube d N : Set (Vec d)))]
  · simpa only [HilbertVec.inner_def, shellKernelGradient, HilbertVec.toVec_ofVec] using h
  · intro x hx
    have hz : shellKernelGradient ψ x = 0 := by
      unfold shellKernelGradient
      rw [fderiv_of_notMem_tsupport ℝ (fun hy => hx (hN hy))]
      rfl
    rw [hz, inner_zero_right]

/-- Reflection moves the derivative in the stationary adjoint formula
to the gradient of a compactly supported spatial test. -/
private theorem reflected_test {f : Vec d → HilbertVec d}
    (hf : ∀ N : ℕ+, IsSolenoidalOn (triadicCube d N) (fun x => (f x).toVec))
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    (∫ y, ⟪f (-y), shellKernelGradient ψ y⟫_ℝ) = 0 := by
  let φ : Vec d → ℝ := ψ ∘ Neg.neg
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hψ.comp (contDiff_id.neg : ContDiff ℝ (⊤ : ℕ∞) (Neg.neg : Vec d → Vec d))
  have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.neg (Vec d))
  have he (x : Vec d) : shellKernelGradient φ x = -shellKernelGradient ψ (-x) := by
    have hd := ((hψ.differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := -x)).comp x (hasFDerivAt_id x).neg
    apply HilbertVec.ext
    intro i
    change fderiv ℝ φ x (basisVec i) = -(fderiv ℝ ψ (-x) (basisVec i))
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg]
  have h := spatial_test (f := f) hf hφ hφc
  rw [← (Measure.measurePreserving_neg (volume : Measure (Vec d))).integral_comp
    measurableEmbedding_neg (fun x => ⟪f x, shellKernelGradient φ x⟫_ℝ)] at h
  simpa only [he, neg_neg, inner_neg_right, integral_neg, neg_eq_zero] using h

/-- Conversely, divergence freedom of the realized flux implies the
stationary equation against every bounded smoothed observable. -/
theorem stationary_of_solenoidal (hP : ShellLaw d γ cstar P)
    (hκ : Blocks.IsStationarySkewField P κ ρ)
    (hF : F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (hJ : SolenoidalRealization P (shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω))) :
    IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F := by
  refine ⟨hF, ?_⟩
  intro g hg ⟨B, hB⟩ ψ hψ hc
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  let J := shellSkewFlux ν κ G
  have hm : StronglyMeasurable G := stronglyMeasurable_const.add (Lp.stronglyMeasurable F)
  have hj : Measurable J :=
    (stronglyMeasurable_shellSkewFlux (m := ⟨MeasurableSpace.pi, le_rfl⟩) ν
      (stronglyMeasurable_shellSkewOperator hκ) hm).measurable
  calc
    _ = ∫ ω, ⟪J ω, shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure := by
      apply integral_congr_ae
      refine Eventually.of_forall fun ω => ?_
      dsimp only [J]
      rw [HilbertVec.inner_def, shellSkewFlux_toVec]
      rfl
    _ = 0 := by
      rw [integral_inner_shellSmoothedGradient hP hj (flux_integrable hκ ν e F)
        hg hB (hψ.of_le (by simp)) hc, neg_eq_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [hJ] with ω hω
      exact mul_eq_zero_of_right _ (reflected_test (f := shellRealization J ω)
        (fun N => (hω N).2) hψ hc)

private theorem solenoidal_congr (hP : ShellLaw d γ cstar P)
    {J J' : ShellSequence d → HilbertVec d} (he : J =ᵐ[P.toMeasure] J')
    (hJ : SolenoidalRealization P J) : SolenoidalRealization P J' := by
  filter_upwards [hJ, ae_ae_shellRealization_congr hP he] with ω hω h
  intro N
  have hh : (fun x => (shellRealization J ω x).toVec) =ᵐ[volumeMeasureOn (triadicCube d N)]
      (fun x => (shellRealization J' ω x).toVec) :=
    ae_restrict_of_ae (h.mono fun _ hx => congrArg HilbertVec.toVec hx)
  refine ⟨(hω N).1.ae_eq hh, ?_⟩
  intro φ
  refine Eq.trans (integral_congr_ae ?_) ((hω N).2 φ)
  exact hh.symm.mono fun x hx => congrArg (fun v => vecDot v (φ.toH1Function.grad x)) hx

private theorem solenoidal_add {J J' : ShellSequence d → HilbertVec d}
    (hJ : SolenoidalRealization P J) (hJ' : SolenoidalRealization P J') :
    SolenoidalRealization P (J + J') := by
  filter_upwards [hJ, hJ'] with ω h h'
  intro N
  exact ⟨(h N).1.add (h' N).1,
    isSolenoidalOn_add_of_memVectorL2 (h N).1 (h' N).1 (h N).2 (h' N).2⟩

private theorem solenoidal_smul {J : ShellSequence d → HilbertVec d}
    (c : ℝ) (hJ : SolenoidalRealization P J) :
    SolenoidalRealization P (c • J) := by
  filter_upwards [hJ] with ω h
  intro N
  exact ⟨(h N).1.const_smul c, isSolenoidalOn_smul (h N).2 c⟩

end SpontaneousStochasticity.BlockExpansion.Stationary
