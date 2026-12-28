module

public import SpontaneousStochasticity.Grad.FluxDuality
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
import Homogenization.Sobolev.Foundations.H1Graph.Preliminaries
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # The common divergence-test event

A countable dense subset of the compactly supported test gradients suffices
on each cube, since the realized flux is locally square integrable.
-/

public section

namespace SpontaneousStochasticity.Grad

open Filter Homogenization MeasureTheory
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem gradient_kernel_memLp {U : Set (Vec d)} (φ : H1WeakTestFunction U) :
    MemLp (shellKernelGradient φ) 2 (volumeMeasureOn U) :=
  ((continuous_shellKernelGradient (φ.smooth.of_le (by simp))).memLp_of_hasCompactSupport
    (hasCompactSupport_shellKernelGradient φ.compactSupport)).restrict U

private noncomputable def testGradientLp {U : Set (Vec d)} (φ : H1WeakTestFunction U) :
    HilbertVectorL2 U :=
  (gradient_kernel_memLp φ).toLp (shellKernelGradient φ)

private theorem inner_flux_testGradientLp {U : Set (Vec d)} {f : Vec d → HilbertVec d}
    (hf : MemLp f 2 (volumeMeasureOn U)) (φ : H1WeakTestFunction U) :
    ⟪hf.toLp f, testGradientLp φ⟫_ℝ = ∫ x in U, ⟪f x, shellKernelGradient φ x⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, (gradient_kernel_memLp φ).coeFn_toLp] with x hx hy
  rw [hx, show (testGradientLp φ : Vec d → HilbertVec d) x = shellKernelGradient φ x from hy]

private theorem integral_flux_kernel_restrict {U : Set (Vec d)} (hU : MeasurableSet U)
    (f : Vec d → HilbertVec d) (φ : H1WeakTestFunction U) :
    (∫ x in U, ⟪f x, shellKernelGradient φ x⟫_ℝ) = ∫ x, ⟪f x, shellKernelGradient φ x⟫_ℝ := by
  rw [← integral_indicator hU]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ U
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx]
    have hzero : shellKernelGradient φ x = 0 := by
      unfold shellKernelGradient
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.support_subset h))]
      rfl
    change 0 = ⟪f x, shellKernelGradient φ x⟫_ℝ
    rw [hzero, inner_zero_right]

/-- On one full-measure event, all smooth compact tests in the specified
cube have zero pairing with the realized flux. -/
theorem ae_spatial_flux_tests_on_cube (hP : ShellLaw d gamma cstar P)
    {Φ : ShellSequence d → HilbertVec d} (hΦ : Measurable Φ) (hiΦ : Integrable Φ P.toMeasure)
    (htest : ∀ (g : ShellSequence d → ℝ), Measurable g → (∃ B : ℝ, ∀ ω, ‖g ω‖ ≤ B) →
       ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
         (∫ ω, ⟪Φ ω, shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure) = 0)
    (M : ℕ+)
    (hlocal : ∀ᵐ ω ∂P.toMeasure,
      MemLp (shellRealization Φ ω) 2 (volumeMeasureOn (triadicCube d M))) :
    ∀ᵐ ω ∂P.toMeasure, ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ triadicCube d M →
      (∫ x in (triadicCube d M : Set (Vec d)), ⟪shellRealization Φ ω x, shellKernelGradient ψ x⟫_ℝ) = 0 := by
  classical
  let U : Set (Vec d) := triadicCube d M
  have hU : MeasurableSet U := (triadicCube d M).isOpen.measurableSet
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let S : Set (HilbertVectorL2 U) := Set.range (testGradientLp (U := U))
  obtain ⟨D, hDS, hcount, hdense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  let : Countable D := hcount.to_subtype
  have hex (k : D) : ∃ φ : H1WeakTestFunction U, testGradientLp φ = k.1 := hDS k.2
  choose φ hφ using hex
  have hD : ∀ᵐ ω ∂P.toMeasure, ∀ k : D,
      (∫ x in U, ⟪shellRealization Φ ω x, shellKernelGradient (φ k) x⟫_ℝ) = 0 := by
    refine ae_all_iff.2 fun k => ?_
    have h := ae_spatial_flux_test_eq_zero hP hΦ hiΦ htest (φ k).smooth (φ k).compactSupport
    exact h.mono fun ω hω => (integral_flux_kernel_restrict hU (shellRealization Φ ω) (φ k)).trans hω
  filter_upwards [hlocal, hD] with ω hω hDω
  intro ψ hψ hc hs
  let p := hω.toLp (shellRealization Φ ω)
  have hclosed : IsClosed {v : HilbertVectorL2 U | ⟪p, v⟫_ℝ = 0} :=
    isClosed_eq (innerSL ℝ p).continuous continuous_const
  have hsub : D ⊆ {v : HilbertVectorL2 U | ⟪p, v⟫_ℝ = 0} := by
    intro k hk
    have hk' : testGradientLp (φ ⟨k, hk⟩) = k := hφ ⟨k, hk⟩
    change ⟪hω.toLp (shellRealization Φ ω), k⟫_ℝ = 0
    rw [← hk', inner_flux_testGradientLp]
    exact hDω ⟨k, hk⟩
  let test : H1WeakTestFunction U := ⟨ψ, hψ, hc, hs⟩
  have hpair := closure_minimal hsub hclosed (hdense (Set.mem_range_self test))
  change ⟪p, testGradientLp test⟫_ℝ = 0 at hpair
  exact (inner_flux_testGradientLp hω test).symm.trans hpair

/-- All the local divergence identities hold on the same full-measure
event along the triadic exhaustion. -/
theorem ae_shell_flux_divergence_free (hP : ShellLaw d gamma cstar P)
    {Φ : ShellSequence d → HilbertVec d} (hΦ : Measurable Φ) (hiΦ : Integrable Φ P.toMeasure)
    (htest : ∀ (g : ShellSequence d → ℝ), Measurable g → (∃ B : ℝ, ∀ ω, ‖g ω‖ ≤ B) →
       ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
         (∫ ω, ⟪Φ ω, shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure) = 0)
    (hlocal : ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+,
      MemLp (shellRealization Φ ω) 2 (volumeMeasureOn (triadicCube d M))) :
    ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+,
      ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ triadicCube d M →
        ∫ x in (triadicCube d M : Set (Vec d)),
          vecDot (shellRealization Φ ω x).toVec (fun i => fderiv ℝ ψ x (basisVec i)) = 0 := by
  refine ae_all_iff.2 fun M => ?_
  filter_upwards [ae_spatial_flux_tests_on_cube hP hΦ hiΦ htest M (hlocal.mono fun _ h => h M)]
    with ω hω
  intro ψ hψ hc hs
  simpa only [shellKernelGradient, HilbertVec.inner_def, HilbertVec.toVec_ofVec] using hω ψ hψ hc hs

end SpontaneousStochasticity.Grad
