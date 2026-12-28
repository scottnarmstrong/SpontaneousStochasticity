module

import SpontaneousStochasticity.BlockExpansion.FluxTest.Sobolev
public import SpontaneousStochasticity.BlockExpansion.FluxTest.Interface
import SpontaneousStochasticity.BlockExpansion.FluxTest.Joint
import SpontaneousStochasticity.Flux.LocalFields
import SpontaneousStochasticity.Flux.Rescaling
import SpontaneousStochasticity.Trace.Density
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation

/-! # Stationarity under rescaling and bounded approximating primitives -/

public section

namespace SpontaneousStochasticity.BlockExpansion.FluxTest

open MeasureTheory Homogenization Filter Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace Topology Pointwise NNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

local notation "Q" => openCube (0 : Vec d) 1
local notation "ν₀" => volumeMeasureOn (openCube (0 : Vec d) 1)
local instance : IsProbabilityMeasure ν₀ := unit_prob

@[expose] noncomputable def shiftR (R : ℝ) (t : ShellSequence d × Vec d) :=
  ShellField.translateSequence (R • t.2) t.1

theorem preserves (hP : ShellLaw d γ cstar P) (R : ℝ) :
    MeasurePreserving (shiftR R) (P.toMeasure.prod ν₀) P.toMeasure := by
  have hm : Measurable (shiftR (d := d) R) :=
    (measurable_shellRealization measurable_id).comp
      (measurable_fst.prodMk ((continuous_const_smul R : Continuous (fun x : Vec d => R • x)).measurable.comp measurable_snd))
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs)]
  have he (x : Vec d) :
      P.toMeasure ((fun ω : ShellSequence d => (ω, x)) ⁻¹' (shiftR R ⁻¹' s)) = P.toMeasure s :=
    (Ergodic.shellLaw_measurePreserving_translate hP (R • x)).measure_preimage hs.nullMeasurableSet
  simp_rw [he]
  simp

theorem scaled_congr {E : Type*} {f g : ShellSequence d → E} (hP : ShellLaw d γ cstar P)
    (R : ℝ) (h : f =ᵐ[P.toMeasure] g) :
    ∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂ν₀, f (shiftR R (ω,x)) = g (shiftR R (ω,x)) :=
  Measure.ae_ae_of_ae_prod ((preserves hP R).quasiMeasurePreserving.ae_eq_comp h)

/-- Dilation of any representative keeps the prescribed gradient and centers the value. -/
theorem rescaled {F : ShellGradientL2 P} {u : ShellSequence d → Vec d → ℝ}
    (hu : IsPotential F u) :
    ∀ᵐ ω ∂P.toMeasure, ∀ R : ℝ, 0 < R → ∃ w : H1Function Q,
      (∀ x, hilbertifyVecField w.grad x = F (shiftR R (ω,x))) ∧
      (∀ p, centeredSize p R (u ω) = eLpNorm (fun x => w x - integralAverage Q w)
        (ENNReal.ofReal (p / (p - 1))) ν₀) := by
  filter_upwards [hu.2] with ω hω
  intro R hR
  let a := Flux.fluxPotentialOnDilate (w := u ω)
    (G := fun x => (shellRealization F ω x).toVec) hω hR
  let w : H1Function Q := a.undilateSet hR rfl
  refine ⟨w, fun x => ?_, fun p => ?_⟩
  · rw [hilbertifyVecField, show w.grad x = a.grad (R • x) from a.undilateSet_grad hR rfl x]
    rfl
  · have he (x : Vec d) : w x - integralAverage Q w =
        R⁻¹ * (u ω (R • x) - integralAverage (openCube 0 R) (u ω)) := by
      have hw : w.toFun = fun y => R⁻¹ * u ω (R • y) := funext (a.undilateSet_toFun hR rfl)
      have hvol : volume Q = 1 := by
        simpa only [volumeMeasureOn, Measure.restrict_apply_univ] using (show ν₀ Set.univ = 1 by simp)
      rw [← Flux.flux_dilate_eq_openCube hR, hw]
      unfold integralAverage
      rw [hvol, ENNReal.toReal_one, inv_one, one_mul, integral_const_mul,
        Flux.flux_unitCube_integral_comp_smul (u ω) hR, mul_sub]
      rfl
    unfold centeredSize
    simp_rw [he]

/-- Two primitives of the same stationary gradient give the same centered norm
on a single event of full measure for all positive radii and all exponents. -/
theorem centeredSize_congr {F : ShellGradientL2 P} {u v : ShellSequence d → Vec d → ℝ}
    (hu : IsPotential F u) (hv : IsPotential F v) :
    ∀ᵐ ω ∂P.toMeasure, ∀ R : ℝ, 0 < R → ∀ p : ℝ,
      centeredSize p R (u ω) = centeredSize p R (v ω) := by
  filter_upwards [rescaled hu, rescaled hv] with ω h₁ h₂
  intro R hR p
  obtain ⟨w, hw, ew⟩ := h₁ R hR
  obtain ⟨z, hz, ez⟩ := h₂ R hR
  rw [ew p, ez p]
  apply eLpNorm_congr_ae
  apply centered_eq
  exact Eventually.of_forall fun x =>
    congrArg HilbertVec.toVec ((hw x).trans (hz x).symm)

/-- Every finite linear combination admits primitives bounded uniformly before dilation. -/
theorem bounded_span (hP : ShellLaw d γ cstar P) {v : ShellGradientL2 P}
    (hv : v ∈ Submodule.span ℝ (shellPotentialGenerators P ⟨MeasurableSpace.pi, le_rfl⟩)) :
    ∃ B : ℝ, ∀ R : ℝ, 0 < R → ∀ᵐ ω ∂P.toMeasure, ∃ w : H1Function Q,
      (∀ x, ‖w x‖ ≤ R⁻¹ * B) ∧
      hilbertifyVecField w.grad =ᵐ[ν₀] fun x => v (shiftR R (ω,x)) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨g, ψ, B, hg, hB, hψ, hc, he⟩ := hv
    have hg' : Measurable g := hg
    have hψ' : ContDiff ℝ 1 ψ := hψ.of_le (WithTop.coe_le_coe.mpr le_top)
    refine ⟨B * ∫ y, ‖ψ y‖, fun R hR => ?_⟩
    have hU : IsOpenBoundedConvexDomain (R • Q) := by
      rw [Flux.flux_dilate_eq_openCube hR]
      exact Trace.trace_openCube_domain _ _
    filter_upwards [scaled_congr hP R he] with ω hω
    let a := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU
      (contDiff_shellKernelAverage_realization hg' hB hψ' hc ω)
    refine ⟨a.undilateSet hR rfl, fun x => ?_, ?_⟩
    · rw [H1Function.undilateSet_toFun, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      exact mul_le_mul_of_nonneg_left
        (norm_shellKernelAverage_le (hψ.continuous.integrable_of_hasCompactSupport hc)
          hB (ShellField.translateSequence (R • x) ω)) (inv_nonneg.mpr hR.le)
    · filter_upwards [hω] with x hx
      rw [hx, hilbertifyVecField, H1Function.undilateSet_grad]
      apply HilbertVec.ext
      intro i
      exact fderiv_shellKernelAverage_apply_basis hg' hB hψ' hc ω (R • x) i
  | zero =>
    refine ⟨0, fun R _ => ?_⟩
    filter_upwards [scaled_congr hP R (Lp.coeFn_zero (HilbertVec d) 2 P.toMeasure)] with ω hω
    refine ⟨0, fun x => ?_, hω.mono fun _ hx => hx.symm⟩
    change ‖(0 : ℝ)‖ ≤ _
    simp
  | add v w _ _ hv hw =>
    obtain ⟨B, hB⟩ := hv
    obtain ⟨C, hC⟩ := hw
    refine ⟨B + C, fun R hR => ?_⟩
    filter_upwards [hB R hR, hC R hR, scaled_congr hP R (Lp.coeFn_add v w)] with ω h₁ h₂ he
    obtain ⟨V, hV, hV'⟩ := h₁
    obtain ⟨W, hW, hW'⟩ := h₂
    refine ⟨V + W, fun x => ?_, ?_⟩
    · rw [mul_add]
      exact (norm_add_le _ _).trans (add_le_add (hV x) (hW x))
    filter_upwards [hV', hW', he] with x hx hy hz
    rw [hz, Pi.add_apply, ← hx, ← hy]
    rfl
  | smul c v _ hv =>
    obtain ⟨B, hB⟩ := hv
    refine ⟨‖c‖ * B, fun R hR => ?_⟩
    filter_upwards [hB R hR, scaled_congr hP R (Lp.coeFn_smul c v)] with ω h₁ he
    obtain ⟨V, hV, hV'⟩ := h₁
    refine ⟨c • V, fun x => ?_, ?_⟩
    · change ‖c * V x‖ ≤ _
      rw [norm_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hV x) (norm_nonneg _)
    filter_upwards [hV', he] with x hx hz
    rw [hz, Pi.smul_apply, ← hx]
    rfl

end SpontaneousStochasticity.BlockExpansion.FluxTest
