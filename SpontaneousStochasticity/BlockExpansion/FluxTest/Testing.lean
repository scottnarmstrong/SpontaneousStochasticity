module

import SpontaneousStochasticity.BlockExpansion.FluxTest.Truncation
public import SpontaneousStochasticity.BlockExpansion.FluxTest.Approximation
import SpontaneousStochasticity.BlockExpansion.FluxTest.Averages
import SpontaneousStochasticity.BlockExpansion.FluxTest.Joint
import SpontaneousStochasticity.BlockExpansion.FluxTest.Estimate
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Flux.LocalFields
import SpontaneousStochasticity.Flux.Pairing
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Spatial testing of a solenoidal flux against a rescaled primitive -/

public section

namespace SpontaneousStochasticity.BlockExpansion.FluxTest

open MeasureTheory Homogenization Filter Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace Topology Pointwise NNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

local notation "Q" => openCube (0 : Vec d) 1
local notation "ν₀" => volumeMeasureOn (openCube (0 : Vec d) 1)
local instance : IsProbabilityMeasure ν₀ := unit_prob

/-- A nonnegative smooth test of mass one supported strictly inside the cube. -/
theorem cutoff :
    ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Q ∧ (∀ x, 0 ≤ χ x) ∧ (∫ x, χ x ∂ν₀) = 1 := by
  let b : ContDiffBump (0 : Vec d) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let χ := b.normed (volume : Measure (Vec d))
  have hs : tsupport χ ⊆ Q := by
    rw [b.tsupport_normed_eq, Classical.openCube_eq_supBall _ zero_lt_one]
    exact Metric.closedBall_subset_ball (by norm_num : b.rOut < (1 : ℝ) / 2)
  refine ⟨χ, b.contDiff_normed, b.hasCompactSupport_normed, hs, b.nonneg_normed, ?_⟩
  rw [volumeMeasureOn, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact b.integral_normed
  · intro x hx
    by_contra hn
    exact hx (hs (subset_tsupport _ hn))

/-- A uniform Euclidean bound on the derivative of the test. -/
theorem gradient_bound {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, euclideanNorm (fun i => fderiv ℝ χ x (basisVec i)) ≤ C := by
  let L : (Vec d →L[ℝ] ℝ) → HilbertVec d :=
    fun A => HilbertVec.ofVec (fun i => A (basisVec i))
  have hL : Continuous L :=
    (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp
      (continuous_pi fun i => (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).continuous)
  have hL0 : L 0 = 0 := map_zero (HilbertVec.continuousLinearEquivVec d).symm
  have hc' : HasCompactSupport (L ∘ fderiv ℝ χ) := (hc.fderiv ℝ).comp_left hL0
  obtain ⟨C, hC⟩ := hc'.exists_bound_of_continuous (hL.comp (hχ.continuous_fderiv (by simp)))
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun x => ?_⟩
  rw [euclideanNorm_eq_norm_ofVec]
  exact hC x

private theorem root_le {p b : ℝ} (hp : 1 < p) (hb : 0 ≤ b) :
    b ^ (1 / p) ≤ 1 + b := by
  rcases le_total b 1 with h | h
  · exact (Real.rpow_le_one hb h (one_div_nonneg.mpr (by linarith))).trans
      (le_add_of_nonneg_right hb)
  · have he := Real.rpow_le_rpow_of_exponent_le h
      (show 1 / p ≤ 1 from (div_le_iff₀ (by linarith)).2 (by linarith))
    rw [Real.rpow_one] at he
    exact he.trans (le_add_of_nonneg_left zero_le_one)

private theorem test_bound {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Q)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ x, euclideanNorm (fun i => fderiv ℝ χ x (basisVec i)) ≤ C)
    {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    {q : Vec d → Vec d} (hq : MemVectorL2 Q q) (hdiv : IsSolenoidalOn Q q)
    (w : H1Function Q)
    (hw : eLpNorm w.toFun (ENNReal.ofReal (p / (p - 1))) ν₀ < ∞) :
    |∫ x, χ x * vecDot (q x) (w.grad x) ∂ν₀| ≤
      C * (1 + ∫ x, euclideanNorm (q x) ^ p ∂ν₀) *
      (eLpNorm w.toFun (ENNReal.ofReal (p / (p - 1))) ν₀).toReal := by
  let s := p / (p - 1)
  have hs0 : 0 < s := zero_lt_one.trans (conjugate_gt hp)
  have hq' : MemLp (fun x => euclideanNorm (q x)) (ENNReal.ofReal p) ν₀ := by
    simp_rw [euclideanNorm_eq_norm_ofVec]
    exact (memHilbertVectorL2_hilbertifyVecField hq).norm.mono_exponent (by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hp'.le)
  have hw' : MemLp w.toFun (ENNReal.ofReal s) ν₀ := hw
  have he : (eLpNorm w.toFun (ENNReal.ofReal s) ν₀).toReal =
      (∫ x in Q, |w x| ^ s) ^ (1 / s) := by
    rw [hw'.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hs0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_ofReal (by positivity)]
    simp only [one_div, Real.norm_eq_abs, volumeMeasureOn]
  have hconj : p.HolderConjugate s := Real.HolderConjugate.conjExponent hp
  have h₁ := Flux.abs_flux_cutoff_pairing_le hconj hC hχ hD hq hq' hw'
  rw [← he, ← mul_assoc] at h₁
  rw [volumeMeasureOn, Flux.flux_integral_gradient_eq_neg hq hdiv w hχ hc hs, abs_neg]
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (root_le hp (integral_nonneg fun x =>
      Real.rpow_nonneg (euclideanNorm_nonneg (q x)) p)) hC) ENNReal.toReal_nonneg)

/-- The spatial pth moment plus one bounds the flux norm. The prefactor
accounts for the derivative of the cutoff. -/
@[expose] noncomputable def fluxFactor (C p : ℝ) (q : ShellSequence d → HilbertVec d)
    (R : ℝ) (ω : ShellSequence d) : ℝ :=
  C * (1 + ∫ x, ‖q (shiftR R (ω,x))‖ ^ p ∂ν₀)

theorem factor_nonneg {C : ℝ} (hC : 0 ≤ C) (p : ℝ) (q : ShellSequence d → HilbertVec d)
    (R : ℝ) (ω : ShellSequence d) : 0 ≤ fluxFactor C p q R ω :=
  mul_nonneg hC (add_nonneg zero_le_one (integral_nonneg fun _ =>
    Real.rpow_nonneg (norm_nonneg _) p))

/-- Stationarity makes the first moment of the flux bound independent of radius. -/
theorem factor_law (hP : ShellLaw d γ cstar P) {q : ShellSequence d → HilbertVec d}
    {p : ℝ} (hp : 1 < p) (hq : MemLp q (ENNReal.ofReal p) P.toMeasure) (C R : ℝ) :
    Integrable (fluxFactor C p q R) P.toMeasure ∧
      (∫ ω, fluxFactor C p q R ω ∂P.toMeasure) =
        C * (1 + ∫ ω, ‖q ω‖ ^ p ∂P.toMeasure) := by
  have hi := hq.integrable_norm_rpow'
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] at hi
  obtain ⟨ha, he⟩ := avg_law hP (χ := fun _ => 1) (memLp_const _) (by simp) hi R
  unfold avg at ha he
  simp only [one_mul] at ha he
  refine ⟨((integrable_const 1).add ha).const_mul C, ?_⟩
  unfold fluxFactor
  rw [integral_const_mul, integral_add (integrable_const 1) ha, he]
  simp

private theorem local_flux {q : ShellSequence d → HilbertVec d} (hq : SolenoidalRealization P q)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂P.toMeasure, let g := fun x => (q (shiftR R (ω,x))).toVec
    MemVectorL2 Q g ∧ IsSolenoidalOn Q g := by
  filter_upwards [hq] with ω hω
  refine Flux.flux_local_mem_and_solenoidal_rescale
    (F := fun x => (shellRealization q ω x).toVec) (fun M => ?_) hR
  refine ⟨(hω M).1, fun ψ hψ hψc hψs => ?_⟩
  exact (hω M).2.test_of_contDiff (triadicCube d M).isOpen hψ hψc hψs

private theorem tested {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Q)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ x, euclideanNorm (fun i => fderiv ℝ χ x (basisVec i)) ≤ C)
    {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    {q F : Vec d → HilbertVec d}
    (hq : MemVectorL2 Q (fun x => (q x).toVec))
    (hdiv : IsSolenoidalOn Q (fun x => (q x).toVec))
    (w : H1Function Q) (hg : ∀ x, hilbertifyVecField w.grad x = F x)
    {b : ℝ≥0∞} (he : b = eLpNorm (fun x => w x - integralAverage Q w)
        (ENNReal.ofReal (p / (p - 1))) ν₀) (hb : b < ∞) :
    Integrable (fun x => χ x * ⟪q x, F x⟫_ℝ) ν₀ ∧
    |∫ x, χ x * ⟪q x, F x⟫_ℝ ∂ν₀| ≤ C * (1 + ∫ x, ‖q x‖ ^ p ∂ν₀) * b.toReal := by
  let z := w.toMeanZero.toH1Function
  have hv : z.toFun = fun x => w x - integralAverage Q w := funext w.toMeanZero_apply
  rw [← hv] at he
  have hdot (x) : ⟪q x, F x⟫_ℝ = vecDot (q x).toVec (z.grad x) := by
    rw [← hg, HilbertVec.inner_def, show z.grad x = w.grad x from w.toMeanZero_grad x]
    rfl
  simp_rw [hdot]
  refine ⟨(integrableOn_vecDot_of_memVectorL2 hq z.grad_memVectorL2).mul_of_top_right
    (hχ.continuous.memLp_top_of_hasCompactSupport hc _), ?_⟩
  have H := test_bound hχ hc hs hC hD hp hp' hq hdiv z (he ▸ hb)
  have heq (x) : euclideanNorm (q x).toVec = ‖q x‖ := by
    rw [euclideanNorm_eq_norm_ofVec]
  simp only [heq, ← he] at H
  exact H

/-- Spatial integrability and the cutoff estimate hold on each realization,
without any integrability hypothesis on the sample-space product. -/
theorem ae_tested {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Q)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ x, euclideanNorm (fun i => fderiv ℝ χ x (basisVec i)) ≤ C)
    {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    {q : ShellSequence d → HilbertVec d} (hq : SolenoidalRealization P q)
    {F : ShellGradientL2 P} {u : ShellSequence d → Vec d → ℝ} (hu : IsPotential F u)
    {R : ℝ} (hR : 0 < R)
    (hb : ∀ᵐ ω ∂P.toMeasure, centeredSize p R (u ω) < ∞) :
    ∀ᵐ ω ∂P.toMeasure,
      let a := fun x => χ x * ⟪q (shiftR R (ω,x)), F (shiftR R (ω,x))⟫_ℝ
      Integrable a ν₀ ∧ |∫ x, a x ∂ν₀| ≤ fluxFactor C p q R ω * (centeredSize p R (u ω)).toReal := by
  filter_upwards [local_flux hq hR, rescaled hu, hb] with ω hqω hw hbω
  obtain ⟨w, hg, he⟩ := hw R hR
  exact tested hχ hc hs hC hD hp hp' (q := fun x => q (shiftR R (ω,x)))
    (F := fun x => F (shiftR R (ω,x))) hqω.1 hqω.2 w hg (he p) hbω

end SpontaneousStochasticity.BlockExpansion.FluxTest
