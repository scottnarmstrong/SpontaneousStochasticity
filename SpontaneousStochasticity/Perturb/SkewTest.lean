module

public import Homogenization.Sobolev.H1.Definitions
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.VectorFieldAndApex.WeakEquationHelpers
import Homogenization.Sobolev.MatchedPair.Core
import Homogenization.Sobolev.Truncation.Basic
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Weak integration by parts with a compactly supported smooth factor -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Set Filter
open scoped ENNReal

variable {d : ℕ} {U V : Set (Vec d)}

private theorem perturb_cutoff_around {K : Set (Vec d)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ η : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      ∀ x ∈ K, η x = 1 ∧ fderiv ℝ η x = 0 := by
  obtain ⟨O, hO, hKO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨W, hW, hOW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hOc hU hOU
  obtain ⟨η, hc, _, hη, hηW⟩ :=
    exists_contDiff_one_on_compact_tsupport_subset hOc hOW hW
  refine ⟨η, hc, hWc.of_isClosed_subset (isClosed_tsupport η)
    (hηW.trans subset_closure), hηW.trans (subset_closure.trans hWU), ?_⟩
  intro x hx
  have he : η =ᶠ[nhds x] Function.const (Vec d) (1 : ℝ) :=
    Filter.Eventually.mono (hO.mem_nhds (hKO hx)) fun y hy => hη (subset_closure hy)
  exact ⟨he.eq_of_nhds, by rw [he.fderiv_eq, fderiv_const]; rfl⟩

private theorem perturb_indicator_pairing (hU : MeasurableSet U) (hUV : U ⊆ V)
    (a b : Vec d → ℝ) :
    (∫ x in V, U.indicator a x * b x) = ∫ x in U, a x * b x := by
  have he : (fun x => U.indicator a x * b x) = U.indicator (fun x => a x * b x) := by
    classical
    funext x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  rw [he, integral_indicator hU, Measure.restrict_restrict hU, inter_eq_left.mpr hUV]

private noncomputable def perturb_cutoff_extension (hU : IsOpen U) (hUV : U ⊆ V)
    (u : H1Function U) (η : Vec d → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hc : HasCompactSupport η) (hηU : tsupport η ⊆ U) : H1Function V := by
  let v := u.mulContDiffHasCompactSupport hη hc
  refine ⟨U.indicator v.toFun, U.indicator v.grad, ?_, ?_, ?_⟩
  · exact ((memLp_indicator_iff_restrict hU.measurableSet).2 v.memL2).mono_measure
      Measure.restrict_le_self
  · intro j
    have he : (fun x => (U.indicator v.grad x) j) = U.indicator (fun x => v.grad x j) := by
      classical
      funext x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, Pi.zero_apply]
    rw [he]
    exact ((memLp_indicator_iff_restrict hU.measurableSet).2 (v.gradMemL2 j)).mono_measure
      Measure.restrict_le_self
  · intro j ψ hψ _ _
    rw [perturb_indicator_pairing hU.measurableSet hUV]
    have he : (fun x => (U.indicator v.grad x) j) = U.indicator (fun x => v.grad x j) := by
      classical
      funext x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, Pi.zero_apply]
    rw [he, perturb_indicator_pairing hU.measurableSet hUV]
    obtain ⟨δ, hδ, hδc, hδU, hone⟩ := perturb_cutoff_around hU hc hηU
    have hprodSupp : tsupport (δ * ψ) ⊆ tsupport δ := tsupport_mul_subset_left
    have hweak := v.hasWeakGradient j (δ * ψ) (hδ.mul hψ)
      (hδc.mul_right) (hprodSupp.trans hδU)
    have hval (x : Vec d) : v x = η x * u x :=
      congrFun (u.mulContDiffHasCompactSupport_toFun hη hc) x
    have hgrad (x : Vec d) :
        v.grad x j = η x * u.grad x j + u x * (fderiv ℝ η x) (basisVec j) := by
      rw [H1Function.mulContDiffHasCompactSupport_grad]
    have hx (x : Vec d) : v x * (fderiv ℝ (δ * ψ) x) (basisVec j) =
        v x * (fderiv ℝ ψ x) (basisVec j) ∧ v.grad x j * (δ * ψ) x = v.grad x j * ψ x := by
      by_cases hx : x ∈ tsupport η
      · obtain ⟨hδx, hDδx⟩ := hone x hx
        have hδd := (hδ.differentiable (by simp)).differentiableAt (x := x)
        have hψd := (hψ.differentiable (by simp)).differentiableAt (x := x)
        rw [fderiv_mul hδd hψd, hDδx, hδx]
        simp only [smul_zero, one_smul, add_zero, Pi.mul_apply, hδx, one_mul, and_self]
      · simp only [hval, hgrad, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx,
          zero_apply, zero_mul, mul_zero, add_zero, and_self]
    simpa only [funext fun x => (hx x).1, funext fun x => (hx x).2] using hweak

private theorem perturb_partial_h10 (hU : IsOpen U) (u : H1Function U)
    (φ : H10Function U) (j : Fin d) :
    (∫ x in U, u x * φ.toH1Function.grad x j) =
      -∫ x in U, u.grad x j * φ.toH1Function x := by
  let G (x : Vec d) := u x • basisVec j
  have hG : MemVectorL2 U G := by
    apply MemLp.of_eval
    intro i
    change MemLp (fun x => u x * basisVec j i) 2 (volume.restrict U)
    exact u.memL2.mul_const _
  have he (v : Vec d → Vec d) (x : Vec d) : vecDot (G x) (v x) = u x * v x j := by
    change vecDot (u x • basisVec j) (v x) = _
    rw [vecDot_smul_left, vecDot_basisVec_left]
  have hw := h10WeakEquationOn_of_contDiff_tests hU hG (u.gradMemL2 j).neg
    (fun ψ hψ hc hs => by
      simp only [he, euclideanGradient, euclideanCoordDeriv, Pi.neg_apply, neg_mul, integral_neg]
      exact u.hasWeakGradient j ψ hψ hc hs) φ
  simpa only [he, Pi.neg_apply, neg_mul, integral_neg] using hw

/-- Weak integration by parts with a smooth compactly supported weight.
Localizing both factors permits zero extension to a convex cube and using
the (H^1_0) approximation there. -/
theorem perturb_integral_mul_partial (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (u v : H1Function U) (i : Fin d) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x in U, v x * u.grad x i * ψ x) =
      -∫ x in U, u x * (ψ x * v.grad x i + v x * (fderiv ℝ ψ x) (basisVec i)) := by
  obtain ⟨R, hRpos, hR⟩ := hUb.subset_ball_lt 0 (0 : Vec d)
  let V := openCube (0 : Vec d) (2 * R)
  have hUV : U ⊆ V := by
    change U ⊆ openCube _ _
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall _ (mul_pos (by norm_num) hRpos)]
    simpa only [mul_div_cancel_left₀ R (show (2 : ℝ) ≠ 0 by norm_num)] using hR
  have hV := Trace.trace_openCube_domain (0 : Vec d) (2 * R)
  obtain ⟨η, hη, hηc, hηU, hone⟩ := perturb_cutoff_around hU hc hs
  let u₀ := perturb_cutoff_extension hU hUV u η hη hηc hηU
  let v₀ := perturb_cutoff_extension hU hUV v ψ hψ hc hs
  have hvzero (x : Vec d) (hx : x ∉ tsupport ψ) : v₀.toFun x = 0 := by
    change U.indicator (v.mulContDiffHasCompactSupport hψ hc).toFun x = 0
    rw [H1Function.mulContDiffHasCompactSupport_toFun]
    by_cases h : x ∈ U
    · rw [indicator_of_mem h, image_eq_zero_of_notMem_tsupport hx, zero_mul]
    · exact indicator_of_notMem h _
  obtain ⟨φ, hφ⟩ := memH10_of_compactSupport hV v₀ hc (hs.trans hUV) hvzero
  have hweak := perturb_partial_h10 hV.isOpen u₀ φ i
  have hφgrad := gradCoord_ae_eq_of_toFun_eq hV.isOpen φ.toH1Function v₀ hφ i
  have hleft :
      (fun x => u₀ x * φ.toH1Function.grad x i) =ᵐ[volume.restrict V]
        (fun x => U.indicator (fun x => u x *
          (ψ x * v.grad x i + v x * (fderiv ℝ ψ x) (basisVec i))) x) := by
    filter_upwards [hφgrad] with x hx
    rw [hx]
    change U.indicator (u.mulContDiffHasCompactSupport hη hηc).toFun x *
      (U.indicator (v.mulContDiffHasCompactSupport hψ hc).grad x) i = _
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, indicator_of_mem hxU, indicator_of_mem hxU,
        H1Function.mulContDiffHasCompactSupport_toFun, H1Function.mulContDiffHasCompactSupport_grad]
      dsimp only
      by_cases hxψ : x ∈ tsupport ψ
      · rw [(hone x hxψ).1, one_mul]
      · simp only [image_eq_zero_of_notMem_tsupport hxψ, fderiv_of_notMem_tsupport ℝ hxψ,
          zero_apply, mul_zero, zero_mul, add_zero]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, indicator_of_notMem hxU, zero_mul]
  have hright :
      (fun x => u₀.grad x i * φ.toH1Function x) =
        U.indicator (fun x => v x * u.grad x i * ψ x) := by
    funext x
    rw [hφ]
    change (U.indicator (u.mulContDiffHasCompactSupport hη hηc).grad x) i *
      U.indicator (v.mulContDiffHasCompactSupport hψ hc).toFun x = _
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, indicator_of_mem hxU, indicator_of_mem hxU,
        H1Function.mulContDiffHasCompactSupport_toFun, H1Function.mulContDiffHasCompactSupport_grad]
      dsimp only
      by_cases hxψ : x ∈ tsupport ψ
      · rw [(hone x hxψ).1, (hone x hxψ).2, zero_apply, mul_zero, add_zero, one_mul]
        ring
      · simp only [image_eq_zero_of_notMem_tsupport hxψ, zero_mul, mul_zero]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, indicator_of_notMem hxU, mul_zero]
  rw [integral_congr_ae hleft, hright, integral_indicator hU.measurableSet,
    integral_indicator hU.measurableSet, Measure.restrict_restrict hU.measurableSet,
    inter_eq_left.mpr hUV] at hweak
  linarith only [hweak]

end SpontaneousStochasticity.Perturb
