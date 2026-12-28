module

public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.Newton.Divergence
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.VectorFieldAndApex.WeakEquationHelpers
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift

/-! # Reduction to a divergence load with unit symmetric part -/

public section

namespace SpontaneousStochasticity.UniformRates.Continuity

open Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form ZeroTraceSobolev
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped Matrix ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {Q : Set (Vec d)}

/-- Pair the vector load with a zero-trace gradient in coordinates. -/
theorem vectorTest (G : HilbertVectorL2 Q) (v : H10Function Q) :
    inner ℝ G (gradient (ofH10Function v)) =
      ∫ x in Q, vecDot (HilbertVec.toVec (G x)) (v.toH1Function.grad x) := by
  rw [gradient_ofH10Function, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx
  rw [HilbertVec.inner_def, hx]
  rfl

private theorem derivative_dot (u : Vec d → ℝ) (x v : Vec d) :
    fderiv ℝ u x v = vecDot v (euclideanGradient u x) := by
  have he : v = ∑ i : Fin d, v i • basisVec i := by
    funext j
    simp [basisVec, Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

/-- On a cube of arbitrary side length the Newtonian field gives a bounded
divergence lift against every test in the zero-trace space. -/
theorem liftScalar [NeZero d] {z : Vec d} {L : ℝ} (hL : 0 < L)
    (f : ScalarL2 (openCube z L)) (hf : MemLp f ∞ (volume.restrict (openCube z L))) :
    ∃ F : HilbertVectorL2 (openCube z L),
      (∀ᵐ x ∂volume.restrict (openCube z L), ‖F x‖ ≤
        (d + 1 : ℝ) * L * lpNorm f ∞ (volume.restrict (openCube z L))) ∧
      ∀ v : ZeroTraceSobolev (openCube z L),
        inner ℝ F (gradient v) = -inner ℝ f (toL2 v) := by
  let Q := openCube z L
  let μ := volume.restrict Q
  let g := Newton.newtonField z L f
  have hd := NeZero.pos d
  have hQ := killed_openCube_domain z L
  have hg : ∀ᵐ x ∂μ, ‖g x‖ ≤ (d + 1 : ℝ) * L * lpNorm f ∞ μ := by
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    exact Newton.newton_field_norm_le hd hL hf (subset_closure hx)
  let : IsFiniteMeasure μ := hQ.isFiniteMeasure_restrict_volume
  have hg2 : MemLp g 2 μ := MemLp.of_bound
    (Newton.newton_field_aestronglyMeasurable hf.aestronglyMeasurable) _ hg
  refine ⟨hg2.toLp g, ?_, ?_⟩
  · filter_upwards [hg2.coeFn_toLp, hg] with x hx hh
    rwa [hx]
  intro v
  obtain ⟨φ, rfl⟩ := killed_exists_h10_lift hQ v
  rw [vectorTest, toL2_ofH10Function, scalarInner_eq_integral]
  have hg' : MemVectorL2 Q (fun x => WithLp.ofLp (g x)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap.comp_memLp' hg2
  have he := h10WeakEquationOn_of_contDiff_tests hQ.isOpen hg'
    (show MemScalarL2 Q (fun x => -f x) from (Lp.memLp f).neg) (by
      intro ψ hs hc ht
      simpa only [derivative_dot, neg_mul, integral_neg] using
        Newton.newton_field_weak_divergence hd hL hf (hs.of_le (by exact_mod_cast le_top)) hc ht) φ
  simp only [neg_mul, integral_neg] at he
  refine Eq.trans ?_ (he.trans (congrArg Neg.neg ?_))
  · apply integral_congr_ae
    filter_upwards [hg2.coeFn_toLp] with x hx
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [φ.toH1Function.coeFn_toScalarL2] with x hx
    rw [hx]

private theorem pairing_normalize [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (k : CoeffField d) {c : Mat d} (hc : matTranspose c = -c)
    {ν : ℝ} (hν : 0 < ν) (u v : ZeroTraceSobolev Q) :
    coefficientPairing (fun x => (1 : ℝ) • (1 : Mat d) + ν⁻¹ • (k x - c))
      Q (gradient u) (gradient v) =
    ν⁻¹ * coefficientPairing (fun x => ν • (1 : Mat d) + k x) Q (gradient u) (gradient v) := by
  obtain ⟨φ, rfl⟩ := killed_exists_h10_lift hQ u
  obtain ⟨ψ, rfl⟩ := killed_exists_h10_lift hQ v
  rw [killed_coefficientPairing_lifts, killed_coefficientPairing_lifts,
    ← integral_vecDot_matVecMul_sub_const_eq_of_skew (fun y => ν • (1 : Mat d) + k y) hc, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have he : (1 : ℝ) • (1 : Mat d) + ν⁻¹ • (k x - c) =
      ν⁻¹ • (ν • (1 : Mat d) + k x - c) := by
    rw [add_sub_assoc, smul_add, inv_smul_smul₀ hν.ne', one_smul]
  dsimp only
  rw [he, smul_matVecMul, vecDot_smul_left]

/-- Subtract the constant skew, combine both loads, and divide by viscosity.
The two resulting bounds use only the lower viscosity threshold. -/
theorem normalize [NeZero d] {z : Vec d} {L ν₀ ν B : ℝ} (hL : 0 < L)
    (hν₀ : 0 < ν₀) (hν : ν₀ ≤ ν)
    (k : CoeffField d) (hk : MemLp k ∞ (volume.restrict (openCube z L)))
    (hs : ∀ᵐ x ∂volume.restrict (openCube z L), matTranspose (k x) = -k x)
    {c : Mat d} (hc : matTranspose c = -c)
    (hb : ∀ᵐ x ∂volume.restrict (openCube z L), ‖k x - c‖ ≤ B)
    (f : ScalarL2 (openCube z L)) (G : HilbertVectorL2 (openCube z L))
    (hf : MemLp f ∞ (volume.restrict (openCube z L)))
    (hG : MemLp G ∞ (volume.restrict (openCube z L)))
    (u : ZeroTraceSobolev (openCube z L)) (hu : solvesDirichlet ν k f G u) :
    let Q := openCube z L
    let μ := volume.restrict Q
    ∃ (k' : CoeffField d) (G' : HilbertVectorL2 Q),
      MemLp k' ∞ μ ∧
      (∀ᵐ x ∂μ, matTranspose (k' x) = -k' x ∧ ‖k' x‖ ≤ ν₀⁻¹ * |B|) ∧
      (∀ᵐ x ∂μ, ‖G' x‖ ≤ ν₀⁻¹ * ((d + 1 : ℝ) * L + 1) *
        (lpNorm f ∞ μ + lpNorm G ∞ μ)) ∧ solvesDirichlet 1 k' 0 G' u := by
  intro Q μ
  have hQ := killed_openCube_domain z L
  have hv := hν₀.trans_le hν
  have hinv := one_div_le_one_div_of_le hν₀ hν
  rw [one_div, one_div] at hinv
  obtain ⟨F, hF, he⟩ := liftScalar hL f hf
  let : IsFiniteMeasure μ := hQ.isFiniteMeasure_restrict_volume
  refine ⟨fun x => ν⁻¹ • (k x - c), ν⁻¹ • (F + G),
    (hk.sub (memLp_const c)).const_smul ν⁻¹, ?_, ?_, ?_⟩
  · filter_upwards [hs, hb] with x hx hx'
    constructor
    · change (ν⁻¹ • (k x - c))ᵀ = _
      rw [Matrix.transpose_smul, Matrix.transpose_sub,
        show (k x)ᵀ = -k x from hx, show cᵀ = -c from hc, neg_sub_neg, ← neg_sub, smul_neg]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv)]
      exact mul_le_mul hinv (hx'.trans (le_abs_self _)) (norm_nonneg _) (by positivity)
  · filter_upwards [Lp.coeFn_smul ν⁻¹ (F + G), Lp.coeFn_add F G, hF,
      ae_le_lpNorm_exponent_top hG] with x hx hy hfx hgx
    rw [hx, Pi.smul_apply, hy, Pi.add_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv), mul_assoc ν₀⁻¹]
    refine mul_le_mul hinv ((norm_add_le _ _).trans ((add_le_add hfx hgx).trans ?_))
      (norm_nonneg _) (by positivity)
    have h1 : 0 ≤ lpNorm f ∞ μ := lpNorm_nonneg
    have h2 : 0 ≤ ((d + 1 : ℝ) * L) * lpNorm G ∞ μ :=
      mul_nonneg (by positivity) lpNorm_nonneg
    linarith
  · intro v
    rw [pairing_normalize hQ k hc hv, hu v, inner_zero_left, real_inner_smul_left,
      inner_add_left, he]
    ring

end SpontaneousStochasticity.UniformRates.Continuity
