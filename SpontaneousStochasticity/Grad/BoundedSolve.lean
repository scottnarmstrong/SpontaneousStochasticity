module

public import SpontaneousStochasticity.Grad.PotentialSpace
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! # The bounded stationary variational equation

Multiplication by the truncated skew part is a bounded operator on
stationary (L^2). Coercivity on the potential space comes entirely from
the viscosity term.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The probability-space Hilbert carrier of stationary vector fields. -/
noncomputable abbrev ShellGradientL2 (P : ProbabilityMeasure (ShellSequence d)) :=
  Lp (HilbertVec d) 2 P.toMeasure

/-- Multiplication by a bounded operator-valued sample field on stationary (L^2). -/
noncomputable def shellBoundedCoefficientOperator (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure) :
    ShellGradientL2 P →L[ℝ] ShellGradientL2 P :=
  (ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)).holderL P.toMeasure ∞ 2 2 K

theorem ae_shellBoundedCoefficientOperator_apply (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure) (V : ShellGradientL2 P) :
    (shellBoundedCoefficientOperator K V : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      fun ω => K ω (V ω) := by
  exact (ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)).coeFn_holder K V

private theorem inner_boundedSkew_self_eq_zero (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure)
    (hK : ∀ᵐ ω ∂P.toMeasure, ∀ x : HilbertVec d, ⟪K ω x, x⟫_ℝ = 0) (V : ShellGradientL2 P) :
    ⟪shellBoundedCoefficientOperator K V, V⟫_ℝ = 0 := by
  rw [L2.inner_def, ← integral_zero (α := ShellSequence d) (μ := P.toMeasure) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [hK, ae_shellBoundedCoefficientOperator_apply K V] with ω hω hv
  rw [hv]
  exact hω (V ω)

private theorem inner_const_potential_eq_zero (hP : ShellLaw d gamma cstar P)
    {m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}}
    {V : ShellGradientL2 P} (hV : V ∈ shellPotentialSpace P m) (e : HilbertVec d) :
    ⟪Lp.const 2 P.toMeasure e, V⟫_ℝ = 0 := by
  have hi := (Lp.memLp V).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  calc
    _ = ∫ ω, ⟪e, V ω⟫_ℝ ∂P.toMeasure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := e)] with ω hω
      exact congrArg (fun c => ⟪c, V ω⟫_ℝ) hω
    _ = 0 := by
      rw [integral_inner hi, integral_eq_zero_of_mem_shellPotentialSpace hP hV, inner_zero_right]

private theorem existsUnique_skew_hilbert_solution
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [CompleteSpace S] (ν : ℝ) (hν : 0 < ν)
    (T : E →L[ℝ] E) (hT : ∀ F : S, ⟪T (F : E), (F : E)⟫_ℝ = 0)
    (r : S) :
    ∃ F : S, (∀ V : S, ⟪ν • (F : E) + T (F : E), (V : E)⟫_ℝ = ⟪r, V⟫_ℝ) ∧
      ν * ‖F‖ ≤ ‖r‖ ∧
      ∀ G : S, (∀ V : S, ⟪ν • (G : E) + T (G : E), (V : E)⟫_ℝ = ⟪r, V⟫_ℝ) → G = F := by
  let A : E →L[ℝ] E := ν • ContinuousLinearMap.id ℝ E + T
  let B : S →L[ℝ] S →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ S E ℝ).flip S.subtypeL) ∘L
      (innerSL ℝ ∘L A ∘L S.subtypeL)
  have hB (F V : S) : B F V = ⟪ν • (F : E) + T (F : E), (V : E)⟫_ℝ := rfl
  have hdiag (F : S) : B F F = ν * ‖F‖ ^ 2 := by
    rw [hB, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hT F, add_zero]
    rfl
  have hco : IsCoercive B := by
    refine ⟨ν, hν, fun F => ?_⟩
    rw [hdiag, pow_two, mul_assoc]
  let F : S := hco.continuousLinearEquivOfBilin.symm r
  have hF (V : S) : B F V = ⟪r, V⟫_ℝ := by
    rw [← hco.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hbound : ν * ‖F‖ ≤ ‖r‖ := by
    by_cases hz : ‖F‖ = 0
    · rw [hz, mul_zero]
      exact norm_nonneg _
    · have hpos : 0 < ‖F‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      apply (mul_le_mul_iff_left₀ hpos).mp
      calc
        ν * ‖F‖ * ‖F‖ = B F F := by rw [hdiag, pow_two, mul_assoc]
        _ = ⟪r, F⟫_ℝ := hF F
        _ ≤ ‖r‖ * ‖F‖ := real_inner_le_norm r F
  refine ⟨F, fun V => (hB F V).symm.trans (hF V), hbound, ?_⟩
  intro G hG
  apply hco.continuousLinearEquivOfBilin.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply ext_inner_right ℝ
  intro V
  rw [hco.continuousLinearEquivOfBilin_apply, hB]
  exact hG V

private theorem integral_bounded_coefficient_pairing
    (ν : ℝ) (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure)
    (e : HilbertVec d) (G V : ShellGradientL2 P) :
    (∫ ω, ⟪ν • (e + G ω) + K ω (e + G ω), V ω⟫_ℝ ∂P.toMeasure) =
      ⟪ν • (Lp.const 2 P.toMeasure e + G) +
        shellBoundedCoefficientOperator K (Lp.const 2 P.toMeasure e + G), V⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  let e₀ : ShellGradientL2 P := Lp.const 2 P.toMeasure e
  let W := e₀ + G
  let T := shellBoundedCoefficientOperator K
  filter_upwards [Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := e),
    Lp.coeFn_add e₀ G, ae_shellBoundedCoefficientOperator_apply K W,
    Lp.coeFn_add (ν • W) (T W), Lp.coeFn_smul ν W] with ω he hsum hT hA hν'
  change ⟪ν • (e + G ω) + K ω (e + G ω), V ω⟫_ℝ = ⟪((ν • W + T W) : ShellGradientL2 P) ω, V ω⟫_ℝ
  change e₀ ω = e at he
  change W ω = e₀ ω + G ω at hsum
  change T W ω = K ω (W ω) at hT
  change (ν • W + T W : ShellGradientL2 P) ω = (ν • W : ShellGradientL2 P) ω + T W ω at hA
  change (ν • W : ShellGradientL2 P) ω = ν • W ω at hν'
  rw [hA, hν', hT, hsum, he]

/-- The bounded skew variational problem has a unique stationary potential
perturbation, with a viscosity bound. -/
theorem existsUnique_shell_bounded_skew_solution (hP : ShellLaw d gamma cstar P)
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    (ν : ℝ) (hν : 0 < ν) (e : HilbertVec d)
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure)
    (hK : ∀ᵐ ω ∂P.toMeasure, ∀ x : HilbertVec d, ⟪K ω x, x⟫_ℝ = 0) :
    ∃! F : shellPotentialSpace P m,
      (∀ V : shellPotentialSpace P m,
        (∫ ω, ⟪ν • (e + ((F : ShellGradientL2 P) ω)) + K ω (e + ((F : ShellGradientL2 P) ω)),
          (V : ShellGradientL2 P) ω⟫_ℝ ∂P.toMeasure) = 0) ∧
      ν * ‖F‖ ≤ ‖shellBoundedCoefficientOperator K (Lp.const 2 P.toMeasure e)‖ := by
  let S := (shellPotentialSpace P m).toSubmodule
  let : CompleteSpace S := (shellPotentialSpace P m).isClosed.completeSpace_coe
  let e₀ : ShellGradientL2 P := Lp.const 2 P.toMeasure e
  let T := shellBoundedCoefficientOperator K
  let r : S := S.orthogonalProjectionOnto (-T e₀)
  obtain ⟨F, hF, hbound, huniq⟩ := existsUnique_skew_hilbert_solution S ν hν T
    (fun G => inner_boundedSkew_self_eq_zero K hK G) r
  have hread (G V : S) :
      (∫ ω, ⟪ν • (e + (G : ShellGradientL2 P) ω) + K ω (e + (G : ShellGradientL2 P) ω),
        (V : ShellGradientL2 P) ω⟫_ℝ ∂P.toMeasure) =
      ⟪ν • (G : ShellGradientL2 P) + T G, (V : ShellGradientL2 P)⟫_ℝ - ⟪r, V⟫_ℝ := by
    rw [integral_bounded_coefficient_pairing]
    change ⟪ν • (e₀ + G) + T (e₀ + G), (V : ShellGradientL2 P)⟫_ℝ = _
    have hr : ⟪r, V⟫_ℝ = -⟪T e₀, (V : ShellGradientL2 P)⟫_ℝ := by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, inner_neg_left]
    rw [hr, smul_add, map_add, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, show ⟪e₀, (V : ShellGradientL2 P)⟫_ℝ = 0 from
        inner_const_potential_eq_zero hP V.2 e]
    ring
  have hr_bound : ‖r‖ ≤ ‖T e₀‖ := by
    simpa only [norm_neg] using S.norm_orthogonalProjectionOnto_apply_le (-T e₀)
  refine ⟨F, ⟨fun V => ?_, hbound.trans hr_bound⟩, fun G hG => ?_⟩
  · rw [hread F V, hF V, sub_self]
  · have htest (V : S) : ⟪ν • (G : ShellGradientL2 P) + T G, (V : ShellGradientL2 P)⟫_ℝ =
        ⟪r, V⟫_ℝ :=
      sub_eq_zero.mp ((hread G V).symm.trans (hG.1 V))
    exact huniq G htest

end SpontaneousStochasticity.Grad
