module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Operator.Basic
public import SpontaneousStochasticity.Grad.PotentialSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! # Compression to the stationary potential space -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The stationary probability-space Hilbert space. -/
noncomputable abbrev ComparisonL2 (P : ProbabilityMeasure (ShellSequence d)) :=
  Lp (HilbertVec d) 2 P.toMeasure

/-- Potential fields for the full sigma algebra of the shell sequence. -/
noncomputable abbrev comparisonPot (P : ProbabilityMeasure (ShellSequence d)) :=
  Grad.shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩

/-- The orthogonal compression of a multiplication operator to the potential space. -/
@[expose] noncomputable def comparisonCompression
    (M : ComparisonL2 P →L[ℝ] ComparisonL2 P) :
    comparisonPot P →L[ℝ] comparisonPot P :=
  (comparisonPot P).orthogonalProjectionOnto.comp (M.comp (comparisonPot P).subtypeL)

/-- Orthogonal compression preserves the quadratic form on potential fields. -/
theorem comparisonCompression_inner (M : ComparisonL2 P →L[ℝ] ComparisonL2 P)
    (u v : comparisonPot P) :
    ⟪comparisonCompression M u, v⟫_ℝ = ⟪M u, (v : ComparisonL2 P)⟫_ℝ :=
  (comparisonPot P).inner_orthogonalProjectionOnto_eq_of_mem_right v (M u)

/-- The norm of the compressed operator is bounded by the original operator norm. -/
theorem norm_comparisonCompression_le (M : ComparisonL2 P →L[ℝ] ComparisonL2 P) :
    ‖comparisonCompression M‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun u => ?_
  exact ((comparisonPot P).norm_orthogonalProjectionOnto_apply_le (M u)).trans
    (M.le_opNorm u)

/-- A constant vector has zero projection onto the potential space. -/
theorem comparison_projection_const (hP : ShellLaw d gamma cstar P) (e : HilbertVec d) :
    (comparisonPot P).orthogonalProjectionOnto (Lp.const 2 P.toMeasure e) = 0 := by
  apply ext_inner_right ℝ
  intro u
  rw [inner_zero_left, (comparisonPot P).inner_orthogonalProjectionOnto_eq_of_mem_right,
    L2.inner_def]
  calc
    _ = ∫ ω, ⟪e, (u : ComparisonL2 P) ω⟫_ℝ ∂P.toMeasure := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := e)] with ω hω
      rw [hω, Function.const_apply]
    _ = 0 := by
      rw [integral_inner ((Lp.memLp (u : ComparisonL2 P)).integrable (by norm_num)),
        Grad.integral_eq_zero_of_mem_shellPotentialSpace hP u.property, inner_zero_right]

/-- Vanishing of the bounded-test pairings is equivalent to a zero
orthogonal projection. -/
theorem comparison_projection_eq_zero_iff_tests (J : ComparisonL2 P) :
    (comparisonPot P).orthogonalProjectionOnto J = 0 ↔
      ∀ (g : ShellSequence d → ℝ), Measurable g → (∃ B : ℝ, ∀ ω, ‖g ω‖ ≤ B) →
        ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          (∫ ω, ⟪J ω, Grad.shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure) = 0 := by
  have he (V : ComparisonL2 P) {g : ShellSequence d → ℝ} {ψ : Vec d → ℝ}
      (hV : (V : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
        Grad.shellSmoothedGradient g ψ) :
      ⟪J, V⟫_ℝ = ∫ ω, ⟪J ω, Grad.shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure := by
    rw [L2.inner_def]
    exact integral_congr_ae (hV.mono fun ω hω => by dsimp only; rw [hω])
  constructor
  · intro h g hg ⟨B, hB⟩ ψ hψ hc
    let V := (Grad.memLp_shellSmoothedGradient (P := P) hg hB
      (hψ.of_le (WithTop.coe_le_coe.mpr le_top)) hc).toLp (Grad.shellSmoothedGradient g ψ)
    have hV : V ∈ comparisonPot P :=
      Grad.mem_shellPotentialSpace_generator hg hB hψ hc
    rw [← he V (MemLp.coeFn_toLp _),
      ← (comparisonPot P).inner_orthogonalProjectionOnto_eq_of_mem_right ⟨V, hV⟩ J,
      h, inner_zero_left]
  · intro h
    let L : ComparisonL2 P →L[ℝ] ℝ := innerSL ℝ J
    have hle : (comparisonPot P).toSubmodule ≤ (L : _ →ₗ[ℝ] ℝ).ker := by
      apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
      apply Submodule.span_le.2
      rintro V ⟨g, ψ, B, hg, hB, hψ, hc, hV⟩
      change ⟪J, V⟫_ℝ = 0
      rw [he V hV]
      exact h g hg ⟨B, hB⟩ ψ hψ hc
    apply ext_inner_right ℝ
    intro V
    rw [inner_zero_left, (comparisonPot P).inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact LinearMap.mem_ker.mp (hle V.property)

end SpontaneousStochasticity.Gain
