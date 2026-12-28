module

public import SpontaneousStochasticity.Grad.PotentialMeasurability
import SpontaneousStochasticity.Grad.TestProjection

/-! # Invariance of the real stationary potential projection

For a measurable input, the projection obtained with measurable
generators also solves the full projection equation. The conditional
expectation of each bounded generating test gives the same pairing
against the measurable residual.
-/

public section

namespace SpontaneousStochasticity.Riesz

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- On data measurable in the invariant sub-σ-algebra, the full stationary
projection equals the projection using generators of that sub-σ-algebra. -/
theorem shellPotentialProjection_eq_of_mem_lpMeas (hP : ShellLaw d gamma cstar P)
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    (hshift : ∀ y : Vec d, @Measurable _ _ m.1 m.1 (ShellField.translateSequence y))
    {f : Lp (HilbertVec d) 2 P.toMeasure} (hf : f ∈ lpMeas (HilbertVec d) ℝ m.1 2 P.toMeasure) :
    (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection f =
      (shellPotentialSpace P m).toSubmodule.starProjection f := by
  let V := (shellPotentialSpace P m).toSubmodule
  let W := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  let q := V.starProjection f
  let r := f - q
  have hq : q ∈ V := Submodule.starProjection_apply_mem V f
  have hqm := shellPotentialSpace_le_lpMeas m hshift hq
  have hrm : r ∈ lpMeas (HilbertVec d) ℝ m.1 2 P.toMeasure :=
    Submodule.sub_mem _ hf hqm
  obtain ⟨a, ha, hra⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hrm
  have hai : Integrable a P.toMeasure :=
    ((Lp.memLp r).integrable (by norm_num)).congr hra
  have hrV : r ∈ Vᗮ := V.sub_starProjection_mem_orthogonal f
  change W.starProjection f = q
  apply W.eq_starProjection_of_mem_orthogonal (shellPotentialSpace_mono m.2 hq)
  have he (v : Lp (HilbertVec d) 2 P.toMeasure) :
      ⟪r, v⟫_ℝ = ∫ ω, ⟪a ω, v ω⟫_ℝ ∂P.toMeasure := by
    rw [L2.inner_def]
    exact integral_congr_ae (hra.mono fun ω hω => congrArg (fun x => inner ℝ x (v ω)) hω)
  let L : Lp (HilbertVec d) 2 P.toMeasure →L[ℝ] ℝ := innerSL ℝ r
  have hW : W ≤ L.toLinearMap.ker := by
    apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
    apply Submodule.span_le.2
    rintro v ⟨g, ψ, B, hg, hB, hψ, hψc, hv⟩
    change ⟪r, v⟫_ℝ = 0
    have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    obtain ⟨g', hg', hB', hg'_eq⟩ :=
      exists_projected_shell_test hP m hshift ha.measurable hai hg hB
    let u := (memLp_shellSmoothedGradient (P := P) (hg'.mono m.2 le_rfl) hB'
      hψ₁ hψc).toLp (shellSmoothedGradient g' ψ)
    have hu : u ∈ V := mem_shellPotentialSpace_generator hg' hB' hψ hψc
    have hru : ⟪r, u⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ _).mp hrV u hu
    calc
      _ = ∫ ω, ⟪a ω, shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure := by
        rw [he]
        exact integral_congr_ae (hv.mono fun ω hω => congrArg (inner ℝ (a ω)) hω)
      _ = ∫ ω, ⟪a ω, shellSmoothedGradient g' ψ ω⟫_ℝ ∂P.toMeasure := hg'_eq ψ hψ₁ hψc
      _ = ⟪r, u⟫_ℝ := by
        rw [he]
        exact integral_congr_ae ((MemLp.coeFn_toLp _).mono fun ω hω =>
          congrArg (inner ℝ (a ω)) hω.symm)
      _ = 0 := hru
  exact (Submodule.mem_orthogonal' _ _).2 fun v hv => LinearMap.mem_ker.mp (hW hv)

/-- The real stationary gradient projection preserves measurability in any
translation-invariant sub-σ-algebra. -/
theorem shellPotentialProjection_mem_lpMeas (hP : ShellLaw d gamma cstar P)
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    (hshift : ∀ y : Vec d, @Measurable _ _ m.1 m.1 (ShellField.translateSequence y))
    {f : Lp (HilbertVec d) 2 P.toMeasure} (hf : f ∈ lpMeas (HilbertVec d) ℝ m.1 2 P.toMeasure) :
    (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection f ∈
      lpMeas (HilbertVec d) ℝ m.1 2 P.toMeasure := by
  rw [shellPotentialProjection_eq_of_mem_lpMeas hP m hshift hf]
  exact shellPotentialSpace_le_lpMeas m hshift (Submodule.starProjection_apply_mem _ _)

end SpontaneousStochasticity.Riesz
