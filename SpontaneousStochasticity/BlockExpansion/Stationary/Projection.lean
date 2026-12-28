module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
import SpontaneousStochasticity.Riesz.InvariantPotential
import SpontaneousStochasticity.Riesz.MultiplierReality
import SpontaneousStochasticity.Riesz.ProjectedShellMoment
import SpontaneousStochasticity.Deductions.Riesz.Printed
import SpontaneousStochasticity.Shell.SampleSpace

/-! # The potential projection and invariant σ-algebras -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

namespace Stationary

/-- A shell in the selected set is measurable from its point evaluations. -/
theorem measurable_coordinate {I : Set ℤ} {k : ℤ} (hk : k ∈ I) :
    @Measurable (ShellSequence d) _ (Shell.restrictionSigma I Set.univ) _
      (fun ω => ω k) := by
  let : MeasurableSpace (ShellSequence d) := Shell.restrictionSigma I Set.univ
  apply Shell.measurable_shellField_iff_eval.mpr
  intro x
  let eval (ω : ShellSequence d) (p : I × (Set.univ : Set (Vec d))) := ω p.1 p.2
  have he : Measurable eval := comap_measurable eval
  exact (measurable_pi_apply (X := fun _ => Mat d) (⟨k, hk⟩, ⟨x, Set.mem_univ _⟩)).comp he

/-- Shifts preserve the σ-algebra of any set of whole shells. -/
theorem measurable_shift (I : Set ℤ) (x : Vec d) :
    @Measurable _ _ (Shell.restrictionSigma I Set.univ) (Shell.restrictionSigma I Set.univ)
      (ShellField.translateSequence x) := by
  let : MeasurableSpace (ShellSequence d) := Shell.restrictionSigma I Set.univ
  rw [Shell.restrictionSigma, measurable_comap_iff]
  apply Measurable.of_eval
  intro p
  exact (ShellField.measurable_eval (p.2.1 + x)).comp (measurable_coordinate p.1.2)

/-- The L² projection onto measurable vectors represents conditional expectation. -/
private theorem projection_ae_condExp
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    [Fact (m.1 ≤ MeasurableSpace.pi)] (F : ShellGradientL2 P) :
    ⇑((lpMeas (HilbertVec d) ℝ m.1 2 P.toMeasure).starProjection F) =ᵐ[P.toMeasure]
      P.toMeasure[⇑F | m.1] := by
  have h := (Lp.memLp F).condExpL2_ae_eq_condExp (𝕜 := ℝ) m.2
  rw [Lp.toLp_coeFn] at h
  exact h

/-- Self-adjointness moves the potential projection onto the measurable
test vector in the orthogonality identity for conditional expectation. -/
theorem projection_condExp (hP : ShellLaw d γ cstar P)
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    (hm : ∀ x : Vec d, @Measurable _ _ m.1 m.1 (ShellField.translateSequence x))
    (F : ShellGradientL2 P) :
    ∃ G : ShellGradientL2 P, ⇑G =ᵐ[P.toMeasure] P.toMeasure[⇑F | m.1] ∧
      ⇑(Compare.comparisonProjection P G) =ᵐ[P.toMeasure]
        P.toMeasure[⇑(Compare.comparisonProjection P F) | m.1] := by
  let : Fact (m.1 ≤ MeasurableSpace.pi) := ⟨m.2⟩
  let M := lpMeas (HilbertVec d) ℝ m.1 2 P.toMeasure
  let Q := Compare.comparisonProjection P
  have hQ : ∀ v ∈ M, Q v ∈ M :=
    fun _ hv => Riesz.shellPotentialProjection_mem_lpMeas hP m hm hv
  have hcomm : M.starProjection (Q F) = Q (M.starProjection F) := by
    apply M.eq_starProjection_of_mem_of_inner_eq_zero (hQ _ (M.starProjection_apply_mem F))
    intro v hv
    rw [← map_sub, Submodule.inner_starProjection_left_eq_right]
    exact Submodule.starProjection_inner_eq_zero _ _ (hQ v hv)
  refine ⟨M.starProjection F, projection_ae_condExp m F, ?_⟩
  rw [← hcomm]
  exact projection_ae_condExp m (Q F)

/-- The projected force from a single shell is measurable from that shell alone. -/
theorem projected_force_measurable (hP : ShellLaw d γ cstar P)
    (k : ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    @AEStronglyMeasurable _ _ _ (Shell.restrictionSigma {k} Set.univ) _
      (⇑(Compare.comparisonProjection P (Riesz.shellForcingL2 hP k e he))) P.toMeasure := by
  let m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi} :=
    ⟨Shell.restrictionSigma {k} Set.univ, Shell.restrictionSigma_le_ambient _ _⟩
  refine mem_lpMeas_iff_aestronglyMeasurable.mp
    (Riesz.shellPotentialProjection_mem_lpMeas hP m (measurable_shift _) ?_)
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  refine ⟨_, ?_, Riesz.ae_shellForcingL2 hP k e he⟩
  exact ((ShellField.measurable_originForcing e).comp
    (ShellField.measurable_forgetShell.comp (measurable_coordinate (Set.mem_singleton k)))).stronglyMeasurable

end Stationary

/-- Lemma 4.4. The stationary gradient projection commutes with shifts and
invariant conditional expectations. Its finite Lᵖ bounds are uniform in
the law, and the projected force has the prescribed shell moment. -/
theorem stationaryRiesz : stationaryRieszStmt := by
  intro d hd
  constructor
  · intro γ cstar P hP Q
    refine ⟨Riesz.rieszComplexCoordinate_shellPotentialProjection hP,
      Compare.comparisonProjection_pullback hP, Stationary.projection_condExp hP, ?_⟩
    intro k e he q
    exact ⟨Stationary.projected_force_measurable hP k e he,
      integral_eq_zero_of_mem_shellPotentialSpace hP (m := ⟨MeasurableSpace.pi, le_rfl⟩)
        (Submodule.starProjection_apply_mem _ _),
      Riesz.shellPotentialProjection_shellForcing_norm_sq_eq hP k e he⟩
  · intro p hp
    let A := 2 * Riesz.euclideanGradientProjectionLpNorm d (ENNReal.ofReal p)
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      linarith
    have hA : A ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num)
        (Riesz.euclideanGradientProjectionLpNorm_lt_top hd h1 ENNReal.ofReal_lt_top).ne
    refine ⟨A.toReal + 1, by positivity, ?_⟩
    intro γ cstar P hP F hF G
    obtain ⟨hG, hb⟩ := Deductions.Riesz.printedProjection hd hP hp F hF
    refine ⟨hG, hb.trans (mul_le_mul_left ?_ _)⟩
    exact (ENNReal.ofReal_toReal hA).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

end SpontaneousStochasticity.BlockExpansion
