module

public import SpontaneousStochasticity.Statements.Defs.AnnealedPathLaw
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Chain.Annealed

/-! # The common exit carrier and restrictions of the annealed law -/

public section

namespace SpontaneousStochasticity.TailsTheorem

open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal

/-- Restricting the sample variable to a sign-invariant full-measure set
preserves the locally uniform limit characterization. -/
theorem tails_restrict_limit_family {d : ℕ} {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    {A B : Set (ShellSequence d)} (hBA : B ⊆ A) {hAr : A ⊆ OmegaReg d gamma}
    {L : A → Vec d → PathLaw d}
    {viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P viscous A hAr L)
    (hBsign : SignInvariant B) (hBmeas : MeasurableSet B) (hBfull : P.toMeasure B = 1) :
    IsInviscidLimitFamily P viscous B (hBA.trans hAr) (fun j : B => L ⟨j.1, hBA j.2⟩) :=
  ⟨hBsign, hBmeas, hBfull, fun j => hL.2.2.2 ⟨j.1, hBA j.2⟩⟩

/-- A measurable full sample subtype projects to the original probability law. -/
theorem tails_full_subtype_map {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    {A : Set (ShellSequence d)} (hA : MeasurableSet A) (hfull : P.toMeasure A = 1) :
    (P.toMeasure.comap ((↑) : A → ShellSequence d)).map Subtype.val = P.toMeasure := by
  rw [map_comap_subtype_coe hA, Measure.restrict_eq_self_of_ae_mem
    ((mem_ae_iff_prob_eq_one hA).mpr hfull)]

/-- The probability measures on two nested full subtypes agree under inclusion. -/
private theorem tails_measurePreserving_inclusion {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    {A B : Set (ShellSequence d)} (hBA : B ⊆ A)
    (hA : MeasurableSet A) (hAfull : P.toMeasure A = 1)
    (hB : MeasurableSet B) (hBfull : P.toMeasure B = 1) :
    MeasurePreserving (Set.inclusion hBA)
      (P.toMeasure.comap ((↑) : B → ShellSequence d))
      (P.toMeasure.comap ((↑) : A → ShellSequence d)) := by
  have hm : Measurable (Set.inclusion hBA) := measurable_subtype_coe.subtype_mk
  refine ⟨hm, (MeasurableEmbedding.subtype_coe hA).map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hm]
  exact (tails_full_subtype_map P hB hBfull).trans (tails_full_subtype_map P hA hAfull).symm

/-- The mixture is unchanged when the sample is restricted to a measurable
full-measure subtype within its original carrier. -/
theorem tails_annealed_restrict {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    {A B : Set (ShellSequence d)} (hBA : B ⊆ A)
    (hA : MeasurableSet A) (hAfull : P.toMeasure A = 1)
    (hB : MeasurableSet B) (hBfull : P.toMeasure B = 1)
    {L : A → Vec d → PathLaw d}
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    (hLB : @Measurable _ _ inferInstance (borel (PathLaw d))
      (Function.uncurry (fun j : B => L (Set.inclusion hBA j)))) :
    annealedPathLaw P hA hAfull L hL =
      annealedPathLaw P hB hBfull (fun j : B => L (Set.inclusion hBA j)) hLB := by
  apply Subtype.ext
  apply Measure.ext
  intro G hG
  change (annealedPathLaw P hA hAfull L hL).toMeasure G =
    (annealedPathLaw P hB hBfull (fun j : B => L (Set.inclusion hBA j)) hLB).toMeasure G
  rw [Chain.chain_annealed_apply P hA hAfull hL hG, Chain.chain_annealed_apply P hB hBfull hLB hG]
  have hi : MeasurableEmbedding (Set.inclusion hBA) :=
    ⟨fun _ _ h => Subtype.ext (congrArg ((↑) : A → ShellSequence d) h), measurable_inclusion hBA,
      fun _ hu => MeasurableSet.image_inclusion hBA hB hu⟩
  exact ((tails_measurePreserving_inclusion P hBA hA hAfull hB hBfull).lintegral_comp_emb hi
    (fun j : A => (L j 0).toMeasure G)).symm

end SpontaneousStochasticity.TailsTheorem
