module

public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Deductions.Invariance.Limit
import SpontaneousStochasticity.Deductions.Invariance.Restart
import SpontaneousStochasticity.Invariance.WholeSpaceL2

/-! # Strongly continuous contraction semigroups on real L² -/

public section

namespace SpontaneousStochasticity.Deductions.Invariance

open Homogenization MarkovProcess MeasureTheory PathResults Set Viscous
open Interfaces.Event Interfaces.Invariance
open scoped ENNReal NNReal

variable {d : ℕ}

/-- At each time the Markov kernel preserves Lebesgue measure. Its L² contraction
extends from compact data by density, with continuity at zero. -/
theorem semigroup_of_invariance {L : Family d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hK : IsStrongMarkovPathFamily L K) (hI : hasDissipationLebesgueInvariance L) :
    ∃! S, isWholeSpacePathSemigroup L S := by
  apply SpontaneousStochasticity.Invariance.diss_whole_space_path_semigroup_of_subinvariant hK
  intro t
  apply le_of_eq
  ext B hB
  let f : Vec d → ℝ≥0∞ := B.indicator 1
  have hf : Measurable f := measurable_const.indicator hB
  change (volume : Measure (Vec d)).bind (K t) B = volume B
  rw [Measure.bind_apply hB (K t).aemeasurable]
  have he (x : Vec d) : (∫⁻ w, f (w t) ∂(L x).toMeasure) = K t x B := by
    calc
      (∫⁻ w, f (w t) ∂(L x).toMeasure) =
          ∫⁻ y, f y ∂((L x).toMeasure.map (ContinuousPath.eval t)) :=
        (lintegral_map hf (ContinuousPath.continuous_eval t).measurable).symm
      _ = K t x B := by rw [hK.2.2.2.1 t x]; exact lintegral_indicator_one hB
  exact (lintegral_congr fun x => (he x).symm).trans
    ((hI t f hf).trans (lintegral_indicator_one hB))

/-- Lemma 8.4(ii). The viscous and inviscid transitions give unique strongly
continuous L² contraction semigroups with the stated Borel representatives. -/
theorem dissInvarianceIi (hV : viscousLawsStmt) (hD : dualityStmt)
    (hSelection : selectionPropStmt) : dissInvarianceIiStmt := by
  have hI := dissInvariance hV hD hSelection
  refine ⟨hI, ?_⟩
  intro d hd γ hg V
  refine ⟨fun j ν => ?_, fun P A hreg L hL j => ?_⟩
  · obtain ⟨K, hK⟩ := ((hV.2 d hd γ hg ν).2 j).1.1
    exact semigroup_of_invariance hK ((hI d hd γ hg).1 j ν)
  · obtain ⟨K, hK⟩ := limit_strongMarkov hV hd hg hL j
    exact semigroup_of_invariance hK ((hI d hd γ hg).2 P A hreg L hL j)

end SpontaneousStochasticity.Deductions.Invariance
