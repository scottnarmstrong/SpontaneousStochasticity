module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Countable reduction of parameter suprema and viscosity squares -/

public section

namespace SpontaneousStochasticity.UniformRates.Suprema

open scoped ENNReal

variable {X T : Type*} [MeasurableSpace X] [TopologicalSpace T]

/-- A pointwise supremum of measurable tests can be taken on a countable
dense set when the tests are lower semicontinuous in their parameter. -/
theorem measurable_sup [TopologicalSpace.SeparableSpace T] {F : X → T → ℝ≥0∞}
    (hm : ∀ t, Measurable (fun x => F x t))
    (hc : ∀ x, LowerSemicontinuous (F x)) :
    Measurable (fun x => ⨆ t, F x t) := by
  convert measurable_iSup_of_lowerSemicontinuous (f := fun t x => F x t) hm hc using 1
  funext x
  rw [iSup_apply]

/-- Restrict both viscosity parameters to the same set. Separability of the
subspace includes any allowed endpoints, even isolated ones. -/
theorem measurable_square [SecondCountableTopology T] (A : T → Prop)
    (F : X → T → T → ℝ≥0∞)
    (hm : ∀ s t, Measurable (fun x => F x s t))
    (hc : ∀ x, LowerSemicontinuous (fun p : T × T => F x p.1 p.2)) :
    Measurable (fun x => ⨆ s, ⨆ t, ⨆ _ : A s, ⨆ _ : A t, F x s t) := by
  let G (x : X) (p : Subtype A × Subtype A) := F x p.1.1 p.2.1
  have he (x : X) : (⨆ s, ⨆ t, ⨆ _ : A s, ⨆ _ : A t, F x s t) = ⨆ p, G x p := by
    refine le_antisymm (iSup_le fun s => iSup_le fun t => iSup_le fun hs =>
      iSup_le fun ht => le_iSup (G x) (⟨s, hs⟩, ⟨t, ht⟩)) ?_
    exact iSup_le fun p => le_iSup_of_le p.1.1 (le_iSup_of_le p.2.1
      (le_iSup_of_le p.1.2 (le_iSup_of_le p.2.2 le_rfl)))
  simp_rw [he]
  let : SecondCountableTopology (Subtype A) := inferInstanceAs (SecondCountableTopology {t | A t})
  refine measurable_sup (F := G) (fun p => hm p.1.1 p.2.1) fun x => ?_
  exact (hc x).comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

end SpontaneousStochasticity.UniformRates.Suprema
