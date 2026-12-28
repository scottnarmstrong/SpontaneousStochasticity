module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
import SpontaneousStochasticity.CurrentResults.Gradient.Cells
import SpontaneousStochasticity.CurrentResults.Gradient.Projection
import SpontaneousStochasticity.CurrentResults.Gradient.Duality

/-! # Proposition 2.13. Local gradient estimates for arbitrary boundary values -/

public section

namespace SpontaneousStochasticity.CurrentResults

open Gradient
open scoped ENNReal

/-- Proposition 2.13, deterministic estimates. Control on unit and smaller
cells suffices for both the local sum and the negative Sobolev bound. -/
theorem gradientBounds : gradientBoundsStmt := by
  intro d hd a ha ha'
  let : NeZero d := ⟨by omega⟩
  let I := {s : ℝ // 0 < s ∧ s < 1 - a / 2}
  choose B hB using fun s : I =>
    negative_gradient d ha ha' (θ := 1 - s.val)
      (by linarith only [s.property.2]) (by linarith only [s.property.1])
  let C (s : ℝ) := if h : 0 < s ∧ s < 1 - a / 2 then B ⟨s, h⟩ else 0
  refine ⟨max 1 (Real.sqrt (d : ℝ)), C, by positivity, ?_, ?_⟩
  · intro s
    dsimp only [C]
    split
    · exact (hB _).1
    · exact le_rfl
  intro γ hg k ν M K hK hc v j
  refine ⟨(projection_bound hK ha ha' hc v j 0).1, cell_sum hK ha ha' hc v j, ?_⟩
  intro s hs hs'
  have h : 0 < s ∧ s < 1 - a / 2 := ⟨hs, hs'⟩
  have hb := (hB ⟨s, h⟩).2 hg k ν M hK hc v j
  dsimp only [C]
  rw [dite_eq_left h, ← neg_sub (1 : ℝ) s]
  exact hb

/-- Proposition 2.13. On the common event for the cell costs, one sequence
of factors gives both gradient estimates for both signs, all cubes and every
viscosity in each closed dyadic interval. -/
theorem localGradient (h : gradientFactorsStmt) : localGradientStmt := by
  intro d hd
  let I := {a : ℝ // 0 < a ∧ a ≤ 1 / 2}
  choose A B hAB using fun a : I => gradientBounds d hd a.val a.property.1 a.property.2
  let C (a : ℝ) := if ha : 0 < a ∧ a ≤ 1 / 2 then A ⟨a, ha⟩ else 0
  let D (a : ℝ) := if ha : 0 < a ∧ a ≤ 1 / 2 then B ⟨a, ha⟩ else 0
  refine ⟨C, D, ?_, ?_, ?_⟩
  · intro a
    dsimp only [C]
    split
    · exact (hAB _).1
    · exact le_rfl
  · intro a s
    dsimp only [D]
    split
    · exact (hAB _).2.1 s
    · exact le_rfl
  intro c hc
  obtain ⟨g, hg⟩ := h d hd c hc
  refine ⟨g, ?_⟩
  intro γ hγ P hP
  obtain ⟨E, hm, hp, hreg, hf⟩ := hg γ hγ P hP
  refine ⟨E, hm, hp, hreg, ?_⟩
  intro k hk a δ ha ha' hδ
  obtain ⟨hgood, hcontrol⟩ := hf k hk a δ ha ha' hδ
  refine ⟨_, rfl, hgood, ?_⟩
  intro i ν hlo hhi rev M
  have had : 0 < a ∧ a ≤ 1 / 2 := ⟨hγ.1.trans ha, ha'⟩
  dsimp only [C, D]
  rw [dite_eq_left had, dite_eq_left had]
  refine (hAB ⟨a, had⟩).2.2 γ _ _ ν M _ ?_ (hcontrol i ν hlo hhi rev M)
  apply one_le_mul_of_one_le_of_one_le
  · exact Real.one_le_rpow (by norm_num) (by positivity)
  · exact ENNReal.toReal_one.symm.trans_le
      (ENNReal.toReal_mono (hgood.1 i).2.ne (hgood.1 i).1)

end SpontaneousStochasticity.CurrentResults
