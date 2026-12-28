module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Viscous.Exist.Representative

/-! # Continuous potentials supported on a bounded cube -/

public section

namespace SpontaneousStochasticity.Stopped

open Homogenization MeasureTheory Set

variable {d : ℕ}

theorem stopped_potential_bounded (M : ℕ+) (u : C(Vec d, ℝ))
    (hu : ∀ y ∉ (triadicCube d M : Set (Vec d)), u y = 0) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ y, ‖u y‖ ≤ b := by
  have hcompact : IsCompact (closure (triadicCube d M : Set (Vec d))) :=
    (Viscous.viscousCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)).isBoundedDomain.isBounded.isCompact_closure
  have hs : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact hcompact
      (fun y hy => subset_closure (not_not.mp (mt (hu y) hy)))
  obtain ⟨b, hb⟩ := hs.exists_bound_of_continuous u.continuous
  exact ⟨b, (norm_nonneg (u 0)).trans (hb 0), hb⟩

end SpontaneousStochasticity.Stopped
