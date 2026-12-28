module

public import SpontaneousStochasticity.Deductions.Newton.Main

/-! # The Newtonian divergence lift and its size and Hölder bounds -/

public section

open Homogenization MeasureTheory WithLp Function Set
open scoped ENNReal

namespace SpontaneousStochasticity.Newton

/-- The Newtonian field of a bounded load on a translated triadic cube has the given
weak divergence, belongs to L∞ on the cube, and satisfies both bounds with one dimension-only constant. -/
theorem newtonian_field (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (M : ℤ) (b : Vec d → ℝ),
      let a := (3 : ℝ) ^ M
      let Q := openCube z a
      let F := newtonField z a b
      let μ := volume.restrict Q
      MemLp b ∞ μ →
      (∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        (∫ x in Q, fderiv ℝ φ x (ofLp (F x))) = -(∫ x in Q, b x * φ x)) ∧
      MemLp F ∞ μ ∧
      lpNorm F ∞ μ ≤ C * a * lpNorm b ∞ μ ∧
      ∀ s : ℝ, 0 < s → s < 1 → ∀ x ∈ closure Q, ∀ x' ∈ closure Q,
        (3 : ℝ) ^ (s * (M : ℝ)) * ‖F x - F x'‖ ≤
          (C / (1 - s)) * a * lpNorm b ∞ μ *
            ‖(toLp 2 (x - x') : EuclideanSpace ℝ (Fin d))‖ ^ s :=
  Deductions.Newton.newtonian_field d hd

end SpontaneousStochasticity.Newton
