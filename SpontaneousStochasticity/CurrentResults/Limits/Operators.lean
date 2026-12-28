module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import SpontaneousStochasticity.CurrentResults.Limits.Diagonal
import SpontaneousStochasticity.Yaglom.Surface.Basic

/-! # Operator norm convergence and the order bound for the dissipation -/

public section

namespace SpontaneousStochasticity.CurrentResults.Limits

open Filter ContinuousLinearMap Homogenization Yaglom
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Symmetry of the dissipative part, with the adjoint acting first in the product. -/
theorem dissipation_symmetric (lam : PosReal) (R : H →L[ℝ] H) (x y : H) :
    inner ℝ x (dissipationOperator lam R y) = inner ℝ (dissipationOperator lam R x) y := by
  have he : (dissipationOperator lam R).adjoint = dissipationOperator lam R := by
    simp only [dissipationOperator, map_sub, map_smulₛₗ, map_add, adjoint_adjoint,
      adjoint_comp, starRingEnd_apply, star_trivial, add_comm R.adjoint R]
  rw [← adjoint_inner_left, he]

private theorem tendsto_dissipation {T : PosReal → H →L[ℝ] H} {R : H →L[ℝ] H}
    (lam : PosReal) (ht : Tendsto T rightZero (𝓝 R)) :
    Tendsto (fun ν => dissipationOperator lam (T ν)) rightZero (𝓝 (dissipationOperator lam R)) := by
  have ha : Tendsto (fun ν => (T ν).adjoint) rightZero (𝓝 R.adjoint) :=
    (adjoint.continuous.tendsto R).comp ht
  exact ((ht.add ha).const_smul (1 / 2 : ℝ)).sub ((ht.mul ha).const_smul lam.1)

omit [CompleteSpace H] in
/-- The rate up to viscosity one suffices for convergence on the full
positive right filter. -/
theorem tendsto_of_rate {T : PosReal → H →L[ℝ] H} {R : H →L[ℝ] H}
    {C a : ℝ} (ha : 0 < a) (hr : ∀ ν : PosReal, ν.1 ≤ 1 → ‖T ν - R‖ ≤ C * ν.1 ^ a) :
    Tendsto T rightZero (𝓝 R) := by
  have hv : Tendsto (fun ν : PosReal => ν.1) rightZero (𝓝 0) :=
    (tendsto_rightZero_iff id).mp tendsto_id
  have h := (hv.rpow_const_nhds_zero ha).const_mul C
  rw [mul_zero] at h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h)
  filter_upwards [hv.eventually (gt_mem_nhds zero_lt_one)] with ν hν
  exact hr ν (le_of_lt hν)

/-- Proposition 10.5. Pass both bounds of Lemma 10.4 through the operator
norm limit at zero viscosity. -/
theorem dissipation_limit (hres : loadsResidualsStmt)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (k : OmegaReg d γ) (M : ℕ+) (lam : PosReal)
    {R : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ]
      ScalarL2 (triadicCube d M : Set (Vec d))}
    (ht : Tendsto (fun ν => Smoothrate.smoothrateViscousOperator hg k 0 ((3 : ℝ) ^ M.val) ν lam)
      rightZero (𝓝 R)) :
    DissipationLimit hg k M lam R := by
  let T := fun ν => Smoothrate.smoothrateViscousOperator hg k 0 ((3 : ℝ) ^ M.val) ν lam
  have hD := tendsto_dissipation (T := T) lam ht
  refine ⟨ht, hD, fun x => ?_⟩
  let : rightZero.NeBot := rightZero_neBot
  have hb (ν : PosReal) :
      0 ≤ inner ℝ x (dissipationOperator lam (T ν) x) ∧
      inner ℝ x (dissipationOperator lam (T ν) x) ≤ (4 * lam.1)⁻¹ * ‖x‖ ^ 2 := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := hres d hd γ hg k M lam ν
    exact h x
  have h := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (tendsto_apply hD x)
  exact ⟨ge_of_tendsto' h (fun ν => (hb ν).1), le_of_tendsto' h (fun ν => (hb ν).2)⟩

end SpontaneousStochasticity.CurrentResults.Limits
