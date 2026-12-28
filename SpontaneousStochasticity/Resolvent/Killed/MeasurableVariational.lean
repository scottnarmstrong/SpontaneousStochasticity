module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable dependence for a coercive variational equation

A countable dense set of tests detects the dual norm of the residual.
Selecting an approximate solution from a countable dense set and sending
its residual to zero works without a uniform coercivity constant.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Filter MeasureTheory Topology TopologicalSpace

variable {P Z : Type*} [MeasurableSpace P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Jointly measurable residuals on fixed trial and test vectors suffice for
measurability of the solution of a pointwise coercive equation. -/
theorem killed_measurable_variational {R : P → Z → Z → ℝ} {u : P → Z}
    (hm : ∀ z v, Measurable (fun p => R p z v))
    (hform : ∀ p : P, ∃ B : Z →L[ℝ] Z →L[ℝ] ℝ, IsCoercive B ∧
      ∀ z v, R p z v = B (z - u p) v) : Measurable u := by
  classical
  let s := denseSeq Z
  have hs : DenseRange s := denseRange_denseSeq Z
  let tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 0 < tol n := by dsimp [tol]; positivity
  let good (n : ℕ) (p : P) (i : ℕ) : Prop :=
    ∀ j, ‖R p (s i) (s j)‖ ≤ tol n * ‖s j‖
  have hgood (n : ℕ) (p : P) : ∃ i, good n p i := by
    obtain ⟨B, -, hB⟩ := hform p
    have hc : Continuous (fun z : Z => ‖B (z - u p)‖) :=
      (B.continuous.comp (continuous_id.sub continuous_const)).norm
    have hzero : (‖B (u p - u p)‖ : ℝ) = 0 := by rw [sub_self, map_zero, norm_zero]
    have hn : {z : Z | ‖B (z - u p)‖ < tol n} ∈ 𝓝 (u p) :=
      (isOpen_lt hc continuous_const).mem_nhds (show ‖B (u p - u p)‖ < tol n by
        rw [hzero]; exact ht n)
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hs.inter_nhds_nonempty hn
    refine ⟨i, fun j => ?_⟩
    rw [hB]
    exact ((B (s i - u p)).le_opNorm (s j)).trans
      (mul_le_mul_of_nonneg_right hi.le (norm_nonneg _))
  let approx (n : ℕ) (p : P) := s (Nat.find (hgood n p))
  have happ (n : ℕ) : Measurable (approx n) := by
    apply (measurable_of_countable s).comp
    apply measurable_find
    intro i
    change MeasurableSet {p | ∀ j, ‖R p (s i) (s j)‖ ≤ tol n * ‖s j‖}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (hm (s i) (s j)).norm measurable_const
  apply measurable_of_tendsto_metrizable happ
  apply tendsto_pi_nhds.2
  intro p
  obtain ⟨B, ⟨c, hc, hcoer⟩, hB⟩ := hform p
  have hdist (n : ℕ) : ‖approx n p - u p‖ ≤ tol n / c := by
    let w := approx n p - u p
    have htest (v : Z) : ‖B w v‖ ≤ tol n * ‖v‖ := by
      refine hs.induction_on (p := fun v => ‖B w v‖ ≤ tol n * ‖v‖) v ?_ ?_
      · exact isClosed_le (B w).continuous.norm
          (continuous_const.mul continuous_norm)
      · intro j
        have h := Nat.find_spec (hgood n p) j
        rwa [hB] at h
    rcases (norm_nonneg w).eq_or_lt with hz | hz
    · change ‖w‖ ≤ _
      rw [← hz]
      exact div_nonneg (ht n).le hc.le
    · apply (le_div_iff₀ hc).2
      apply (mul_le_mul_iff_right₀ hz).1
      calc
        ‖w‖ * (‖w‖ * c) = c * ‖w‖ * ‖w‖ := by ac_rfl
        _ ≤ B w w := hcoer w
        _ ≤ ‖B w w‖ := le_abs_self _
        _ ≤ ‖w‖ * tol n := (mul_comm (tol n) ‖w‖) ▸ htest w
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero (fun _ => norm_nonneg _) hdist
  simpa only [zero_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const c

end SpontaneousStochasticity.Resolvent
