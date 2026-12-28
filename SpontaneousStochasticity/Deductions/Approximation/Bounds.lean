module

public import SpontaneousStochasticity.Deductions.Approximation.Representatives
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Exit bounds uniform over a convergent sequence of positive viscosities -/

public section

namespace SpontaneousStochasticity.Deductions.Approximation

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

def ExitBounds (V : ℕ → Family d) : Prop :=
  ∃ A C c : ℝ, 0 < A ∧ 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (z : Vec d) (r S : ℝ), 0 < r → 1 ≤ S → ‖z‖ ≤ S^2 → r ≤ S^2 →
    ∀ T : ℝ≥0, 0 < T → ∀ x ∈ openCube z (r/3),
      (V n x).toMeasure.real {w | ContinuousPath.exitTime (openCube z r) w ≤ (T : ℝ≥0∞)} ≤
        A * S ^ C * Real.exp (-(c * r * Real.sqrt (T : ℝ)⁻¹ / S))

private theorem simplify_exit {C m M B ν σ S r t : ℝ}
    (hC : 1 ≤ C) (hm : 0 < m) (hmν : m ≤ ν) (hνM : ν ≤ M) (hB : 0 < B)
    (hσ : 0 ≤ σ) (hb : σ ≤ B * S) (hS : 1 ≤ S) (hr : 0 < r) (ht : 0 < t) :
    Real.exp 1 * (C * (1 + σ / ν) ^ C *
      Real.exp (-(r * Real.sqrt (ν * t⁻¹)) / (C * (ν + σ)))) ≤
    (Real.exp 1 * C * (1 + B / m) ^ C) * S ^ C *
      Real.exp (-(Real.sqrt m / (C * (M + B)) * r * Real.sqrt t⁻¹ / S)) := by
  have hν := hm.trans_le hmν
  have hM := hν.trans_le hνM
  have hS' : 0 < S := by linarith
  have hC' : 0 < C := by linarith
  have hp : (1 + σ / ν) ^ C ≤ ((1 + B / m) * S) ^ C := by
    apply Real.rpow_le_rpow (by positivity) _ hC'.le
    have hh := div_le_div₀ (by positivity : 0 ≤ B * S) hb hm hmν
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    exact add_le_add hS hh
  rw [Real.mul_rpow (by positivity) hS'.le] at hp
  rw [← mul_assoc, ← mul_assoc, mul_assoc (Real.exp 1 * C) ((1 + B / m) ^ C)]
  apply mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) _ (by positivity) (by positivity)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_le_neg_iff, Real.sqrt_mul hν.le]
  calc
    _ = r * (Real.sqrt m * Real.sqrt t⁻¹) / (C * ((M + B) * S)) := by
      field_simp
    _ ≤ _ := by
      apply div_le_div₀ (by positivity) _ (by positivity) _
      · gcongr
      gcongr
      rw [add_mul]
      exact add_le_add (hνM.trans (le_mul_of_one_le_right hM.le hS)) hb

/-- A convergent sequence in the positive half line stays in a compact
viscosity interval, including its initial terms. -/
theorem viscosity_bounds {ν : Ioi (0 : ℝ)} {a : ℕ → Ioi (0 : ℝ)}
    (ha : Tendsto a atTop (𝓝 ν)) :
    ∃ m M : ℝ, 0 < m ∧ ∀ n, m ≤ (a n).val ∧ (a n).val ≤ M := by
  have hc := ha.isCompact_insert_range
  have hn : (insert ν (range a)).Nonempty := ⟨ν, mem_insert _ _⟩
  obtain ⟨l, _, hl⟩ := hc.exists_isMinOn hn continuous_subtype_val.continuousOn
  obtain ⟨u, _, hu⟩ := hc.exists_isMaxOn hn continuous_subtype_val.continuousOn
  exact ⟨l, u, l.property, fun n => ⟨hl (subset_insert _ _ (mem_range_self n)),
    hu (subset_insert _ _ (mem_range_self n))⟩⟩

theorem uniform_exits (hc : containmentStmt) (hd : 2 ≤ d)
    {H : ℕ → SmoothStream d} {k : CoeffField d} (hH : Controlled H k)
    {ν : Ioi (0 : ℝ)} {a : ℕ → Ioi (0 : ℝ)} (ha : Tendsto a atTop (𝓝 ν))
    {V : ℕ → Family d} (hV : ∀ n, SmoothOccupations (H n) (a n) (V n)) :
    ExitBounds V := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨m, M, hm, ha'⟩ := viscosity_bounds ha
  obtain ⟨B, hB, hosc⟩ := oscillation_growth hH
  obtain ⟨C, hC, h⟩ := exit_estimate hc hd
  have hM := hm.trans_le ((ha' 0).1.trans (ha' 0).2)
  have hC' : 0 < C := by linarith
  refine ⟨Real.exp 1 * C * (1 + (B * 2) / m) ^ C, C, Real.sqrt m / (C * (M + B * 2)),
    by positivity, hC', by positivity, ?_⟩
  intro n z r S hr hS hz hR T hT x hx
  refine (h _ _ _ (hV n) z r hr T hT x hx).trans
    (simplify_exit hC hm (ha' n).1 (ha' n).2 (by positivity)
      ENNReal.toReal_nonneg ?_ hS hr hT)
  apply (hosc n z r hr).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB.le
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

variable {V : ℕ → Family d}

/-- At large radii the square-root growth leaves exponential decay in
the square root of the side length, even for moving centers. -/
theorem ExitBounds.large (h : ExitBounds V) {T : ℝ≥0} (hT : 0 < T)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ n z, ‖z‖ ≤ r → ∀ x ∈ openCube z (r/3),
      (V n x).toMeasure.real {w | ContinuousPath.exitTime (openCube z r) w ≤ (T : ℝ≥0∞)} ≤ ε := by
  obtain ⟨A, C, c, _, _, hc, h⟩ := h
  have ht : 0 < (T : ℝ) := hT
  have hl := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C
    (c * Real.sqrt (T : ℝ)⁻¹) (by positivity)).comp Real.tendsto_sqrt_atTop).const_mul A
  rw [mul_zero] at hl
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl.eventually (gt_mem_nhds he)] with r hr hε
  intro n z hz x hx
  have hpos : 0 < r := by linarith
  have heq := Real.sq_sqrt hpos.le
  refine (h n z r (Real.sqrt r) hpos (Real.one_le_sqrt.mpr hr) (by rwa [heq])
    heq.ge T hT x hx).trans ?_
  rw [mul_assoc A, show -(c * r * Real.sqrt (T : ℝ)⁻¹ / Real.sqrt r) =
    -(c * Real.sqrt (T : ℝ)⁻¹) * Real.sqrt r by
      field_simp
      rw [Real.sq_sqrt hpos.le]]
  exact le_of_lt hε

end SpontaneousStochasticity.Deductions.Approximation
