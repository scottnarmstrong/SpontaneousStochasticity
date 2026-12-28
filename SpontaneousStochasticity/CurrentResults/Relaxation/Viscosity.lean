module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Choosing positive viscosities for the product of two norms -/

public section

namespace SpontaneousStochasticity.CurrentResults.Relaxation

open Filter Yaglom
open scoped ENNReal Topology

/-- The extra term in the numerator keeps the viscosity positive even when
the unscaled residual vanishes. -/
noncomputable def balanced (a b : ℝ≥0∞) {e : ℝ} (he : 0 < e) : PosReal :=
  ⟨(b.toReal + e / (1 + a.toReal)) / (1 + a.toReal), by positivity⟩

private theorem scalar_bound {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 < e) :
    let v := (b + e / (1 + a)) / (1 + a)
    v * a ^ 2 + v⁻¹ * b ^ 2 ≤ 2 * (a * b) + b + e := by
  intro v
  have hd : 0 < 1 + a := by positivity
  have hv : 0 < v := by unfold v; positivity
  have h₁ : v * a ^ 2 ≤ a * b + e := by
    unfold v
    rw [div_mul_eq_mul_div, div_le_iff₀ hd, add_mul, div_mul_eq_mul_div,
      add_comm, ← le_sub_iff_add_le, div_le_iff₀ hd]
    nlinarith only [mul_nonneg ha hb, mul_nonneg (sq_nonneg a) hb, he, mul_nonneg ha he.le]
  have h₂ : v⁻¹ * b ^ 2 ≤ (1 + a) * b := by
    rw [inv_mul_le_iff₀ hv, ← mul_assoc, show v * (1 + a) = b + e / (1 + a) from
      div_mul_cancel₀ _ hd.ne', sq]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hb
  linarith only [h₁, h₂]

/-- At the chosen viscosity the energy exceeds twice the product by at most
the residual norm and the regularizing error. -/
theorem balanced_bound {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {e : ℝ} (he : 0 < e) :
    let v := (balanced a b he).1
    ENNReal.ofReal v * a ^ 2 + (ENNReal.ofReal v)⁻¹ * b ^ 2 ≤
      2 * (a * b) + b + ENNReal.ofReal e := by
  intro v
  have hv : 0 < v := (balanced a b he).2
  have h := ENNReal.ofReal_le_ofReal (scalar_bound (a := a.toReal) (b := b.toReal)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg he)
  change ENNReal.ofReal (v * a.toReal ^ 2 + v⁻¹ * b.toReal ^ 2) ≤ _ at h
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hv.le,
    ENNReal.ofReal_mul (inv_nonneg.mpr hv.le), ENNReal.ofReal_inv_of_pos hv,
    ENNReal.ofReal_add (by positivity) he.le, ENNReal.ofReal_add (by positivity)
    ENNReal.toReal_nonneg, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  simpa only [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb, ENNReal.ofReal_ofNat] using h

/-- The positive errors used to select the viscosities. -/
noncomputable def errorTerm (n : ℕ) : PosReal :=
  ⟨((n : ℝ) + 1)⁻¹, by positivity⟩

theorem errorTerm_tendsto : Tendsto (fun n => (errorTerm n).1) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- Vanishing residuals force the chosen viscosities to vanish, without a
bound on the gradients. -/
theorem balanced_tendsto (a b : ℕ → ℝ≥0∞) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => (balanced (a n) (b n) (errorTerm n).2).1) atTop (𝓝 0) := by
  have hb' : Tendsto (fun n => (b n).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hb
  have h := hb'.add errorTerm_tendsto
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (balanced (a n) (b n) (errorTerm n).2).2.le) (fun n => ?_)
  have hd : 1 ≤ 1 + (a n).toReal := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have he := (errorTerm n).2
  exact (div_le_self (add_nonneg ENNReal.toReal_nonneg
    (div_nonneg he.le (zero_le_one.trans hd))) hd).trans
      (add_le_add_right (div_le_self he.le hd) _)

end SpontaneousStochasticity.CurrentResults.Relaxation
