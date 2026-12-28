module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Moments
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # A common majorant in the thirty-second moment -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.AffineGroup

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Nonnegative majorants with a deterministic bound on their norm. -/
structure Bound (P : ProbabilityMeasure (ShellSequence d)) (C : ℝ)
    (X : ShellSequence d → ℝ) : Prop where
  constant : 0 ≤ C
  pos : ∀ ω, 0 ≤ X ω
  norm : eLpNorm X 32 P.toMeasure ≤ ENNReal.ofReal C

variable {A B : ℝ} {X Y : ShellSequence d → ℝ}

theorem Bound.one (P : ProbabilityMeasure (ShellSequence d)) :
    Bound P 1 (fun _ => 1) := by
  refine ⟨zero_le_one, fun _ => zero_le_one, ?_⟩
  rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
  simp

theorem Bound.add (hx : Bound P A X) (hy : Bound P B Y) :
    Bound P (A+B) (X+Y) := by
  refine ⟨add_nonneg hx.constant hy.constant, fun ω => add_nonneg (hx.pos ω) (hy.pos ω), ?_⟩
  rw [ENNReal.ofReal_add hx.constant hy.constant]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hx.norm hy.norm)

theorem Bound.scale (hx : Bound P A X) (hB : 0 ≤ B) :
    Bound P (B*A) (B • X) := by
  refine ⟨mul_nonneg hB hx.constant, fun ω => mul_nonneg hB (hx.pos ω), ?_⟩
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hB,
    ENNReal.ofReal_mul hB]
  exact mul_le_mul_right hx.norm _

theorem Bound.sum {ι : Type*} (S : Finset ι) {J : ℕ} (hS : S.card ≤ J)
    {f : ι → ShellSequence d → ℝ} (hA : 0 ≤ A) (hf : ∀ i ∈ S, Bound P A (f i)) :
    Bound P (J*A) (∑ i ∈ S, f i) := by
  refine ⟨by positivity, ?_, ?_⟩
  · intro ω
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun i hi => (hf i hi).pos ω
  · refine (eLpNorm_sum_le (by norm_num)).trans
      ((Finset.sum_le_sum fun i hi => (hf i hi).norm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact mul_le_mul_left (Nat.cast_le.mpr hS) _

theorem abs_bound {a : ℝ} (ha : 0 < a) (hA : 0 ≤ A)
    (hx : Moment P 32 (A*a) X) :
    Bound P A (a⁻¹ • (fun ω => |X ω|)) := by
  have hh : eLpNorm X 32 P.toMeasure ≤ ENNReal.ofReal (A*a) := by
    simpa only [Moment, ENNReal.ofReal_ofNat] using hx
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (hh.trans_lt ENNReal.ofReal_lt_top).ne
  have h : Bound P (A*a) (fun ω => |X ω|) := by
    refine ⟨by positivity, fun ω => abs_nonneg _, ?_⟩
    simpa only [Real.norm_eq_abs] using (eLpNorm_norm (p := 32) X hm).trans_le hh
  simpa only [mul_left_comm a⁻¹, inv_mul_cancel₀ ha.ne', mul_one] using h.scale (inv_pos.mpr ha).le

theorem abs_majorized {a : ℝ} (ha : 0 < a) (X : ShellSequence d → ℝ) (ω : ShellSequence d) :
    X ω ≤ a * (a⁻¹ • (fun ξ => |X ξ|)) ω := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ ha.ne']
  exact le_abs_self _

theorem extended_sum {ι : Type*} (S : Finset ι) {J : ℕ} (hS : S.card ≤ J)
    {f : ι → ShellSequence d → ℝ≥0∞} {a : ℝ} (ha : 0 < a) (hA : 0 ≤ A)
    (hf : ∀ i ∈ S, Moment P 32 (A*a) (f i)) :
    ∃ Z : ShellSequence d → ℝ, Bound P (J*A) Z ∧
      ∀ᵐ ω ∂P.toMeasure, ∑ i ∈ S, f i ω ≤ ENNReal.ofReal (a * Z ω) := by
  let g := ∑ i ∈ S, f i
  have hn : eLpNorm g 32 P.toMeasure ≤ ENNReal.ofReal (J*A*a) := by
    refine (eLpNorm_sum_le (by norm_num)).trans
      ((Finset.sum_le_sum fun i hi => show eLpNorm (f i) 32 P.toMeasure ≤ ENNReal.ofReal (A*a) by
        simpa only [Moment, ENNReal.ofReal_ofNat] using hf i hi).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc (J:ℝ), ENNReal.ofReal_mul (by positivity : 0 ≤ (J:ℝ)),
      ENNReal.ofReal_natCast]
    exact mul_le_mul_left (Nat.cast_le.mpr hS) _
  have ht := hn.trans_lt ENNReal.ofReal_lt_top
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top ht.ne
  have hi := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) ht
  have he : ∀ᵐ ω ∂P.toMeasure, g ω ≠ ∞ := by
    filter_upwards [ae_lt_top' (hm.enorm.pow_const _) hi.ne] with ω hw hw'
    simp [hw'] at hw
  let X := fun ω => (g ω).toReal
  have hx : Moment P 32 (J*A*a) X := by
    unfold Moment
    rw [ENNReal.ofReal_ofNat, ← eLpNorm_ofReal X (Filter.Eventually.of_forall
      fun _ => ENNReal.toReal_nonneg)]
    refine (eLpNorm_congr_ae ?_).trans_le hn
    exact he.mono fun ω hω => ENNReal.ofReal_toReal hω
  refine ⟨_, abs_bound ha (by positivity) hx, ?_⟩
  filter_upwards [he] with ω hw
  have heq : ∑ i ∈ S, f i ω = g ω := (Finset.sum_apply _ _ _).symm
  rw [heq, ← ENNReal.ofReal_toReal hw]
  exact ENNReal.ofReal_le_ofReal (abs_majorized ha X ω)

theorem Bound.fourth (hx : Bound P A X) (hB : 0 ≤ B) (a : ℝ) (ha : 0 ≤ a) :
    Moment P 8 (B*A^4*a) (fun ω => B * ((a*X ω)*X ω^3)) := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (hx.norm.trans_lt ENNReal.ofReal_lt_top).ne
  have hpow : eLpNorm (fun ω => X ω ^ 4) 8 P.toMeasure ≤ ENNReal.ofReal (A^4) := by
    have hh := eLpNorm_norm_rpow (p := 8) X hm (show (0:ℝ) < 4 by norm_num)
    have hX (ω) : ‖X ω‖ = X ω := (Real.norm_eq_abs _).trans (abs_of_nonneg (hx.pos ω))
    norm_num [hX] at hh
    rw [hh, ENNReal.ofReal_pow hx.constant]
    exact pow_le_pow_left' hx.norm _
  have he : (fun ω => B*((a*X ω)*X ω^3)) = (B*a) • (fun ω => X ω ^ 4) := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  unfold Moment
  rw [he, ENNReal.ofReal_ofNat, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_right_comm B, ENNReal.ofReal_mul (by positivity : 0 ≤ B*a)]
  exact mul_le_mul_right hpow _

end SpontaneousStochasticity.BlockExpansion.AffineGroup
