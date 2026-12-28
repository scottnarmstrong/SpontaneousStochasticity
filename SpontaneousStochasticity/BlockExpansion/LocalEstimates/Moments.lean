module

public import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Gradient
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Finite sums, measurable representatives and the moment of the multiplier -/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalEstimates

open Homogenization MeasureTheory Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

variable {p A B : ℝ} {X Y : ShellSequence d → ℝ}

theorem moment_mono (h : Moment P p A X) (hab : A ≤ B) : Moment P p B X :=
  h.trans (ENNReal.ofReal_le_ofReal hab)

theorem moment_congr (h : Moment P p A X) (he : X =ᵐ[P.toMeasure] Y) : Moment P p A Y :=
  (eLpNorm_congr_ae he).symm.le.trans h

theorem moment_one (P : ProbabilityMeasure (ShellSequence d)) (hp : 1 ≤ p) :
    Moment P p 1 (fun _ => (1 : ℝ)) := by
  unfold Moment
  rw [eLpNorm_const 1 (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne'
    (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow, mul_one,
    Real.enorm_eq_ofReal zero_le_one]

theorem moment_add (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : Moment P p A X) (hy : Moment P p B Y) :
    Moment P p (A+B) (fun ω => X ω + Y ω) := by
  change eLpNorm (X + Y) _ _ ≤ ENNReal.ofReal (A+B)
  rw [ENNReal.ofReal_add hA hB]
  exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add hx hy)

theorem moment_scale {c : ℝ} (hc : 0 ≤ c) (hx : Moment P p A X) :
    Moment P p (c*A) (fun ω => c * X ω) := by
  change eLpNorm (c • X) _ _ ≤ ENNReal.ofReal (c*A)
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hc, ENNReal.ofReal_mul hc]
  exact mul_le_mul' le_rfl hx

theorem moment_prod {r : ℝ} (h : p.HolderTriple p r) (ha : 0 ≤ A)
    (hx : Moment P p A X) (hy : Moment P p B Y) :
    Moment P r (A*B) (fun ω => X ω * Y ω) := by
  let : (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal r) := h.ennrealOfReal
  change eLpNorm (X • Y) _ _ ≤ ENNReal.ofReal (A*B)
  rw [ENNReal.ofReal_mul ha]
  exact (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := ENNReal.ofReal p) (q := ENNReal.ofReal p)
    (ENNReal.ofReal_pos.mpr h.pos')).trans (mul_le_mul' hx hy)

theorem moment_square (ha : 0 ≤ A) (hx : Moment P 256 A X) :
    Moment P 128 (A^2) (fun ω => X ω ^ 2) := by
  simp only [sq]
  exact moment_prod (by norm_num [Real.holderTriple_iff]) ha hx hx

theorem moment_abs (hx : Moment P p A X) : Moment P p A (fun ω => |X ω|) := by
  have hm := (memLp_iff.mpr (hx.trans_lt ENNReal.ofReal_lt_top)).aestronglyMeasurable
  simpa only [Moment, Real.norm_eq_abs] using (eLpNorm_norm X (p := ENNReal.ofReal p) hm).le.trans hx

theorem moment_sum {ι : Type} [Fintype ι] (hp : 1 ≤ p) (ha : 0 ≤ A)
    {f : ι → ShellSequence d → ℝ} (h : ∀ i, Moment P p A (f i)) :
    Moment P p (Fintype.card ι * A) (fun ω => ∑ i, f i ω) := by
  unfold Moment
  rw [show (fun ω => ∑ i, f i ω) = ∑ i, f i by ext; simp]
  refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  calc
    _ ≤ ∑ _ : ι, ENNReal.ofReal A := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.ofReal_mul' ha, ENNReal.ofReal_natCast]

/-- Choose a measurable representative keeping the prescribed lower bound
even on the exceptional set. -/
theorem measurable_version (hx : Moment P p A X) {b : ℝ} (hb : ∀ ω, b ≤ X ω) :
    ∃ Y, Measurable Y ∧ (∀ ω, b ≤ Y ω) ∧ X =ᵐ[P.toMeasure] Y := by
  have hm := (memLp_iff.mpr (hx.trans_lt ENNReal.ofReal_lt_top)).aestronglyMeasurable
  refine ⟨fun ω => max b (hm.mk X ω), measurable_const.max hm.measurable_mk,
    fun _ => le_max_left _ _, ?_⟩
  filter_upwards [hm.ae_eq_mk] with ω hω
  rw [← hω, max_eq_right (hb ω)]

theorem moment_depth {X : ShellSequence d → ℝ≥0∞} (hm : Measurable X) (ha : 0 ≤ A)
    (hx : ∫⁻ ω, (X ω) ^ (128 : ℕ) ∂P.toMeasure ≤ ENNReal.ofReal A) :
    Moment P 128 (A ^ (1/128 : ℝ)) (fun ω => (X ω).toReal) := by
  unfold Moment
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofReal_ne_top
    hm.ennreal_toReal.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg ha (by norm_num)]
  refine ENNReal.rpow_le_rpow (le_trans (lintegral_mono ?_) hx) (by norm_num)
  intro ω
  dsimp only
  rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ← ENNReal.rpow_natCast]
  push_cast
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by norm_num)

/-- Hölder's inequality with two factors of order 128 gives order 64.
The defect square uses only its moment of order 256. -/
theorem moment_factor {C : ℝ} (hc : 0 < C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : Moment P 128 A X) (hy : Moment P 256 B Y) :
    Moment P 64 (fullFactor d A C B) (fun ω => fullFactor d (X ω) C (Y ω)) := by
  have h₁ := moment_add (by norm_num : (1 : ℝ) ≤ 128) zero_le_one (sq_nonneg B)
    (moment_one P (by norm_num)) (moment_square hb hy)
  have h₂ := moment_prod (by norm_num [Real.holderTriple_iff] : (128 : ℝ).HolderTriple 128 64)
    ha hx (moment_scale (show 0 ≤ C+1 by positivity) h₁)
  unfold fullFactor firstFactor
  simp only [mul_comm _ ((3 : ℝ)^d)]
  exact moment_scale (zero_le_one.trans (one_le_patch d)) (moment_scale (by positivity) h₂)

end SpontaneousStochasticity.BlockExpansion.LocalEstimates
