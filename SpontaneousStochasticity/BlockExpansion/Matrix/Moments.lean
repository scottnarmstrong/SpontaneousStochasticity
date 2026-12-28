module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Moments
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Moment estimates for nonnegative multipliers in the cell comparison -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Matrix

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

variable {p q : ℝ≥0∞} {A B : ℝ} {X Y : ShellSequence d → ℝ}

/-- A nonnegative real multiplier with an explicit moment bound. -/
structure Bound (P : ProbabilityMeasure (ShellSequence d)) (p : ℝ≥0∞)
    (C : ℝ) (X : ShellSequence d → ℝ) : Prop where
  pos : 0 ≤ C
  nn : ∀ ω, 0 ≤ X ω
  norm : eLpNorm X p P.toMeasure ≤ ENNReal.ofReal C

theorem Bound.mem (h : Bound P p A X) : MemLp X p P.toMeasure :=
  memLp_iff.mpr (h.norm.trans_lt ENNReal.ofReal_lt_top)

theorem Bound.lower (h : Bound P p A X) (hle : q ≤ p) : Bound P q A X :=
  ⟨h.pos,h.nn,(eLpNorm_le_eLpNorm_of_exponent_le hle).trans h.norm⟩

theorem Bound.enlarge (h : Bound P p A X) (hle : A ≤ B) : Bound P p B X :=
  ⟨h.pos.trans hle,h.nn,h.norm.trans (ENNReal.ofReal_le_ofReal hle)⟩

theorem Bound.add (hx : Bound P p A X) (hy : Bound P p B Y) (hp : 1 ≤ p) :
    Bound P p (A+B) (fun ω => X ω + Y ω) := by
  refine ⟨add_nonneg hx.pos hy.pos,fun ω => add_nonneg (hx.nn ω) (hy.nn ω),?_⟩
  rw [ENNReal.ofReal_add hx.pos hy.pos]
  exact (eLpNorm_add_le hp).trans (add_le_add hx.norm hy.norm)

theorem Bound.scale (hx : Bound P p A X) (hb : 0 ≤ B) :
    Bound P p (B*A) (fun ω => B * X ω) := by
  refine ⟨mul_nonneg hb hx.pos,fun ω => mul_nonneg hb (hx.nn ω),?_⟩
  change eLpNorm (B • X) p P.toMeasure ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hb, ENNReal.ofReal_mul hb]
  exact mul_le_mul_right hx.norm _

theorem Bound.mul (hx : Bound P p A X) (hy : Bound P p B Y)
    (r : ℝ≥0∞) (hr : 0 < r) (he : r+r = p) :
    Bound P r (A*B) (fun ω => X ω * Y ω) := by
  let : p.HolderTriple p r := by
    constructor
    rw [← he, ← two_mul, ← two_mul, ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inl (by norm_num)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
      (by norm_num), one_mul]
  refine ⟨mul_nonneg hx.pos hy.pos,fun ω => mul_nonneg (hx.nn ω) (hy.nn ω),?_⟩
  rw [ENNReal.ofReal_mul hx.pos]
  exact (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := X) (f := Y) (p := p) (q := p)
    hr).trans (mul_le_mul' hx.norm hy.norm)

theorem Bound.one (P : ProbabilityMeasure (ShellSequence d)) (hp : p ≠ 0) :
    Bound P p 1 (fun _ => 1) := by
  refine ⟨zero_le_one,fun _ => zero_le_one,?_⟩
  rw [eLpNorm_const _ hp (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one, enorm_one,
    ENNReal.ofReal_one]

theorem Bound.abs (ha : 0 ≤ A) (hx : eLpNorm X p P.toMeasure ≤ ENNReal.ofReal A) :
    Bound P p A (fun ω => |X ω|) := by
  refine ⟨ha,fun _ => abs_nonneg _,?_⟩
  simpa only [Real.norm_eq_abs] using (eLpNorm_norm X
    (aestronglyMeasurable_of_eLpNorm_ne_top (hx.trans_lt ENNReal.ofReal_lt_top).ne)).trans_le hx

theorem Bound.real {Z : ShellSequence d → ℝ≥0∞} (ha : 0 ≤ A) (hp : 1 ≤ p)
    (hz : eLpNorm Z p P.toMeasure ≤ ENNReal.ofReal A) :
    Bound P p A (fun ω => (Z ω).toReal) ∧ ∀ᵐ ω ∂P.toMeasure, Z ω < ∞ := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (hz.trans_lt ENNReal.ofReal_lt_top).ne
  have hf := (eLpNorm_le_eLpNorm_of_exponent_le hp).trans_lt (hz.trans_lt ENNReal.ofReal_lt_top)
  rw [eLpNorm_one_eq_lintegral_enorm hm] at hf
  have hfin : ∀ᵐ ω ∂P.toMeasure, Z ω < ∞ :=
    ae_lt_top' hm.aemeasurable (by simpa only [enorm_eq_self] using hf.ne)
  refine ⟨⟨ha,fun _ => ENNReal.toReal_nonneg,?_⟩,hfin⟩
  rw [← eLpNorm_ofReal _ (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact (eLpNorm_congr_ae (hfin.mono fun _ h => ENNReal.ofReal_toReal h.ne)).trans_le hz

theorem Bound.dominate (hx : Bound P p A X) (hy : AEStronglyMeasurable Y P.toMeasure)
    (h : ∀ᵐ ω ∂P.toMeasure, |Y ω| ≤ X ω) :
    eLpNorm Y p P.toMeasure ≤ ENNReal.ofReal A :=
  (eLpNorm_mono_ae_real hy (g := X) h).trans hx.norm

theorem integral_abs_le {f : ShellSequence d → ℝ} (ha : 0 ≤ A) (hp : 1 ≤ p)
    (hf : eLpNorm f p P.toMeasure ≤ ENNReal.ofReal A) :
    (∫ ω, |f ω| ∂P.toMeasure) ≤ A := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (hf.trans_lt ENNReal.ofReal_lt_top).ne
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_enorm hm, ← eLpNorm_one_eq_lintegral_enorm hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans hf)).trans_eq (ENNReal.toReal_ofReal ha)

end SpontaneousStochasticity.BlockExpansion.Matrix
