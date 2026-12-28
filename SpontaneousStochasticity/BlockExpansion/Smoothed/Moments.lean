module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Moment estimates for extended nonnegative local quantities -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Smoothed

open MeasureTheory Homogenization Grad Interfaces.Common
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

variable {E : Type*} [NormedAddCommGroup E] {p q r A B : ℝ}
  {X Y : ShellSequence d → ℝ≥0∞}

theorem mem {T : Type*} [TopologicalSpace T] [ENorm T] {f : ShellSequence d → T}
    (h : Moment P p A f) : MemLp f (ENNReal.ofReal p) P.toMeasure :=
  memLp_iff.mpr (lt_of_le_of_lt h ENNReal.ofReal_lt_top)

theorem weaken {T : Type*} [TopologicalSpace T] [ContinuousENorm T] {f : ShellSequence d → T}
    (h : Moment P p A f) (hp : q ≤ p) (hA : A ≤ B) : Moment P q B f :=
  (eLpNorm_le_eLpNorm_of_exponent_le (μ := P.toMeasure) (f := f) (ENNReal.ofReal_le_ofReal hp)).trans
    (le_trans h (ENNReal.ofReal_le_ofReal hA))

theorem dominated {T : Type*} [TopologicalSpace T] [ENorm T] {f : ShellSequence d → T}
    (hm : AEStronglyMeasurable f P.toMeasure) (h : Moment P p A X)
    (hle : ∀ᵐ ω ∂P.toMeasure, ‖f ω‖ₑ ≤ X ω) : Moment P p A f :=
  (eLpNorm_mono_enorm_ae (g := X) hm (by simpa only [enorm_eq_self] using hle)).trans h

theorem ofReal_moment {f : ShellSequence d → ℝ}
    (h : Moment P p A f) : Moment P p A (fun ω => ENNReal.ofReal (f ω)) := by
  refine (eLpNorm_mono_enorm_ae (g := f)
    (mem h).aestronglyMeasurable.aemeasurable.ennreal_ofReal.aestronglyMeasurable ?_).trans h
  filter_upwards with ω
  rw [enorm_eq_self, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

theorem scaled (h : Moment P p A X) (hB : 0 ≤ B) :
    Moment P p (B * A) (fun ω => ENNReal.ofReal B * X ω) := by
  unfold Moment
  rw [ENNReal.ofReal_mul hB]
  apply le_trans _ (mul_le_mul' le_rfl h)
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
    (aemeasurable_const.mul (mem h).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  exact ae_of_all _ fun _ => le_rfl

theorem plus (h : Moment P p A X) (k : Moment P p B Y)
    (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Moment P p (A + B) (fun ω => X ω + Y ω) := by
  unfold Moment
  rw [ENNReal.ofReal_add hA hB]
  exact (eLpNorm_add_le (f := X) (g := Y) (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add h k)

private theorem norm_formula (hp : 0 < p) (hm : AEMeasurable X P.toMeasure) :
    eLpNorm X (ENNReal.ofReal p) P.toMeasure = (∫⁻ ω, X ω ^ p ∂P.toMeasure) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [enorm_eq_self]

theorem product (h : Moment P q A X) (k : Moment P r B Y)
    (hp : 0 < p) (hpq : p < q) (hr : 0 < r) (he : 1 / p = 1 / q + 1 / r)
    (hA : 0 ≤ A) : Moment P p (A * B) (fun ω => X ω * Y ω) := by
  have hx := (mem h).aestronglyMeasurable.aemeasurable
  have hy := (mem k).aestronglyMeasurable.aemeasurable
  unfold Moment at *
  rw [norm_formula (X := fun ω => X ω * Y ω) hp (hx.mul hy), ENNReal.ofReal_mul hA]
  rw [norm_formula (hp.trans hpq) hx] at h
  rw [norm_formula hr hy] at k
  exact (ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hp hpq he _ hx hy).trans (mul_le_mul' h k)

theorem finite (h : Moment P p A X) (hp : 0 < p) : ∀ᵐ ω ∂P.toMeasure, X ω < ∞ := by
  have hm := (mem h).aestronglyMeasurable.aemeasurable
  have hi := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hm.aestronglyMeasurable).mp
    (mem h).eLpNorm_lt_top
  simp only [ENNReal.toReal_ofReal hp.le, enorm_eq_self] at hi
  filter_upwards [ae_lt_top' (hm.pow_const p) hi.ne] with ω hω
  exact lt_top_iff_ne_top.mpr fun he => by
    rw [he, ENNReal.top_rpow_of_pos hp] at hω
    exact lt_irrefl _ hω

end SpontaneousStochasticity.BlockExpansion.Smoothed
