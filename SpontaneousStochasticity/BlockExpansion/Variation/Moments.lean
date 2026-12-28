module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Calculus of moment bounds for extended nonnegative quantities -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.Variation

open MeasureTheory Homogenization Grad Pairing Interfaces.Common Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable {p q r A B : ℝ} {X Y : ShellSequence d → ℝ≥0∞}
  {E : Type*} [NormedAddCommGroup E] {f : ShellSequence d → E}

/-- A nonnegative budget for a random majorant. -/
structure Bound (P : ProbabilityMeasure (ShellSequence d)) (p A : ℝ)
    (X : ShellSequence d → ℝ≥0∞) : Prop where
  pos : 0 ≤ A
  le : Moment P p A X

theorem mem {F : Type*} [TopologicalSpace F] [ENorm F] {g : ShellSequence d → F}
    (h : Moment P p A g) : MemLp g (ENNReal.ofReal p) P.toMeasure :=
  memLp_iff.mpr (lt_of_le_of_lt h ENNReal.ofReal_lt_top)

theorem enormBound (hA : 0 ≤ A) (h : Moment P p A f) :
    Bound P p A (fun ω => ‖f ω‖ₑ) :=
  ⟨hA, (eLpNorm_enorm f (mem h).aestronglyMeasurable).trans_le h⟩

namespace Bound

theorem meas (h : Bound P p A X) : AEMeasurable X P.toMeasure :=
  (mem h.le).aestronglyMeasurable.aemeasurable

theorem finite (h : Bound P p A X) (hp : 0 < p) : ∀ᵐ ω ∂P.toMeasure, X ω < ∞ := by
  have hp' := ENNReal.ofReal_pos.mpr hp
  have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp'.ne' ENNReal.ofReal_ne_top (mem h.le)
  rw [ENNReal.toReal_ofReal hp.le] at ht
  filter_upwards [ae_lt_top' (h.meas.pow_const p) (by simpa using ht.ne)] with ω hω
  exact lt_top_iff_ne_top.mpr fun he => by simp [he, ENNReal.top_rpow_of_pos hp] at hω

theorem raise (h : Bound P p A X) (hab : A ≤ B) : Bound P p B X :=
  ⟨h.pos.trans hab, le_trans h.le (ENNReal.ofReal_le_ofReal hab)⟩

theorem lower (h : Bound P p A X) (hq : q ≤ p) : Bound P q A X :=
  ⟨h.pos, (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hq)).trans h.le⟩

theorem dominate (h : Bound P p A X) (hm : AEStronglyMeasurable f P.toMeasure)
    (hf : ∀ᵐ ω ∂P.toMeasure, ‖f ω‖ₑ ≤ X ω) : Moment P p A f :=
  (eLpNorm_mono_enorm_ae (g := X) hm (by simpa using hf)).trans h.le

theorem mono (h : Bound P p A X) (hm : AEMeasurable Y P.toMeasure)
    (hf : ∀ᵐ ω ∂P.toMeasure, Y ω ≤ X ω) : Bound P p A Y :=
  ⟨h.pos, (eLpNorm_mono_enorm_ae (g := X) hm.aestronglyMeasurable
    (by simpa using hf)).trans h.le⟩

theorem add (h : Bound P p A X) (k : Bound P p B Y) (hp : 1 ≤ p) :
    Bound P p (A+B) (fun ω => X ω + Y ω) := by
  refine ⟨add_nonneg h.pos k.pos, ?_⟩
  unfold Moment
  rw [ENNReal.ofReal_add h.pos k.pos]
  exact (eLpNorm_add_le (f := X) (g := Y) (by simpa using ENNReal.ofReal_le_ofReal hp)).trans
    (add_le_add h.le k.le)

theorem scale (h : Bound P p A X) (hb : 0 ≤ B) :
    Bound P p (B*A) (fun ω => ENNReal.ofReal B * X ω) := by
  refine ⟨mul_nonneg hb h.pos, ?_⟩
  unfold Moment
  rw [ENNReal.ofReal_mul hb]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ (g := X) (c := ENNReal.ofReal B)
    (aemeasurable_const.mul h.meas).aestronglyMeasurable
    (.of_forall fun _ => by simp)).trans (mul_le_mul_right h.le _)

theorem const (hp : 0 < p) (ha : 0 ≤ A) :
    Bound P p A (fun _ => ENNReal.ofReal A) := by
  refine ⟨ha, ?_⟩
  unfold Moment
  rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hp).ne' (IsProbabilityMeasure.ne_zero _)]
  simp

theorem real_le (h : Bound P p A X) :
    eLpNorm (fun ω => (X ω).toReal) (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal A := by
  refine (eLpNorm_mono_enorm_ae (g := X) h.meas.ennreal_toReal.aestronglyMeasurable
    (.of_forall fun ω => ?_)).trans h.le
  rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
  simpa using ENNReal.ofReal_toReal_le (a := X ω)

/-- Hölder's inequality, with the exponent identity over the reals. -/
theorem mul (h : Bound P p A X) (k : Bound P q B Y) (hr : p.HolderTriple q r) :
    Bound P r (A*B) (fun ω => X ω * Y ω) := by
  let := hr.ennrealOfReal
  let u := fun ω => (X ω).toReal
  let v := fun ω => (Y ω).toReal
  refine ⟨mul_nonneg h.pos k.pos, ?_⟩
  unfold Moment
  rw [ENNReal.ofReal_mul h.pos]
  refine (eLpNorm_mono_enorm_ae (g := u • v) (h.meas.mul k.meas).aestronglyMeasurable ?_).trans
    ((eLpNorm_smul_le_mul_eLpNorm_of_pos (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
    (ENNReal.ofReal_pos.mpr hr.pos')).trans (mul_le_mul' h.real_le k.real_le))
  filter_upwards [h.finite hr.pos, k.finite hr.symm.pos] with ω hx hy
  simp [u, v, Real.enorm_eq_ofReal (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne,
    ENNReal.ofReal_toReal hy.ne]

theorem sum {ι : Type*} (s : Finset ι) (Z : ι → ShellSequence d → ℝ≥0∞)
    (h : ∀ i, Bound P p A (Z i)) (hp : 1 ≤ p) :
    Bound P p (s.card * A) (fun ω => ∑ i ∈ s, Z i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (const (P := P) (zero_lt_one.trans_le hp) (le_refl (0 : ℝ)))
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, Finset.sum_insert hi]
    rw [add_mul, one_mul, add_comm]
    exact (h i).add ih hp

end Bound

end SpontaneousStochasticity.BlockExpansion.Variation
