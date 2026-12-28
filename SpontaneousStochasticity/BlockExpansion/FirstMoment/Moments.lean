module

public import SpontaneousStochasticity.BlockExpansion.FirstMoment.Cell
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Integrability and first moments of the local errors -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.FirstMoment

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing PairingScaling
open Interfaces.Common Interfaces.Contract Interfaces.Dirmean Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The nonnegative upper bound is carried along with the norm estimate. -/
structure Bound (P : ProbabilityMeasure (ShellSequence d)) (p : ℝ≥0∞)
    (f : ShellSequence d → ℝ) (a : ℝ) : Prop where
  pos : 0 ≤ a
  norm : eLpNorm f p P.toMeasure ≤ ENNReal.ofReal a

namespace Bound

variable {p q r : ℝ≥0∞} {a b : ℝ} {f g : ShellSequence d → ℝ}

theorem lower (hf : Bound P p f a) (hq : q ≤ p) : Bound P q f a :=
  ⟨hf.pos, (eLpNorm_le_eLpNorm_of_exponent_le hq).trans hf.norm⟩

theorem add (hf : Bound P p f a) (hg : Bound P p g b) (hp : 1 ≤ p) :
    Bound P p (fun ω => f ω + g ω) (a + b) := by
  refine ⟨add_nonneg hf.pos hg.pos, ?_⟩
  rw [ENNReal.ofReal_add hf.pos hg.pos]
  exact (eLpNorm_add_le (f := f) (g := g) hp).trans (add_le_add hf.norm hg.norm)

theorem const (hp : p ≠ 0) (ha : 0 ≤ a) : Bound P p (fun _ => a) a := by
  refine ⟨ha, ?_⟩
  rw [eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow,
    mul_one, ← ofReal_norm, Real.norm_of_nonneg ha]

theorem scale (hf : Bound P p f a) (hb : 0 ≤ b) :
    Bound P p (fun ω => b * f ω) (b * a) := by
  refine ⟨mul_nonneg hb hf.pos, ?_⟩
  rw [ENNReal.ofReal_mul hb]
  refine (eLpNorm_const_smul_le (c := b) (f := f)).trans ?_
  rw [← ofReal_norm, Real.norm_of_nonneg hb]
  exact mul_le_mul_right hf.norm _

theorem prod (hf : Bound P p f a) (hg : Bound P q g b) (hr : 0 < r)
    [ENNReal.HolderTriple p q r] : Bound P r (fun ω => f ω * g ω) (a * b) := by
  refine ⟨mul_nonneg hf.pos hg.pos, ?_⟩
  rw [ENNReal.ofReal_mul hf.pos]
  exact (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g) (p := p) (q := q) hr).trans
    (mul_le_mul' hf.norm hg.norm)

theorem mean (hf : Bound P 1 f a) :
    Integrable f P.toMeasure ∧ (∫ ω, f ω ∂P.toMeasure) ≤ a := by
  refine ⟨memLp_one_iff_integrable.mp (hf.norm.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  have he := (enorm_integral_le_lintegral_enorm f).trans
    (lintegral_enorm_le_eLpNorm_one.trans hf.norm)
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_le_ofReal_iff hf.pos] at he
  exact (le_abs_self _).trans he

theorem score {X : ShellSequence d → ℝ≥0∞} {ρ : ℝ≥0∞}
    (hm : Measurable X) (hρ : ρ < ∞)
    (he : (∫⁻ ω, (X ω) ^ 4 ∂P.toMeasure) ^ (1 / 4 : ℝ) = ρ) :
    Bound P 2 (fun ω => (X ω).toReal) ρ.toReal := by
  apply lower (p := 4) _ (by norm_num)
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hm.ennreal_toReal.aestronglyMeasurable, ENNReal.ofReal_toReal hρ.ne, ← he,
    ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by norm_num)

private theorem triple {x : ShellSequence d → ℝ} {ρ B : ℝ}
    (hf : Bound P 4 f a) (hg : Bound P 4 g b) (hx : Bound P 2 x ρ) (hB : 0 ≤ B) :
    Bound P 1 (fun ω => B * f ω * g ω * x ω) (B * a * b * ρ) := by
  let : ENNReal.HolderTriple 4 4 2 := by
    have h : (4 : ℝ).HolderTriple 4 2 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
  exact (((hf.scale hB).prod hg (r := 2) (by norm_num))).prod hx (by norm_num)

/-- Two fourth norms and a second norm suffice for every term, including
the product of the two differences. -/
theorem cost_mean {x : ShellSequence d → ℝ} {ρ B T : ℝ}
    (hf : Bound P 4 f a) (hg : Bound P 4 g b) (hx : Bound P 2 x ρ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) :
    Integrable (fun ω => cost B T (f ω) (g ω) (x ω)) P.toMeasure ∧
    (∫ ω, cost B T (f ω) (g ω) (x ω) ∂P.toMeasure) ≤ cost B T a b ρ :=
  ((((triple hf hf hx hT).add (triple hg hf hx hB) le_rfl).add
    (triple hf hg hx hB) le_rfl).add (triple hg hg hx hB) le_rfl).mean

theorem difference {C A E : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (he : 0 ≤ E)
    (hm : Moment P 64 C f) (hg : Moment P 8 E g) :
    Bound P 4 (fun ω => f ω * (A + g ω)) (C * (A + E)) := by
  let : ENNReal.HolderTriple 8 8 4 := by
    have h : (8 : ℝ).HolderTriple 8 4 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
  have hf : Bound P 64 f C := ⟨hc, by simpa only [Moment, ENNReal.ofReal_ofNat] using hm⟩
  have hg' : Bound P 8 g E := ⟨he, by simpa only [Moment, ENNReal.ofReal_ofNat] using hg⟩
  exact (hf.lower (by norm_num : (8 : ℝ≥0∞) ≤ 64)).prod
    ((const (by norm_num) ha).add hg' (by norm_num)) (by norm_num)

theorem affine {C A : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hf : Moment P 16 A f) :
    Bound P 4 (fun ω => f ω * C) (A * C) := by
  have hf' : Bound P 16 f A := ⟨ha, by simpa only [Moment, ENNReal.ofReal_ofNat] using hf⟩
  simpa only [mul_comm C] using (hf'.lower (by norm_num : (4 : ℝ≥0∞) ≤ 16)).scale hc

end Bound

end SpontaneousStochasticity.BlockExpansion.FirstMoment
