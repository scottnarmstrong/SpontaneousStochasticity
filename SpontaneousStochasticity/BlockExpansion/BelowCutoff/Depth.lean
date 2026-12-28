module

public import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Regularity
import all SpontaneousStochasticity.Energy.DepthMoments
import all SpontaneousStochasticity.Blocksetup.HolderMomentBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Uniform exponential moments for the two choices of depth -/

public section

namespace SpontaneousStochasticity.BlockExpansion.BelowCutoff

open Homogenization MeasureTheory Filter Interfaces.Common
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ} {γ cstar R : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem moment_mul {X Y : ShellSequence d → ℝ} {p q A B : ℝ} (h : p.HolderTriple p q)
    (hA : 0 ≤ A) (hx : Moment P p A X) (hy : Moment P p B Y) :
    Moment P q (A*B) (fun ω => X ω * Y ω) :=
  Blocksetup.blocksetup_moment_product h hA hx hy

theorem moment_scale {X : ShellSequence d → ℝ} {p A C : ℝ}
    (hC : 0 ≤ C) (hx : Moment P p A X) :
    Moment P p (C*A) (fun ω => C * X ω) :=
  Blocksetup.blocksetup_moment_const_mul hC hx

theorem moment_sum {ι : Type*} [Fintype ι] {X : ι → ShellSequence d → ℝ} {A : ℝ}
    (hX : ∀ i, Moment P 32 A (X i)) :
    Moment P 32 (Fintype.card ι * A) (fun ω => ∑ i, X i ω) := by
  unfold Moment
  simp_rw [← Finset.sum_apply]
  refine (eLpNorm_sum_le (by norm_num : 1 ≤ ENNReal.ofReal 32)).trans ?_
  refine (Finset.sum_le_sum (fun i _ => hX i)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]

private theorem tail_moment {A T : ℝ} (hR : 0 < R)
    (hrate : 64 * T * Real.log 3 < A ^ 2 / R) :
    ∃ B : ℝ, 0 < B ∧ ∀ {γ : ℝ}, 0 < γ → ∀ {P : ProbabilityMeasure (ShellSequence d)}
      (X : ShellSequence d → ℕ), Measurable X →
      (∀ k : ℕ, P.toMeasure {ω | k ≤ X ω} ≤
        ENNReal.ofReal (R * Real.exp (-((A * Real.sqrt γ)^2 * ((k : ℝ) - R)) / (R * γ)))) →
      ∀ t : ℝ, t ≤ T → Moment P 128 B (fun ω => (3 : ℝ) ^ (t * (X ω : ℝ) / 2)) := by
  let a := A ^ 2 / R
  let C := R * Real.exp (a * R)
  obtain ⟨B, hB, H⟩ := Energy.energy_exponential_moment_of_tail (C := C)
    (mul_nonneg hR.le (Real.exp_nonneg _)) hrate
  refine ⟨B ^ (1/128 : ℝ), by positivity, ?_⟩
  intro γ hγ P X hX ht t hT
  let N := fun ω => (X ω : ℕ∞)
  have hN : Measurable N := (measurable_of_countable (fun n : ℕ => (n : ℕ∞))).comp hX
  have htail (k : ℕ) : P.toMeasure {ω | (k : ℕ∞) ≤ N ω} ≤
      ENNReal.ofReal (C * Real.exp (-a * (k : ℝ))) := by
    simp only [N, ENat.natCast_le_natCast]
    refine (ht k).trans_eq ?_
    have he : -((A * Real.sqrt γ)^2 * ((k : ℝ) - R)) / (R * γ) = a * R + -a * k := by
      unfold a
      rw [mul_pow, Real.sq_sqrt hγ.le]
      field_simp
      ring
    rw [he, Real.exp_add, ← mul_assoc]
  have hi := H P.toMeasure N hN htail
  let M := fun ω => (3 : ℝ) ^ (t * (X ω : ℝ) / 2)
  have hm : Measurable M :=
    (measurable_of_countable (fun n : ℕ => (3 : ℝ) ^ (t * (n : ℝ) / 2))).comp hX
  unfold Moment
  rw [ENNReal.ofReal_ofNat, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num)
    (by norm_num) hm.aestronglyMeasurable, show (128 : ℝ≥0∞).toReal = 128 by norm_num,
    ← ENNReal.ofReal_rpow_of_nonneg hB.le (by norm_num)]
  refine ENNReal.rpow_le_rpow (le_trans (lintegral_mono ?_) hi) (by norm_num)
  intro ω
  dsimp only [M]
  rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _) (by norm_num),
    ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  simp only [N, ENat.toNat_natCast]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  calc
    _ = 64 * t * Real.log 3 * X ω := by ring
    _ ≤ _ := by gcongr

/-- At exponent 1 − A√γ the depth tail has rate A²/R. Its exponential
moment of order 128 is uniform for all weights up to T. -/
theorem depth [NeZero d] (hreg : isCutoffPairingRegularityConstant d cstar R)
    {A T : ℝ} (hA : R ≤ A) (hrate : 64 * T * Real.log 3 < A ^ 2 / R) :
    ∃ B g : ℝ, 0 < B ∧ 0 < g ∧ g ≤ 1/32 ∧ R * Real.sqrt g ≤ 1/4 ∧
    ∀ {γ : ℝ}, 0 < γ → γ ≤ g →
    ∀ {P : ProbabilityMeasure (ShellSequence d)}, ShellLaw d γ cstar P →
    ∀ (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (z : Vec d) (t : ℝ), t ≤ T →
    ∃ X : ShellSequence d → ℕ,
      Moment P 128 B (fun ω => (3 : ℝ) ^ (t * (X ω : ℝ) / 2)) ∧
      ∀ᵐ ω ∂P.toMeasure, Interior R (A * Real.sqrt γ) ν r z (X ω) ω := by
  obtain ⟨g, hg, hg32, hcap, H⟩ := regularity hreg
  obtain ⟨_, _, _, _, _, hR, _⟩ := hreg
  have hR' := zero_lt_one.trans_le hR
  have ha := hR'.trans_le hA
  obtain ⟨B, hB, HB⟩ := tail_moment (d := d) hR' hrate
  let δ := (2 * A)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨B, min g (δ^2), hB, by positivity, (min_le_left _ _).trans hg32,
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hR'.le).trans hcap, ?_⟩
  intro γ hγ hsmall P hP ν r z t ht
  have hs := Real.sqrt_le_sqrt (le_min_iff.mp hsmall).2
  rw [Real.sqrt_sq hδ.le] at hs
  have hb : A * Real.sqrt γ < 1 := by
    refine (mul_le_mul_of_nonneg_left hs ha.le).trans_lt ?_
    unfold δ
    field_simp
    linarith
  obtain ⟨X, hX, htail, hi⟩ := H hP hγ (le_min_iff.mp hsmall).1 ν r z _
    (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _)) hb
  exact ⟨X, HB hγ X hX htail t ht, hi⟩

end SpontaneousStochasticity.BlockExpansion.BelowCutoff
