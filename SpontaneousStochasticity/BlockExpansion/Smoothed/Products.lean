module

public import SpontaneousStochasticity.BlockExpansion.Smoothed.Difference
import SpontaneousStochasticity.BlockExpansion.Smoothed.Moments

/-! # Products in the first step of the expansion -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Smoothed

open MeasureTheory Homogenization Grad Interfaces.Common
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

variable {X Y : ShellSequence d → ℝ≥0∞} {A B C K p t : ℝ}

private theorem sum_bound (h : Moment P p (A*t) X) (k : Moment P p (B*t) Y)
    (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    Moment P p ((A+B)*t) (fun ω => X ω + Y ω) := by
  rw [add_mul]
  exact plus h k hp (mul_nonneg hA ht) (mul_nonneg hB ht)

private theorem scale_bound (h : Moment P p (A*t) X) (hB : 0 ≤ B) :
    Moment P p ((B*A)*t) (fun ω => ENNReal.ofReal B * X ω) := by
  rw [mul_assoc]
  exact scaled h hB

private theorem times_initial (h : Moment P 96 (A*t) X) (k : Moment P 32 B Y)
    (hA : 0 ≤ A) (ht : 0 ≤ t) :
    Moment P 24 ((A*B)*t) (fun ω => X ω * Y ω) := by
  rw [mul_right_comm A]
  exact product h k (by norm_num) (by norm_num) (by norm_num) (by norm_num) (mul_nonneg hA ht)

private theorem penalty {D : ShellSequence d → ℝ} (h : Moment P 384 A D) (hA : 0 ≤ A) :
    Moment P 192 (1 + A*A)
      (fun ω => 1 + ENNReal.ofReal (D ω) * ENNReal.ofReal (D ω)) := by
  have h1 : Moment P 192 1 (fun _ => (1 : ℝ≥0∞)) := by
    unfold Moment
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _), measure_univ,
      ENNReal.one_rpow, mul_one, enorm_eq_self, ENNReal.ofReal_one]
  exact plus h1 (product (ofReal_moment h) (ofReal_moment h) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hA) (by norm_num) zero_le_one (by positivity)

/-- Keep the order 32 input until after multiplying the derivative by
the quadratic defect. The two higher factors together have order 96. -/
theorem source_moments (d : ℕ) {A B C K U : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hK : 0 < K) (hU : 0 < U) :
    ∃ L J : ℝ, 0 < L ∧ 0 < J ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} {hP : ShellLaw d γ cstar P}
      (b : Expansion hP) (β : ℝ) (ζ : Vec d → ℝ) (D : ShellSequence d → ℝ) (a r : ℝ),
      0 ≤ a → a ≤ 1 → a ≤ r →
      Moment P 32 A (initial b β) → Moment P 384 (B*a) D →
      Moment P 192 (U*a) (gauge b) → Moment P 96 (U*r) (supValue b) →
      AEStronglyMeasurable (load b β) P.toMeasure →
      AEStronglyMeasurable (source b ζ) P.toMeasure →
      (∀ᵐ ω ∂P.toMeasure,
        load b β ω ≤ ENNReal.ofReal (K*3^5) * (gauge b ω * initial b β ω) ∧
        ‖source b ζ ω‖ₑ ≤
          ENNReal.ofReal (C * ratio d) * (ENNReal.ofReal (D ω) * initial b β ω) +
          ENNReal.ofReal C * ((1 + ENNReal.ofReal (D ω) * ENNReal.ofReal (D ω)) * load b β ω) +
          ENNReal.ofReal K * ((gauge b ω + supValue b ω) * initial b β ω)) →
      Moment P 24 (L*a) (load b β) ∧ Moment P 24 (J*r) (source b ζ) := by
  let T := K*3^5
  let L := T * (U*A)
  let J₁ := C * ratio d * (B*A)
  let J₂ := C * (T * (((1+B*B)*U)*A))
  let J₃ := K * ((U+U)*A)
  have ht : 0 < T := by unfold T; positivity
  have hl : 0 < L := by unfold L; positivity
  have h₁ : 0 < J₁ := by unfold J₁; have := ratio_pos d; positivity
  have h₂ : 0 < J₂ := by unfold J₂; positivity
  have h₃ : 0 < J₃ := by unfold J₃; positivity
  refine ⟨L, J₁+J₂+J₃, hl, by positivity, ?_⟩
  intro γ cstar P hP b β ζ D a r ha ha1 har hZ hD hG hS hm hn hp
  have hr := ha.trans har
  have hG' := weaken hG (by norm_num : (96 : ℝ) ≤ 192) le_rfl
  have hload := scale_bound (times_initial hG' hZ hU.le ha) ht.le
  refine ⟨dominated hm hload (hp.mono fun _ h => h.1), ?_⟩
  have hD' := ofReal_moment (weaken hD (by norm_num : (96 : ℝ) ≤ 384) le_rfl)
  have hfirst := scale_bound (times_initial hD' hZ hB.le ha)
    (mul_nonneg hC.le (ratio_pos d).le)
  have hpen := penalty (weaken hD le_rfl (mul_le_of_le_one_right hB.le ha1)) hB.le
  have hprod := product (p := 96) hpen hG (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by positivity)
  rw [← mul_assoc (1+B*B)] at hprod
  have hsecond := scale_bound (scale_bound (times_initial hprod hZ (by positivity) ha)
    ht.le) hC.le
  have hnew := sum_bound (weaken hG' le_rfl (mul_le_mul_of_nonneg_left har hU.le))
    hS (by norm_num) hU.le hU.le hr
  have hthird := scale_bound (times_initial hnew hZ (by positivity) hr) hK.le
  have hsum := sum_bound hfirst hsecond (by norm_num) h₁.le h₂.le ha
  have hsum' := weaken hsum le_rfl (mul_le_mul_of_nonneg_left har (add_pos h₁ h₂).le)
  apply dominated hn (sum_bound hsum' hthird (by norm_num) (add_pos h₁ h₂).le h₃.le hr)
  filter_upwards [hp] with ω ho
  refine ho.2.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl ho.1).trans_eq ?_)
  unfold T
  ac_rfl

/-- After applying the local gradient estimate, Hölder with exponents
48 and 24 gives the sixteenth moment of the solution size. -/
theorem size_moment {hP : ShellLaw d γ cstar P} (b : Expansion hP)
    (β : ℝ) (ζ : Vec d → ℝ) (M D : ShellSequence d → ℝ)
    {A B C L G a r : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hL : 0 < L) (hG : 0 < G) (ha : 0 ≤ a) (har : a ≤ r)
    (hZ : Moment P 32 A (initial b β)) (hD : Moment P 384 (B*a) D) (hM : Moment P 64 C M)
    (hF : Moment P 24 (L*a) (load b β))
    (hX : Moment P 24 (G*r) (fun ω => spatialL2 (b.Q 4) (averaged b ζ ω)))
    (hm : AEStronglyMeasurable (b.Y β 3 b.w b.dw (b.load b.v)) P.toMeasure)
    (hp : ∀ᵐ ω ∂P.toMeasure,
      b.Y β 3 b.w b.dw (b.load b.v) ω ≤ ENNReal.ofReal (M ω) *
        (spatialL2 (b.Q 4) (averaged b ζ ω) +
          ENNReal.ofReal (D ω) * initial b β ω + load b β ω)) :
    Moment P 16 ((C * (G+B*A+L))*r) (b.Y β 3 b.w b.dw (b.load b.v)) := by
  have hD' := ofReal_moment (weaken hD (by norm_num : (96 : ℝ) ≤ 384)
    (mul_le_mul_of_nonneg_left har hB.le))
  have hr := ha.trans har
  have hE := times_initial hD' hZ hB.le hr
  have hsum := sum_bound (sum_bound hX hE (by norm_num) hG.le (by positivity) hr)
    (weaken hF le_rfl (mul_le_mul_of_nonneg_left har hL.le)) (by norm_num) (by positivity) hL.le hr
  have hM' := ofReal_moment (weaken hM (by norm_num : (48 : ℝ) ≤ 64) le_rfl)
  rw [mul_assoc C]
  exact dominated hm (product hM' hsum (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hC.le) hp

end SpontaneousStochasticity.BlockExpansion.Smoothed
