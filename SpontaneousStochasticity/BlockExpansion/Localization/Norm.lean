module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.Energy.Kernels
import SpontaneousStochasticity.LocalBlock.HolderClosure
import all SpontaneousStochasticity.LocalBlock.FinePairNorm
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Changing scale and centering the smooth load -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Localization

open MeasureTheory Homogenization Pairing LocalBlock Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {m h : ℤ} {s t β R : ℝ}

private theorem weight (hh : 0 ≤ h) (hs : 0 < s) (ht : 0 < t)
    (hts : t ≤ 6 * s) (hb : β ≤ 1/4) (m : ℤ) :
    s⁻¹ * (3 : ℝ) ^ ((1-β) * (m : ℝ)) ≤
      (6 * (3 : ℝ) ^ (-(h : ℝ)/2)) *
        (t⁻¹ * (3 : ℝ) ^ ((1-β) * ((m+h : ℤ) : ℝ))) := by
  have ha : s⁻¹ ≤ 6 * t⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ht, inv_mul_le_iff₀ hs, mul_comm]
    exact hts
  have he : (3 : ℝ) ^ ((1-β) * (m : ℝ)) ≤ (3 : ℝ) ^ (-(h : ℝ)/2) *
      (3 : ℝ) ^ ((1-β) * ((m+h : ℤ) : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (show β ≤ 1/2 by linarith)
      (show 0 ≤ (h : ℝ) by exact_mod_cast hh)]
  exact (mul_le_mul ha he (by positivity) (by positivity)).trans_eq (by ring)

private theorem restrict_pair {U V : Set (Vec d)} (hUV : U ⊆ V)
    (hh : 0 ≤ h) (hs : 0 < s) (ht : 0 < t) (hts : t ≤ 6 * s)
    (hb : β ≤ 1/4) (hr : β * (h : ℝ) ≤ R)
    {f : Vec d → ℝ} {F : Vec d → Vec d} (hn : holderPairNorm (m+h) β t V f F ≤ 1) :
    ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) * pairingHolderSeminormOn U (1-β) f ≤
        ENNReal.ofReal ((3 : ℝ) ^ R) ∧
    loadSize m β s U F ≤ ENNReal.ofReal (6 * (3 : ℝ) ^ (-(h : ℝ)/2)) := by
  unfold holderPairNorm at hn
  constructor
  · have he : (3 : ℝ) ^ (-β * (m : ℝ)) ≤
        (3 : ℝ) ^ R * (3 : ℝ) ^ (-β * ((m+h : ℤ) : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith only [hr]
    have ha := ENNReal.ofReal_le_ofReal he
    rw [ENNReal.ofReal_mul (by positivity)] at ha
    refine (mul_le_mul' ha (localBlock_holderSeminorm_restrict hUV (1-β) f)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_right ((le_add_right le_rfl).trans hn) _).trans_eq (mul_one _)
  · have ha := ENNReal.ofReal_le_ofReal (weight hh hs ht hts hb m)
    rw [ENNReal.ofReal_mul (show 0 ≤ 6 * (3 : ℝ) ^ (-(h : ℝ)/2) by positivity)] at ha
    unfold loadSize
    refine (mul_le_mul' ha (localBlock_holderSeminorm_restrict hUV (1-β) (HilbertVec.ofVec ∘ F))).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_right ((le_add_left le_rfl).trans hn) _).trans_eq (mul_one _)

private theorem load_add {U : Set (Vec d)} (hs : 0 < s) (adj : Bool) (m : ℤ) (β : ℝ)
    (F D : Vec d → Vec d) :
    loadSize m β s U (F + (orientation adj * s) • D) ≤
      loadSize m β s U F + loadSize m β 1 U D := by
  let c := orientation adj * s
  have hc : |c| = s := by cases adj <;> simp [c, orientation, abs_of_pos hs]
  have hev : HilbertVec.ofVec ∘ (F + c • D) =
      (HilbertVec.ofVec ∘ F) + c • (HilbertVec.ofVec ∘ D) := by
    funext x
    exact (map_add (HilbertVec.ofVecL d) (F x) (c • D x)).trans
      (congrArg (_ + ·) (map_smul (HilbertVec.ofVecL d) c (D x)))
  have he : pairingHolderSeminormOn U (1-β) (c • (HilbertVec.ofVec ∘ D)) =
      ENNReal.ofReal s * pairingHolderSeminormOn U (1-β) (HilbertVec.ofVec ∘ D) := by
    unfold pairingHolderSeminormOn
    simp only [ENNReal.mul_iSup, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
      hc, mul_div_assoc, ENNReal.ofReal_mul hs.le]
  unfold loadSize
  rw [hev]
  refine (mul_le_mul_right (localBlock_holderSeminorm_add _ _ _ _) _).trans ?_
  rw [mul_add, he, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_right_comm, inv_mul_cancel₀ hs.ne', inv_one]

/-- Proposition 5.3. On any included cube the old load decays with the
block width. The recentering term costs the derivative gauge times the
side length in units of the lower scale. -/
theorem local_bounds (hsk : smoothSkewStmt) (hd : 2 ≤ d) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m h : ℤ) (s t β : ℝ), 0 ≤ h → 0 < s → 0 < t → t ≤ 6 * s →
    0 ≤ β → β ≤ 1/4 → β * (h : ℝ) ≤ R →
    ∀ (i : ℕ) (y : Vec d) (V : Set (Vec d)), cube y (m+i) ⊆ V →
    ∀ H : Vec d → Mat d, ContDiff ℝ 2 H → (∀ x, (H x).transpose = -H x) →
    ∀ (adj : Bool) (f : Vec d → ℝ) (F : Vec d → Vec d), ContinuousOn f (closure V) →
      holderPairNorm (m+h) β t V f F ≤ 1 →
      let U := cube y (m+i)
      let L := fun x => F x + (orientation adj * s * (f x - f y)) • blockColumnDivergence H x
      (ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) * pairingHolderSeminormOn U (1-β) f ≤
        ENNReal.ofReal ((3 : ℝ) ^ R)) ∧
      loadSize m β s U L ≤ ENNReal.ofReal (6 * (3 : ℝ) ^ (-(h : ℝ)/2)) +
        ENNReal.ofReal (C * 3 ^ i) * forcingHolderGauge m 1 U H := by
  obtain ⟨ζ, hζ⟩ := Energy.exists_block_radial_kernel d
  obtain ⟨C, hC, hprod⟩ := hsk d hd ζ hζ
  refine ⟨C * (3 : ℝ) ^ R, by positivity, ?_⟩
  intro m h s t β hh hs ht hts hb hb' hr i y V hUV H hH hk adj f F hf hn U L
  obtain ⟨ha, hp⟩ := restrict_pair hUV hh hs ht hts hb' hr hn
  have hfin : pairingHolderSeminormOn U (1-β) f < ∞ := by
    have hh' := ha.trans_lt ENNReal.ofReal_lt_top
    rw [mul_comm] at hh'
    exact ENNReal.lt_top_of_mul_ne_top_left hh'.ne (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  have hc := (localBlock_holderSeminorm_closure (1-β) (by linarith only [hb']) f
    (hf.mono (closure_mono hUV)) hfin).trans_lt hfin
  have hy : y ∈ closure U := by
    apply subset_closure
    dsimp only [U, cube]
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have he := (hprod m i y β hb hb' H hH hk).1 f hc y hy
  let D := fun x => (f x - f y) • blockColumnDivergence H x
  have heq : L = F + (orientation adj * s) • D := by
    funext x
    simp only [L, D, Pi.add_apply, Pi.smul_apply, mul_smul]
  refine ⟨ha, ?_⟩
  rw [heq]
  refine (load_add hs adj m β F D).trans (add_le_add hp (he.trans ?_))
  refine (mul_le_mul_right ha _).trans_eq ?_
  rw [mul_right_comm C, ENNReal.ofReal_mul (show 0 ≤ C * 3 ^ i by positivity)]
  ac_rfl

/-- Uniform control of the recentered pair norm on a fine window. -/
theorem fine_norm (hsk : smoothSkewStmt) (hd : 2 ≤ d) (R : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m h : ℤ) (s t β : ℝ), 0 ≤ h → 0 < s → 0 < t → t ≤ 6 * s →
    0 ≤ β → β ≤ 1/4 → β * (h : ℝ) ≤ R →
    ∀ (y : Vec d) (V : Set (Vec d)), cube y (m+1) ⊆ V →
    ∀ H : Vec d → Mat d, ContDiff ℝ 2 H → (∀ x, (H x).transpose = -H x) →
    ∀ (adj : Bool) (f : Vec d → ℝ) (F : Vec d → Vec d), ContinuousOn f (closure V) →
      holderPairNorm (m+h) β t V f F ≤ 1 →
      let U := cube y (m+1)
      let L := fun x => F x + (orientation adj * s * (f x - f y)) • blockColumnDivergence H x
      holderPairNorm m β s U f L ≤ ENNReal.ofReal A * (1 + forcingHolderGauge m 1 U H) := by
  obtain ⟨C, hC, hbound⟩ := local_bounds hsk hd R
  let A := (3 : ℝ) ^ R + 6 + C * 3
  refine ⟨A, by unfold A; positivity, ?_⟩
  intro m h s t β hh hs ht hts hb hb' hr y V hUV H hH hk adj f F hf hn U L
  obtain ⟨ha, hp⟩ := hbound m h s t β hh hs ht hts hb hb' hr 1 y V hUV H hH hk adj f F hf hn
  refine (add_le_add ha hp).trans ?_
  rw [← add_assoc, mul_add, mul_one, pow_one]
  refine add_le_add ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hu : (3 : ℝ) ^ (-(h : ℝ)/2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by linarith only [show 0 ≤ (h : ℝ) by exact_mod_cast hh])
    unfold A
    linarith only [hu, hC]
  · unfold A
    exact le_add_of_nonneg_left (by positivity)

end SpontaneousStochasticity.BlockExpansion.Localization
