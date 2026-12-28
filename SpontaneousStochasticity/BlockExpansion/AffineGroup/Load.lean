module

public import SpontaneousStochasticity.BlockExpansion.AffineGroup.Equation
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import all SpontaneousStochasticity.LocalBlock.FinePairNorm
import SpontaneousStochasticity.LocalBlock.HolderClosure
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The Hölder load at the parent and child normalizations -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.AffineGroup

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing
open Interfaces.Dirmean Interfaces.Blocksetup Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open LocalBlock Algsuperdiff.Section3.Cutoff

private theorem scale_bound {a b c : ℝ} (ha : a ≤ c*b) (hc : 0 ≤ c)
    {X Y : ℝ≥0∞} (hXY : X ≤ Y) (h : ENNReal.ofReal b * Y ≤ 1) :
    ENNReal.ofReal a * X ≤ ENNReal.ofReal c := by
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ha) hXY).trans ?_
  rw [ENNReal.ofReal_mul hc, mul_assoc]
  exact (mul_le_mul_right h _).trans_eq (mul_one _)

theorem top_bounds {m h : ℤ} {β s t R r : ℝ} (hh : 0 ≤ h) (hb : β ≤ 1/4)
    (hs : 0 < s) (ht : 0 < t) (hst : t/s ≤ 6) (hR : β * (h : ℝ) ≤ R)
    (hr : (3 : ℝ)^(-(h : ℝ)/2) ≤ r)
    {U V : Set (Vec d)} (hUV : U ⊆ V) {f : Vec d → ℝ} {F : Vec d → Vec d}
    (htop : holderPairNorm (m+h) β t V f F ≤ 1) :
    ENNReal.ofReal ((3 : ℝ)^(-β*(m : ℝ))) * pairingHolderSeminormOn U (1-β) f ≤
      ENNReal.ofReal ((3 : ℝ)^R) ∧ loadSize m β s U F ≤ ENNReal.ofReal (6*r) := by
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  constructor
  · refine scale_bound ?_ (by positivity) (localBlock_holderSeminorm_restrict hUV _ _)
      ((le_add_right le_rfl).trans htop)
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [hR]
  · unfold loadSize
    refine scale_bound ?_ (by positivity) (localBlock_holderSeminorm_restrict hUV _ _)
      ((le_add_left le_rfl).trans htop)
    have hpow : (3 : ℝ)^((1-β)*(m : ℝ)) ≤ r * (3 : ℝ)^((1-β)*((m+h : ℤ) : ℝ)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by positivity))
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have hh' : 0 ≤ (h : ℝ) := by exact_mod_cast hh
      nlinarith only [mul_le_mul_of_nonneg_right hb hh', hh']
    calc
      _ = t⁻¹ * (t/s * (3 : ℝ)^((1-β)*(m : ℝ))) := by field_simp
      _ ≤ t⁻¹ * (6 * (r * (3 : ℝ)^((1-β)*((m+h : ℤ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hst hpow (by positivity) (by norm_num)) (by positivity)
      _ = _ := by ring

private theorem add_load (m : ℤ) (β : ℝ) {s : ℝ} (hs : 0 < s) (U : Set (Vec d))
    (b : Bool) (F G : Vec d → Vec d) :
    loadSize m β s U (F + (orientation b * s) • G) ≤
      loadSize m β s U F + loadSize m β 1 U G := by
  let c := orientation b * s
  have he : |c| = s := by cases b <;> simp [c, orientation, abs_of_pos hs]
  have hsc : pairingHolderSeminormOn U (1-β) (HilbertVec.ofVec ∘ (c • G)) =
      ENNReal.ofReal s * pairingHolderSeminormOn U (1-β) (HilbertVec.ofVec ∘ G) := by
    have hh : HilbertVec.ofVec ∘ (c • G) = c • (HilbertVec.ofVec ∘ G) := by funext x; rfl
    rw [hh]
    unfold pairingHolderSeminormOn
    simp only [ENNReal.mul_iSup, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
      he, mul_div_assoc, ENNReal.ofReal_mul hs.le]
  have ha : HilbertVec.ofVec ∘ (F + c • G) =
      (HilbertVec.ofVec ∘ F) + (HilbertVec.ofVec ∘ (c • G)) := by funext x; rfl
  unfold loadSize
  rw [ha]
  refine (mul_le_mul_right (localBlock_holderSeminorm_add _ _ _ _) _).trans_eq ?_
  rw [mul_add, hsc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_one, one_mul,
    mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]

private theorem finite_semi {E : Type*} [NormedAddCommGroup E] {U : Set (Vec d)}
    {g : Vec d → E} {β c C : ℝ} (hb : β ≤ 1/4) (hc : 0 < c) (hg : ContinuousOn g (closure U))
    (h : ENNReal.ofReal c * pairingHolderSeminormOn U (1-β) g ≤ ENNReal.ofReal C) :
    pairingHolderSeminormOn (closure U) (1-β) g < ∞ := by
  have ht := h.trans_lt ENNReal.ofReal_lt_top
  rw [mul_comm] at ht
  have hh := ENNReal.lt_top_of_mul_ne_top_left ht.ne (ENNReal.ofReal_pos.mpr hc).ne'
  exact (localBlock_holderSeminorm_closure _ (by linarith only [hb]) g hg hh).trans_lt hh

/-- All choices of the pinning point are controlled by the gauge of a
single outer cube. The weights on both derivatives stay at the cutoff. -/
theorem pinned_load (hsk : smoothSkewStmt) (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : IsKernel ζ) (R : ℝ) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m h : ℤ) (ω : ShellSequence d) (b : Bool)
      (β r : ℝ) (x : Vec d) (V : Set (Vec d)),
      0 ≤ h → 0 ≤ β → β ≤ 1/4 → β*(h : ℝ) ≤ R → (3 : ℝ)^(-(h : ℝ)/2) ≤ r →
      let s := (effectiveDiffusivity P hP m ν : ℝ)
      let t := (effectiveDiffusivity P hP (m+h) ν : ℝ)
      let U := cube x (m+N)
      t/s ≤ 6 → derivativeSize hP ν m h U ω ≤ ENNReal.ofReal r → U ⊆ V →
      ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), ContinuousOn f (closure V) →
        holderPairNorm (m+h) β t V f F ≤ 1 →
        ∀ z ∈ U, loadSize m β s U (recentered hP ν m h ω b f F z) ≤ ENNReal.ofReal (B*r) := by
  obtain ⟨C, hC, hprod⟩ := hsk d hd ζ hζ
  refine ⟨6 + C * 3^N * 3^R, by positivity, ?_⟩
  intro γ cstar P hP ν m h ω b β r x V hh hb hb' hR hr s t U hst hder hUV f F hc htop z hz
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  have ht : 0 < t := (effectiveDiffusivity P hP (m+h) ν).2
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  obtain ⟨hS, hF⟩ := top_bounds hh hb' hs ht hst hR hr hUV htop
  have hSf := finite_semi hb' (by positivity) (hc.mono (closure_mono hUV)) hS
  have hH := increment_smooth hP ν m h ω
  let H := increment hP ν m h ω
  let G := fun y => (f y - f z) • blockColumnDivergence H y
  have hG := (hprod m N x β hb hb' H hH.1 hH.2).1 f hSf z (subset_closure hz)
  have he : recentered hP ν m h ω b f F z = F + (orientation b * s) • G := by
    funext y
    simp only [recentered, G, H, s, Pi.add_apply, Pi.smul_apply, smul_smul]
  rw [he]
  refine (add_load m β hs U b F G).trans ?_
  refine (add_le_add hF (hG.trans (mul_le_mul' (mul_le_mul_right hder _) hS))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Restrict the pinned load to a smaller window and change the
normalizing scale by at most the prescribed width. -/
theorem restrict_load {m j : ℤ} {N : ℕ} (hj : j ≤ m+N)
    {β s B : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/4) (hs : 0 < s)
    {U V : Set (Vec d)} (hUV : U ⊆ V) {F : Vec d → Vec d}
    (hF : loadSize m β s V F ≤ ENNReal.ofReal B) :
    loadSize j β s U F ≤ ENNReal.ofReal (3^N * B) := by
  have he : (1-β)*(j : ℝ) ≤ (N : ℝ) + (1-β)*(m : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (Int.cast_le.mpr hj)
      (by linarith only [hb'] : 0 ≤ 1-β)
    push_cast at hh
    nlinarith only [hh, mul_nonneg hb (Nat.cast_nonneg (α := ℝ) N)]
  have hw : s⁻¹ * (3 : ℝ)^((1-β)*(j : ℝ)) ≤
      3^N * (s⁻¹ * (3 : ℝ)^((1-β)*(m : ℝ))) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) he).trans_eq
        (by rw [Real.rpow_add (by norm_num : (0:ℝ) < 3), Real.rpow_natCast])) (by positivity)
  unfold loadSize at *
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hw)
    (localBlock_holderSeminorm_restrict hUV _ _)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ (3:ℝ)^N)]
  exact mul_le_mul_right hF _

theorem window (hP : ShellLaw d γ cstar P) (hγ : 0 < γ) (ν : Set.Ioi (0 : ℝ))
    (m h : ℤ) (hh : 0 ≤ h) (ω : OmegaReg d γ) (b : Bool)
    {V : Set (Vec d)} (f : H1Function V) (F : Vec d → Vec d)
    {β t B : ℝ} (hb : β ≤ 1/4)
    (hp : PairAt (coeff ν (m+h) b ω.val) (m+h) β t f F)
    (z : Vec d) (j : ℤ) (hU : cube z j ⊆ V)
    (n : ℤ) (hF : loadSize n β (effectiveDiffusivity P hP m ν) (cube z j)
      (recentered hP ν m h ω.val b f.toFun F z) ≤ ENNReal.ofReal B) :
    let dom := Resolvent.killed_openCube_domain z ((3 : ℝ)^j)
    let L := recentered hP ν m h ω.val b f.toFun F z
    Loaded (coeff ν m b ω.val) β (f.restrict dom.isOpen hU) L ∧ ContinuousOn L (closure (cube z j)) := by
  intro dom L
  have hc : ContinuousOn L (closure (cube z j)) :=
    (continuous_recentered hP ν m h ω.val b hp.1 hp.2.1 z).mono (closure_mono hU)
  refine ⟨⟨?_, equation hP hγ ν m h hh ω b f F hp.2.1 hp.2.2.2 z j hU⟩, hc⟩
  have hs : 0 < (effectiveDiffusivity P hP m ν : ℝ) := (effectiveDiffusivity P hP m ν).2
  exact finite_semi hb (by positivity) ((HilbertVec.continuousLinearEquivVec d).symm.continuous.comp_continuousOn hc) hF

end SpontaneousStochasticity.BlockExpansion.AffineGroup
