module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Rows
import SpontaneousStochasticity.ABKHomogenization.Size
import SpontaneousStochasticity.Gain.ActiveVariance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coupled contraction from the two block estimates -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory ABKHomogenization Interfaces.Contract
open scoped ENNReal

private theorem log_three_upper : Real.log 3 ≤ 10/9 := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3)).2
  rw [show (10/9 : ℝ) = 1 + 1/9 by norm_num, Real.exp_add]
  have h : (27/10 : ℝ) ≤ Real.exp 1 :=
    (by norm_num : (27/10 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  exact (by norm_num : (3 : ℝ) ≤ 27/10 * (1/9 + 1)).trans
    (mul_le_mul h (Real.add_one_le_exp _) (by norm_num) (Real.exp_pos _).le)

private theorem profile_sq {γ c : ℝ} (hg : 0 < γ) (hc : 0 < c) (m : ℤ) :
    γ * (Real.sqrt (c / γ) * (3 : ℝ) ^ (γ * (m : ℝ))) ^ 2 =
      c * (3 : ℝ) ^ (2 * γ * (m : ℝ)) := by
  rw [mul_pow, Real.sq_sqrt (div_pos hc hg).le,
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
    show γ * (m : ℝ) * (2 : ℕ) = 2 * γ * (m : ℝ) by push_cast; ring]
  field_simp

/-- The variance bounds following Proposition 5.1. The lower bound uses the
active-scale upper estimate for the initial diffusivity. -/
theorem variance_bounds {d : ℕ} {γ c : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m h : ℤ)
    (hg : 0 < γ) (hc : 0 < c) (hh : 0 ≤ h) (hsmall : γ * h ≤ 1)
    (hlo : (1 / 2) * Real.sqrt (c / γ) * (3 : ℝ) ^ (γ * (m : ℝ)) ≤
      (effectiveDiffusivity P hP m ν : ℝ)) :
    let s := (effectiveDiffusivity P hP m ν : ℝ)
    let μ := Compare.comparisonVariance P hP ν m h 0
    μ ≤ 40 * (γ * h) ∧
      (s ≤ 2 * Real.sqrt (c / γ) * (3 : ℝ) ^ (γ * (m : ℝ)) →
        Real.log 3 / 4 * (γ * h) ≤ μ) := by
  intro s μ
  let a := (3 : ℝ) ^ (2 * γ * (m : ℝ))
  let t := Real.sqrt (c / γ) * (3 : ℝ) ^ (γ * (m : ℝ))
  let S := ∑ k ∈ Finset.Ioc (m+0) (m+h), (3 : ℝ) ^ (2 * γ * (k : ℝ))
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  have ht : 0 < t := by unfold t; positivity
  have ha : 0 < a := by unfold a; positivity
  have hr : 0 ≤ (h : ℝ) := by exact_mod_cast hh
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have he : γ * t ^ 2 = c * a := profile_sq hg hc m
  have hb : (3 : ℝ) ^ (2 * γ * (h : ℝ)) ≤ 9 := by
    calc
      _ ≤ (3 : ℝ) ^ ((2 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hsmall])
      _ = 9 := by rw [Real.rpow_natCast]; norm_num
  obtain ⟨hlS, huS⟩ := Gain.comparison_upper_shell_weight_bounds hg m h 0 le_rfl hh
  rw [sub_zero] at hlS huS
  have hS : S ≤ (h : ℝ) * (a * 9) :=
    huS.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb ha.le) hr)
  have hμ : μ = c * Real.log 3 * S / s ^ 2 := by
    change c * Real.log 3 * s ^ (-2 : ℤ) * S = _
    rw [zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_right_comm]
  rw [hμ]
  constructor
  · have hts : t ≤ 2 * s := by
      change 1 / 2 * _ * _ ≤ s at hlo
      unfold t
      linarith only [hlo]
    have ht2 := pow_le_pow_left₀ ht.le hts 2
    apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    calc
      c * Real.log 3 * S ≤ c * Real.log 3 * ((h : ℝ) * (a * 9)) :=
        mul_le_mul_of_nonneg_left hS (mul_pos hc hl).le
      _ ≤ c * (10/9) * ((h : ℝ) * (a * 9)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left log_three_upper hc.le)
          (by positivity)
      _ = 10 * h * (c * a) := by ring
      _ = 10 * h * (γ * t ^ 2) := by rw [he]
      _ ≤ 10 * h * (γ * (2 * s) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht2 hg.le) (by positivity)
      _ = _ := by ring
  · intro hup
    have hst : s ≤ 2 * t := by unfold t; rw [← mul_assoc]; exact hup
    have hs2 := pow_le_pow_left₀ hs.le hst 2
    apply (le_div_iff₀ (sq_pos_of_pos hs)).2
    calc
      _ ≤ Real.log 3 / 4 * (γ * h) * (2 * t) ^ 2 :=
        mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = Real.log 3 * h * (γ * t ^ 2) := by ring
      _ = c * Real.log 3 * ((h : ℝ) * a) := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlS (mul_pos hc hl).le

private theorem width_and_error {b C : ℝ} (hb : 0 < b) (hC : 0 < C) (h₀ : ℤ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ δ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        let r := Real.sqrt γ
        let h := ⌊r⁻¹⌋
        h₀ ≤ h ∧ (1/2 : ℝ) * r⁻¹ ≤ (h : ℝ) ∧ (h : ℝ) ≤ r⁻¹ ∧
          40 * r ≤ 1 ∧ C * γ * Real.sqrt h ≤ b * r / 4 := by
  let N := max 40 (h₀ : ℝ)
  let a := b / (4 * C)
  have hN : 40 ≤ N := le_max_left _ _
  have hn : 0 < N := by linarith only [hN]
  have ha : 0 < a := by unfold a; positivity
  refine ⟨min δ (min (N⁻¹ ^ 2) ((a ^ 2) ^ 2)), by positivity, min_le_left _ _, ?_⟩
  intro γ hg hsmall r h
  have hr : 0 < r := Real.sqrt_pos.2 hg
  have hcap : r ≤ N⁻¹ := (Real.sqrt_le_left (inv_nonneg.mpr hn.le)).2
    (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hn' : N ≤ r⁻¹ := le_inv_of_le_inv₀ hr hcap
  have h40 : 40 * r ≤ 1 := by
    calc
      _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_right (hN.trans hn') hr.le
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have hf : (h : ℝ) ≤ r⁻¹ := Int.floor_le _
  refine ⟨Int.le_floor.mpr ((le_max_right _ _).trans hn'), ?_, hf, h40, ?_⟩
  · have hu : r⁻¹ < (h : ℝ) + 1 := Int.lt_floor_add_one _
    linarith only [hu, hN, hn']
  · have hroot : Real.sqrt r ≤ a := (Real.sqrt_le_left ha.le).2
      ((Real.sqrt_le_left (sq_nonneg a)).2
        (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hmul := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp hroot
    have hp : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
    have he : r ^ 2 = γ := Real.sq_sqrt hg.le
    calc
      C * γ * Real.sqrt h ≤ C * γ * Real.sqrt (r⁻¹) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf) (mul_pos hC hg).le
      _ = C * Real.sqrt r * r := by
        rw [Real.sqrt_inv, ← he]
        field_simp
        rw [Real.sq_sqrt hr.le]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hmul hr.le]

private theorem scaled_sensitivity {d : ℕ} {γ c : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ) :
    cutoffSensitivity P hP m ν =
      |signedDerivative hP m ν| / (effectiveDiffusivity P hP m ν : ℝ) := by
  rw [signedDerivative, abs_mul, abs_of_pos ν.2]
  rfl

private theorem normalize {s t x y μ a E ρ : ℝ}
    (hs : 0 < s) (hρ : 0 ≤ ρ) (hμ : a ≤ μ) (hc : μ ≤ 1) (he : E ≤ a)
    (hgain : |t - (1 + μ) * s| ≤ E * s)
    (hloss : |y - (1 - μ) * x| ≤ E * s * ρ) :
    |y| / t ≤ (1 - a) * (|x| / s) + E * ρ := by
  have hst : s ≤ t := by
    have hu := mul_le_mul_of_nonneg_right (he.trans hμ) hs.le
    linarith only [hu, (abs_le.mp hgain).1]
  have hy : |y| ≤ E * s * ρ + (1 - μ) * |x| := by
    have h := abs_add_le (y - (1 - μ) * x) ((1 - μ) * x)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (sub_nonneg.mpr hc)] at h
    exact h.trans (add_le_add hloss le_rfl)
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hgain) hs
  have hpos : 0 ≤ (1 - a) * (|x| / s) + E * ρ :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr (hμ.trans hc))
      (div_nonneg (abs_nonneg _) hs.le)) (mul_nonneg hE hρ)
  apply (div_le_iff₀ (hs.trans_le hst)).2
  refine hy.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hst hpos))
  rw [add_mul, mul_assoc (1 - a), div_mul_cancel₀ _ hs.ne']
  linarith only [mul_le_mul_of_nonneg_right hμ (abs_nonneg x)]

private theorem weighted_rows {A w a E θ θ' : ℝ} {ρ ρ' : ℝ≥0∞}
    (hA : 1 ≤ A) (hw : 0 ≤ w) (hw' : w ≤ 1/2) (ha : 2 * w * A = a)
    (he : E ≤ w / 4) (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (hρ : ρ < ∞) (hρ' : ρ' < ∞)
    (hfirst : θ' ≤ (1 - a) * θ + E * ρ.toReal)
    (hsecond : ρ'.toReal ≤ A * θ + ρ.toReal / 4) :
    ENNReal.ofReal θ' + ENNReal.ofReal w * ρ' ≤
      ENNReal.ofReal (1 - w) * (ENNReal.ofReal θ + ENNReal.ofReal w * ρ) := by
  have hx : 1 - a + w * A ≤ 1 - w := by
    linarith only [ha, mul_le_mul_of_nonneg_left hA hw]
  have hy : E + w / 4 ≤ (1 - w) * w := by
    linarith only [he, mul_le_mul_of_nonneg_right hw' hw]
  have hr : 0 ≤ ρ.toReal := ENNReal.toReal_nonneg
  have hr' : 0 ≤ ρ'.toReal := ENNReal.toReal_nonneg
  have hreal : θ' + w * ρ'.toReal ≤ (1 - w) * (θ + w * ρ.toReal) := by
    calc
      _ ≤ ((1 - a) * θ + E * ρ.toReal) + w * (A * θ + ρ.toReal / 4) :=
        add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond hw)
      _ = (1 - a + w * A) * θ + (E + w / 4) * ρ.toReal := by ring
      _ ≤ (1 - w) * θ + ((1 - w) * w) * ρ.toReal :=
        add_le_add (mul_le_mul_of_nonneg_right hx hθ) (mul_le_mul_of_nonneg_right hy hr)
      _ = _ := by ring
  have hen := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_add hθ' (mul_nonneg hw hr'), ENNReal.ofReal_mul hw,
    ENNReal.ofReal_toReal hρ'.ne, ENNReal.ofReal_mul (by linarith only [hw'] : 0 ≤ 1 - w),
    ENNReal.ofReal_add hθ (mul_nonneg hw hr), ENNReal.ofReal_mul hw,
    ENNReal.ofReal_toReal hρ.ne] at hen
  exact hen

/-- Proposition 2.4. At every active scale the floor of the inverse square
root of the disorder contracts the weighted sensitivity and local pairing.
The two inputs are Propositions 5.1 and 5.3. -/
theorem contractionStmt (hAdd : addingShellsStmt) (hLocal : localBlockStmt) :
    Interfaces.Contract.contractionStmt := by
  intro d c hc hd R hR
  obtain ⟨C, g₁, hC, hg₁, hcap, add⟩ := hAdd d c hc hd R hR
  obtain ⟨A, h₀, g₂, hA, hh₀, hg₂, _, localRow⟩ := hLocal d c hc hd R hR
  obtain ⟨g₃, hg₃, _, size⟩ := effectiveDiffusivity_size d c hc
  let a := Real.log 3 / 8
  let b := a / (2 * A)
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have ha' : a ≤ 1 := by unfold a; linarith only [log_three_upper]
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hb : 0 < b := div_pos ha (by positivity)
  have hb' : b ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2 * A)).2
    (by linarith only [ha', hA])
  have hb1 : b ≤ 1 := by linarith only [hb']
  obtain ⟨γ₀, hg₀, hlim, width⟩ :=
    width_and_error hb hC h₀ (lt_min hg₁ (lt_min hg₂ hg₃))
  refine ⟨b, γ₀, hb, hb1, hg₀, hlim.trans ((min_le_left _ _).trans hcap), ?_⟩
  intro γ hg hsmall
  let r := Real.sqrt γ
  let h := ⌊r⁻¹⌋
  let w := b * r
  have hr : 0 < r := Real.sqrt_pos.2 hg
  obtain ⟨hmin, hhalf, hmax, h40, hcost⟩ := width γ hg hsmall
  have hh : 1 ≤ h := hh₀.trans hmin
  have hw : w ≤ r := mul_le_of_le_one_left hr.le hb1
  have hw0 : 0 ≤ w := (mul_pos hb hr).le
  have hw' : w ≤ 1 / 2 := hw.trans (by linarith only [h40])
  have hwa : 2 * w * A = a * r := by
    unfold w b
    field_simp
  have hcost' : C * γ * Real.sqrt h ≤ a * r := by
    change C * γ * Real.sqrt h ≤ w / 4 at hcost
    linarith only [hcost, hwa, hw0, mul_le_mul_of_nonneg_left hA hw0]
  have hγh : γ * h ≤ r := by
    calc
      _ ≤ γ * r⁻¹ := mul_le_mul_of_nonneg_left hmax hg.le
      _ = r := by rw [← Real.sq_sqrt hg.le]; change r ^ 2 * r⁻¹ = r; field_simp
  have hγh' : r / 2 ≤ γ * h := by
    have he : γ * r⁻¹ = r := by
      rw [← Real.sq_sqrt hg.le]
      change r ^ 2 * r⁻¹ = r
      field_simp
    linarith only [he, mul_le_mul_of_nonneg_left hhalf hg.le]
  refine ⟨h, w, (mul_le_mul_of_nonneg_right hb' (inv_nonneg.mpr hr.le)).trans hhalf,
    hmax, le_rfl, hw, ?_⟩
  intro P hP ν m hm
  have hγ := hsmall.trans hlim
  have hγ' := hγ.trans (min_le_right _ _)
  obtain ⟨_, _, _, _, hgain, hloss⟩ :=
    add γ hg (hγ.trans (min_le_left _ _)) P hP ν m h hh hmax
  obtain ⟨hρ, hρ', hrow⟩ :=
    localRow γ hg (hγ'.trans (min_le_left _ _)) P hP ν m h hmin hmax
  obtain ⟨_, _, hlo, hup⟩ := size γ hg (hγ'.trans (min_le_right _ _)) P hP m ν
  obtain ⟨hU, hL⟩ := variance_bounds hP ν m h hg hc (le_trans (by decide : (0 : ℤ) ≤ 1) hh)
    (hγh.trans (by linarith only [h40])) hlo
  let μ := Compare.comparisonVariance P hP ν m h 0
  have hl : a * r ≤ μ := by
    refine le_trans ?_ (hL (hup hm))
    unfold a
    linarith only [mul_le_mul_of_nonneg_left hγh' (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le]
  have hu : μ ≤ 1 :=
    hU.trans ((mul_le_mul_of_nonneg_left hγh (by norm_num : (0 : ℝ) ≤ 40)).trans h40)
  have hθ (j : ℤ) : 0 ≤ cutoffSensitivity P hP j ν :=
    div_nonneg (mul_nonneg ν.2.le (abs_nonneg _)) (effectiveDiffusivity P hP j ν).2.le
  apply weighted_rows hA hw0 hw' hwa hcost (hθ m) (hθ (m+h)) hρ hρ' _ hrow
  rw [scaled_sensitivity, scaled_sensitivity]
  exact normalize (effectiveDiffusivity P hP m ν).2 ENNReal.toReal_nonneg hl hu hcost' hgain hloss

end SpontaneousStochasticity.BlockExpansion
