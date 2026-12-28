module

public import SpontaneousStochasticity.Model.OmegaReg.NormalizedBounds
public import SpontaneousStochasticity.Statements.Defs.SignInvariant
import Algsuperdiff.Section5.Support.VecGauge

/-! # The sample symmetries preserve the regularity event -/

public section

namespace SpontaneousStochasticity.Model
open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section5.Support
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma : ℝ}

private theorem omegaReg_sqrt_shift (k m : ℕ) (n l : ℤ) :
    Real.sqrt (1 + ((k + m : ℕ) : ℝ) + (n + l).natAbs) ≤
      Real.sqrt (1 + (m : ℝ) + l.natAbs) * Real.sqrt (1 + (k : ℝ) + n.natAbs) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have ha : ((n + l).natAbs : ℝ) ≤ (n.natAbs : ℝ) + l.natAbs := by
    exact_mod_cast Int.natAbs_add_le n l
  have hb : 0 ≤ ((m : ℝ) + l.natAbs) * ((k : ℝ) + n.natAbs) := by positivity
  push_cast
  nlinarith only [ha, hb]

theorem omegaReg_signInvariant : SignInvariant (OmegaReg d gamma) := by
  intro j
  simp only [omegaReg_iff_bounds, ShellField.negateSequence, ShellField.negate_apply,
    ShellField.negate_deriv, ShellField.negate_secondDeriv, norm_neg]

private theorem omegaReg_translate_mem (v : Vec d) {j : ShellSequence d}
    (hj : j ∈ OmegaReg d gamma) : ShellField.translateSequence v j ∈ OmegaReg d gamma := by
  obtain ⟨C, hC, h⟩ := omegaReg_iff_bounds.1 hj
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 + vecNorm v) (one_lt_two : (1 : ℝ) < 2)
  let L : ℝ := Real.sqrt (1 + (m : ℝ))
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  refine omegaReg_iff_bounds.2 ⟨C * L, mul_nonneg hC hL, ?_⟩
  intro k n x hx
  have hvec : vecNorm (x + v) ≤ vecNorm x + vecNorm v := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
    change ‖e (x + v)‖ ≤ ‖e x‖ + ‖e v‖
    rw [map_add]
    exact norm_add_le _ _
  have hxv : vecNorm (x + v) < (2 : ℝ) ^ (k + m) := by
    have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    calc
      vecNorm (x + v) ≤ vecNorm x + vecNorm v := hvec
      _ < (2 : ℝ) ^ k + vecNorm v := add_lt_add_left hx _
      _ ≤ (2 : ℝ) ^ k * (1 + vecNorm v) := by
        rw [mul_add, mul_one]
        exact add_le_add_right (le_mul_of_one_le_left (vecNorm_nonneg _) hk) _
      _ ≤ (2 : ℝ) ^ (k + m) := by rw [pow_add]; gcongr
  have hw (i : ℕ) : omegaRegWeight gamma (k + m) n i ≤ L * omegaRegWeight gamma k n i := by
    have hs := omegaReg_sqrt_shift k m n 0
    simp only [add_zero, Int.natAbs_zero, Nat.cast_zero] at hs
    rw [omegaRegWeight, omegaRegWeight, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  have he (i : ℕ) : C * omegaRegWeight gamma (k + m) n i ≤
      C * L * omegaRegWeight gamma k n i := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw i) hC
  obtain ⟨hv, hd, hh⟩ := h (k + m) n (x + v) hxv
  simpa only [ShellField.translateSequence, ShellField.translate_apply, ShellField.translate_deriv,
    ShellField.translate_secondDeriv] using And.intro (hv.trans (he 0))
      (And.intro (hd.trans (he 1)) (hh.trans (he 2)))

theorem omegaReg_translate_iff (v : Vec d) (j : ShellSequence d) :
    ShellField.translateSequence v j ∈ OmegaReg d gamma ↔ j ∈ OmegaReg d gamma := by
  refine ⟨?_, omegaReg_translate_mem v⟩
  intro hj
  have h := omegaReg_translate_mem (-v) hj
  have he : ShellField.translateSequence (-v) (ShellField.translateSequence v j) = j := by
    funext n
    apply ShellField.ext
    intro x
    simp only [ShellField.translateSequence, ShellField.translate_apply, add_assoc,
      neg_add_cancel, add_zero]
  rwa [he] at h

private theorem omegaReg_dilate_mem (l : ℤ) {j : ShellSequence d}
    (hj : j ∈ OmegaReg d gamma) :
    (fun n : ℤ => ShellField.triadicScale gamma (-l) (j (n + l))) ∈ OmegaReg d gamma := by
  obtain ⟨C, hC, h⟩ := omegaReg_iff_normalized_bounds.1 hj
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((3 : ℝ) ^ l) (one_lt_two : (1 : ℝ) < 2)
  let L : ℝ := Real.sqrt (1 + (m : ℝ) + l.natAbs)
  refine omegaReg_iff_normalized_bounds.2 ⟨C * L, mul_nonneg hC (Real.sqrt_nonneg _), ?_⟩
  intro k n x hx
  have hx' : vecNorm ((3 : ℝ) ^ (n + l) • x) < (2 : ℝ) ^ (k + m) := by
    rw [add_comm n l, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ← smul_smul, vecNorm_smul,
      abs_of_nonneg (by positivity), pow_add, mul_comm ((2 : ℝ) ^ k)]
    exact mul_lt_mul'' hm hx (by positivity) (vecNorm_nonneg _)
  simp only [omegaReg_triadicScale_add, ← neg_add]
  calc
    _ ≤ C * Real.sqrt (1 + ((k + m : ℕ) : ℝ) + (n + l).natAbs) := h (k + m) (n + l) x hx'
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (omegaReg_sqrt_shift k m n l) hC

theorem omegaReg_dilate_iff (l : ℤ) (j : ShellSequence d) :
    (fun n : ℤ => ShellField.triadicScale gamma (-l) (j (n + l))) ∈ OmegaReg d gamma ↔
      j ∈ OmegaReg d gamma := by
  refine ⟨?_, omegaReg_dilate_mem l⟩
  intro h
  have hinv := omegaReg_dilate_mem (-l) h
  simpa only [omegaReg_triadicScale_add, neg_neg, add_neg_cancel, neg_add_cancel, add_assoc, add_zero,
    omegaReg_triadicScale_zero] using hinv

end SpontaneousStochasticity.Model
