module

public import SpontaneousStochasticity.BlockExpansion.FirstMoment.Cell

/-! # Constants and group counts in the first moment estimate -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.FirstMoment

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing PairingScaling
open Interfaces.Common Interfaces.Contract Interfaces.Dirmean Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

noncomputable abbrev gain (d : ℕ) (k : ℤ) := (3 : ℝ) ^ (-(d : ℝ) * k / 2)
noncomputable abbrev decay (l : ℤ) := (3 : ℝ) ^ (-l)
noncomputable abbrev small (γ : ℝ) (h : ℤ) := Real.sqrt γ + (3 : ℝ) ^ (-(h : ℝ) / 2)
noncomputable abbrev freeze (d : ℕ) (B : ℝ) := (2 * d + 1 : ℝ) * B

theorem small_nonneg (γ : ℝ) (h : ℤ) : 0 ≤ small γ h := by unfold small; positivity

theorem small_le {h : ℤ} (hg : γ ≤ 1/32) (hh : 0 ≤ h) : small γ h ≤ 2 := by
  have h1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr (hg.trans (by norm_num))
  have h2 : (3 : ℝ) ^ (-(h : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      have : 0 ≤ (h : ℝ) := by exact_mod_cast hh
      linarith)
  unfold small
  linarith

theorem decay_le {l : ℤ} (hl : 2 ≤ l) : decay l ≤ 1 := by
  simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
    (show -l ≤ 0 by omega)

private theorem square_split {a δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 2) (u v : ℝ) :
    (u*a + v*δ)^2 ≤ 2*u^2*a + 4*v^2*δ := by
  have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ha ha') (sq_nonneg u)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' hd) (sq_nonneg v)
  linarith only [sq_nonneg (u*a - v*δ), h1, h2]

/-- Separate the square of the error before absorbing the rates.
Only the coefficient of the disorder and width error depends on E. -/
theorem split_cost {B T A C : ℝ} (hb : 0 < B) (ht : 0 < T) (ha : 0 < A) (hc : 0 < C) :
    ∃ U : ℝ, 0 < U ∧ ∀ E : ℝ, 0 < E → ∃ V : ℝ, 0 < V ∧
      ∀ a δ ρ : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ δ → δ ≤ 2 → 0 ≤ ρ →
        cost B (T*a) A (C*(C*a + E*δ)) ρ ≤ (U*a + V*δ)*ρ := by
  refine ⟨T*A^2 + 2*B*A*(C*C) + B*(2*(C*C)^2), by positivity, fun E he =>
    ⟨2*B*A*(C*E) + B*(4*(C*E)^2), by positivity, ?_⟩⟩
  intro a δ ρ h1 h2 h3 h4 h5
  have hsq := square_split h1 h2 h3 h4 (C*C) (C*E)
  unfold cost
  linarith only [mul_le_mul_of_nonneg_right hsq (mul_nonneg hb.le h5)]

private theorem count_eq (d : ℕ) {j : ℤ} (hj : 0 ≤ j) :
    ((3 ^ (d*j.toNat) : ℕ) : ℝ) = (3 : ℝ) ^ ((d : ℝ) * j) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul,
    show (j.toNat : ℝ) = (j : ℝ) by exact_mod_cast Int.toNat_of_nonneg hj]

theorem fluctuation {k : ℤ} {n : ℕ} (hk : 2 ≤ k) (hn : n = 3 ^ (d*(k+1).toNat)) :
    Real.sqrt (n : ℝ) ≤ (n : ℝ) * gain d k := by
  rw [hn, count_eq d (by omega : 0 ≤ k+1), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), gain,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) d]

/-- The volume ratio pays for all the complete groups, including boundary padding. -/
theorem count_bound {h k : ℤ} {n : ℕ} (hk : 2 ≤ k) (hh : k ≤ h)
    (hn : n ≤ 3 ^ (d*(h-k+1).toNat)) :
    2 * (3 : ℝ) ^ (-(d : ℤ) * h) * (n : ℝ) * ((3 ^ (d*(k+1).toNat) : ℕ) : ℝ) ≤
      2 * (3 : ℝ) ^ ((d : ℝ) * 2) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity)) (by positivity)) ?_
  rw [count_eq d (by omega : 0 ≤ h-k+1), count_eq d (by omega : 0 ≤ k+1),
    ← Real.rpow_intCast, mul_assoc 2, mul_assoc 2,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  push_cast
  apply le_of_eq
  congr 2
  ring

/-- Expected bound per cell after summing the matrices of a full group. -/
noncomputable def price (U V θ ρ b a δ : ℝ) :=
  U * θ + (U * (b + a) + V * δ) * ρ

theorem price_nonneg {U V θ ρ b a δ : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) (ht : 0 ≤ θ)
    (hr : 0 ≤ ρ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ δ) : 0 ≤ price U V θ ρ b a δ := by
  unfold price
  positivity

theorem group_price {U V θ ρ b a δ N C A g w : ℝ}
    (hu : 0 ≤ U) (ht : 0 ≤ θ) (hr : 0 ≤ ρ)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hn : 0 ≤ N)
    (hc : 0 ≤ C) (hA : 0 ≤ A) (hg : g ≤ δ) (hw : w ≤ 1) (hs : Real.sqrt N ≤ N * b) :
    C * C * (w * N * θ + A * (g * N + Real.sqrt N) * ρ) + N * ((U*a + V*δ) * ρ) ≤
      N * price (C*C + C*C*A + U) (C*C*A + V) θ ρ b a δ := by
  calc
    _ ≤ C*C * (1*N*θ + A*(δ*N + N*b)*ρ) + N*((U*a + V*δ)*ρ) := by gcongr
    _ ≤ _ := by
      unfold price
      linarith only [show 0 ≤ N*(C*C*A + U)*θ by positivity,
        show 0 ≤ N*(C*C + U)*b*ρ by positivity,
        show 0 ≤ N*(C*C + C*C*A)*a*ρ by positivity]

theorem total_price {U V θ ρ b a δ L w : ℝ}
    (hu : 0 ≤ U) (hv : 0 ≤ V) (ht : 0 ≤ θ) (hr : 0 ≤ ρ)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ δ) (hw : w ≤ L) :
    w * price U V θ ρ b a δ ≤ price (1+L*U) (L*V) θ ρ b a δ := by
  apply (mul_le_mul_of_nonneg_right hw (price_nonneg hu hv ht hr hb ha hd)).trans
  unfold price
  linarith only [ht, show 0 ≤ (b+a)*ρ by positivity]

end SpontaneousStochasticity.BlockExpansion.FirstMoment
