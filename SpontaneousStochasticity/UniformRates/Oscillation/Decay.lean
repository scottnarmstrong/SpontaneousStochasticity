module

public import SpontaneousStochasticity.UniformRates.Oscillation.Step

/-! # Reduction of the volume of upper level sets -/

public section

namespace SpontaneousStochasticity.UniformRates.Oscillation

open Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The two-level inequality on cubes of side at most R, above the
admissible starting level. The load costs at most F in the height variable. -/
@[expose] def LevelEstimate (x : Vec d) (w : Vec d → ℝ) (K R H start F : ℝ) : Prop :=
  ∀ U S t s D B L : ℝ, 0 < S → S < U → U ≤ R → start ≤ t → t < s →
    H ≤ t + D → F ≤ D → 0 ≤ B → 0 ≤ L →
    B ^ d ≤ S ^ d - mass x S w t → B ^ d ≤ mass x S w s →
    mass x S w t - mass x S w s ≤ L ^ d →
    (s - t)^2 * (U - S)^2 * B^(d-1) ≤ K * L * D^2 * mass x U w t

private theorem scale_strict (hd : 2 ≤ d) {K P Y q Z D r : ℝ}
    (hD : 0 < D) (hr : 0 < r)
    (h : 4096 * K * P * Y^d < q^4 * Z^(d-1)) :
    K * (P*r) * D^2 * (Y*r)^d <
      (D*q/4)^2 * (r*q/16)^2 * (Z*r)^(d-1) := by
  have he : r^d = r^(d-1)*r := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [mul_pow Y, mul_pow Z, he]
  convert mul_lt_mul_of_pos_right h
    (by positivity : 0 < D^2 * r^(d-1) * r^2 / 4096) using 1 <;> ring

/-- A sufficiently narrow band forces a small upper tail unless the
lower tail is already small. All lengths are measured relative to r. -/
theorem volume_drop {x : Vec d} {w : Vec d → ℝ} {K R H start F : ℝ}
    (h : LevelEstimate x w K R H start F) (hd : 2 ≤ d) (hK : 0 < K)
    {r U S t s D q Y Z P : ℝ} (hr : 0 < r)
    (hS : 0 < S) (hU : U ≤ R) (ht : start ≤ t) (hH : H ≤ t + D) (hf : F ≤ D)
    (hD : 0 < D) (hq : 0 < q) (hZ : 0 < Z) (hP : 0 < P)
    (hg : D*q/4 ≤ s-t) (hs : r*q/16 ≤ U-S)
    (hlo : (Z*r)^d ≤ S^d - mass x S w t) (hold : mass x U w t ≤ (Y*r)^d)
    (hband : mass x S w t - mass x S w s ≤ (P*r)^d)
    (hsmall : 4096 * K * P * Y^d < q^4 * Z^(d-1)) :
    mass x S w s ≤ (Z*r)^d := by
  by_contra! hhi
  have hstep := h U S t s D (Z*r) (P*r) hS
    (sub_pos.mp (lt_of_lt_of_le (by positivity) hs)) hU ht
    (sub_pos.mp (lt_of_lt_of_le (by positivity) hg)) hH hf (by positivity)
    (by positivity) hlo hhi.le hband
  apply (scale_strict hd hD hr hsmall).not_ge
  refine le_trans ?_ (hstep.trans (mul_le_mul_of_nonneg_left hold (by positivity)))
  gcongr

/-- Each failure to reach the desired threshold consumes a fixed
positive volume. The number of trials is independent of the solution. -/
private theorem finite_trials {a V : ℝ} {N : ℕ} (hN : V < N * a)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (h0 : f 0 ≤ V)
    {b : ℝ} (hstep : ∀ i < N, f i - f (i+1) ≤ a → f (i+1) ≤ b)
    (hm : Antitone f) : f N ≤ b := by
  by_contra! h
  have hsum (i : ℕ) (hi : i ≤ N) : f i + i * a ≤ V := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have hle := ih (by omega)
      have hd : a < f i - f (i+1) := by
        by_contra! hle'
        exact h.not_ge ((hm hi).trans (hstep i hi hle'))
      push_cast
      linarith
  linarith [hsum N le_rfl, hf N]

theorem half_power (i : ℕ) : 0 < (1/2 : ℝ)^i ∧ (1/2 : ℝ)^i ≤ 1 :=
  ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

/-- Uniformly many halvings of the distance to the upper endpoint give
any prescribed small volume, provided the load is below the last gap. -/
theorem small_tail (hd : 2 ≤ d) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (x : Vec d) (w : Vec d → ℝ) (r R S H D F : ℝ),
      0 < r → 0 < S → S ≤ r → r/16 ≤ R-S → R ≤ r → 0 < D →
      LevelEstimate x w K R H (H-D) F →
      (ε*r)^d ≤ S^d - mass x S w (H-D) →
      F ≤ D * (1/2)^N →
      mass x S w (H - D * (1/2)^N) ≤ (ε*r)^d := by
  let P := ε^(d-1) / (8192 * K)
  have hP : 0 < P := by unfold P; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / P^d)
  rw [div_lt_iff₀ (by positivity)] at hN
  refine ⟨N, fun x w r R S H D F hr hS hSr hgap hR hD h hlo hF => ?_⟩
  let t (i : ℕ) := H - D * (1/2)^i
  have ht : Monotone t := by
    intro i j hij
    unfold t
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) hD.le) _
  have ht0 : t 0 = H-D := by simp [t]
  have hN' : r^d < N * (P*r)^d := by
    rw [mul_pow, ← mul_assoc]
    exact lt_mul_of_one_lt_left (by positivity) hN
  change mass x S w (t N) ≤ _
  apply finite_trials hN' (fun i => mass x S w (t i)) (fun _ => measureReal_nonneg)
    ((mass_le x hS w _).trans (pow_le_pow_left₀ hS.le hSr d)) _
    (fun _ _ hij => mass_mono x w le_rfl (ht hij))
  intro i hi hband
  have hti : H-D ≤ t i := ht0 ▸ ht (Nat.zero_le i)
  have hDi : 0 < D * (1/2)^i := mul_pos hD (half_power i).1
  refine volume_drop h hd hK hr hS (le_refl R) hti (D := D*(1/2)^i)
    (q := 1) (Y := 1) (P := P) (by unfold t; linarith)
    (hF.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi.le) hD.le))
    hDi one_pos hε hP ?_ (by simpa) ?_ ?_ hband ?_
  · unfold t
    rw [pow_succ]
    linarith
  · exact hlo.trans (sub_le_sub_left (mass_mono x w le_rfl hti) _)
  · simpa only [one_mul] using (mass_le x (by linarith : 0 < R) w (t i)).trans
      (pow_le_pow_left₀ (by linarith) hR d)
  · rw [one_pow, one_pow, mul_one, one_mul]
    unfold P
    field_simp
    linarith

end SpontaneousStochasticity.UniformRates.Oscillation
