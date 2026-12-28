module

public import SpontaneousStochasticity.Defect.EllipticityTail
import SpontaneousStochasticity.Deductions.Defect.Maximum
import SpontaneousStochasticity.Defect.ExceptionalLp
import SpontaneousStochasticity.Tiling.Ellipticity
import Homogenization.Probability.IndependentSums.GammaSigma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The common ellipticity event and the moments above the cutoff -/

public section

namespace SpontaneousStochasticity.Deductions.Defect

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open SpontaneousStochasticity.Defect
open CoarseObservables (relativeCoarseEllipticity)
open scoped ENNReal

private theorem polynomial_times_exceptional_probability {c p ι : ℝ}
    (hc : 0 < c) (hp : 0 < p) (hι : 0 < ι) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, (p + (n : ℝ)) ^ ι *
      Real.exp (-(c / (2 * p)) * (3 : ℝ) ^ (c * (n : ℝ))) ≤ B := by
  let a := c / (2 * p)
  let b := c * Real.log 3
  have ha : 0 < a := div_pos hc (by positivity)
  have hb : 0 < b := mul_pos hc (Real.log_pos (by norm_num))
  let K := (p + b⁻¹) / a
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K ^ ι * (2 * ι / Real.exp 1) ^ ι, by positivity, ?_⟩
  intro n
  let x := (3 : ℝ) ^ (c * (n : ℝ))
  have hx : 0 < x := by dsimp only [x]; positivity
  have hx₁ : 1 ≤ x := Real.one_le_rpow (by norm_num) (by positivity)
  have hnx : (n : ℝ) ≤ b⁻¹ * x := by
    rw [inv_mul_eq_div, le_div_iff₀ hb, mul_comm]
    have he : x = Real.exp (b * (n : ℝ)) := by
      rw [show x = (3 : ℝ) ^ (c * (n : ℝ)) from rfl, Real.rpow_def_of_pos (by norm_num)]
      congr 1
      dsimp only [b]
      ring
    rw [he]
    linarith only [Real.add_one_le_exp (b * (n : ℝ))]
  have hpx : p + (n : ℝ) ≤ K * (a * x) := by
    have h := add_le_add (le_mul_of_one_le_right hp.le hx₁) hnx
    rw [← add_mul] at h
    convert h using 1
    dsimp only [K]
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']
  let u := a * x
  have hu : 0 < u := mul_pos ha hx
  have hneg : Real.exp (-u) ≤ Real.exp (-u / 2) := Real.exp_le_exp.mpr (by linarith)
  change (p + (n : ℝ)) ^ ι * Real.exp (-a * x) ≤ _
  rw [neg_mul]
  calc
    _ ≤ (K * u) ^ ι * Real.exp (-u / 2) :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) hpx hι.le) hneg (by positivity) (by positivity)
    _ = K ^ ι * (u ^ ι * Real.exp (-u / 2)) := by rw [Real.mul_rpow hK.le hu.le, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Homogenization.IndependentSums.rpow_mul_exp_neg_half_le hι hu) (by positivity)

/-- Step 1 of Proposition 4.8. The finite maximum of the cutoff-scale ellipticities
controls the contribution to each ellipticity moment from the exceptional event. -/
theorem finiteCutoff_ellipticity_control {d : ℕ} [NeZero d] {A₀ ι : ℝ}
    (hA : 1 ≤ A₀) (hι : 1 ≤ ι) :
    ∃ M C c : ℝ, 0 < M ∧ 0 < C ∧ 0 < c ∧
      ∃ Cₚ : ℝ → ℝ, (∀ p, 1 ≤ p → 0 < Cₚ p) ∧
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
      {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
      (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
      (ν : {v : ℝ // 0 < v}) (s₀ : {v : ℝ // 0 < v})
      (_hm : ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => relativeCoarseEllipticity (originCube d r)
          (finiteRangeCoeffFamily hκ ν ω) (1 / 64) s₀) (ENNReal.ofReal p) P.toMeasure ≤
            ENNReal.ofReal (A₀ * p ^ ι))
      (Q : TriadicCube d) (n : ℕ), Q.scale - (n : ℤ) = r →
      let Z := fun ω => relativeCoarseEllipticity Q (finiteRangeCoeffFamily hκ ν ω) (1 / 48) s₀
      P.toMeasure.real {ω | M < Z ω} ≤ C * Real.exp (-c * (3 : ℝ) ^ (c * (n : ℝ))) ∧
        ∀ p : ℝ, 1 ≤ p → eLpNorm Z (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (Cₚ p) := by
  obtain ⟨M, C, c, hM, hC, hc, htail⟩ := finiteCutoff_ellipticity_tail (d := d) hA hι
  obtain ⟨L, hL, htile⟩ := Tiling.tiling_part_iii (s := 1 / 48) (s' := 1 / 64)
    (by norm_num) (by norm_num) (by norm_num)
  let a := 2 + (d : ℝ) * Real.log 3
  have hlog : 0 ≤ (d : ℝ) * Real.log 3 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  let K := 2 * L * (Real.exp 1 * (A₀ * a ^ ι))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hab (p : ℝ) (hp : 1 ≤ p) :=
    polynomial_times_exceptional_probability hc (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hι)
  choose B hB hAbs using hab
  classical
  let Cₚ (p : ℝ) := if hp : 1 ≤ p then M + K * C ^ (1 / (2 * p)) * B p hp else M
  refine ⟨M, C, c, hM, hC, hc, Cₚ, ?_, ?_⟩
  · intro p hp
    have hBp := (hB p hp).le
    rw [show Cₚ p = M + K * C ^ (1 / (2 * p)) * B p hp by simp only [Cₚ, dite_eq_left hp]]
    positivity
  intro γ cstar P hP κ r hκ ν s₀ hm Q n hr Z
  let F := finiteRangeCoeffFamily hκ ν
  let T := descendantsAtDepth Q n
  let W := fun R ω => relativeCoarseEllipticity R (F ω) (1 / 64) s₀
  let V := fun ω => finsetSupReal T (fun R => W R ω)
  let Y := fun ω => (2 * L) * V ω
  let ε := C * Real.exp (-c * (3 : ℝ) ^ (c * (n : ℝ)))
  have hT : T.Nonempty := descendantsAtDepth_nonempty Q n
  have hprob := htail hP hκ ν s₀ hm Q n hr
  refine ⟨hprob, ?_⟩
  intro p hp
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hp₂ : (1 : ℝ) ≤ 2 * p := by linarith
  have hW (R : TriadicCube d) (ω : ShellSequence d) : 0 ≤ W R ω := by
    obtain ⟨h, hle, _, _⟩ := finiteCutoff_scaled_blocks_le_ellipticity R (F ω) s₀
      (s := 1 / 64) (by norm_num)
    exact h.trans hle
  have hZ (ω : ShellSequence d) : 0 ≤ Z ω := by
    obtain ⟨h, hle, _, _⟩ := finiteCutoff_scaled_blocks_le_ellipticity Q (F ω) s₀
      (s := 1 / 48) (by norm_num)
    exact h.trans hle
  have hZa := finiteCutoff_ellipticity_aestronglyMeasurable hκ ν Q
    (s := 1 / 48) (by norm_num) s₀
  have hWa (R : TriadicCube d) : AEMeasurable (W R) P.toMeasure :=
    (finiteCutoff_ellipticity_aestronglyMeasurable hκ ν R (by norm_num) s₀).aemeasurable
  have hVa : AEMeasurable V P.toMeasure := finite_max_aemeasurable hT (fun R _ => hWa R)
  have hYa : AEStronglyMeasurable Y P.toMeasure := hVa.aestronglyMeasurable.const_mul _
  have hdom (ω : ShellSequence d) : ‖Z ω‖ ≤ Y ω := by
    rw [Real.norm_of_nonneg (hZ ω)]
    have h := (htile Q n (F ω)).2.2 s₀
    rw [descendantsAtScale_eq_descendantsAtDepth Q (by omega), show
      (Q.scale - (Q.scale - (n : ℤ))).toNat = n by omega] at h
    exact h
  let q := 2 * p + Real.log (T.card : ℝ)
  have hq : 1 ≤ q := hp₂.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have hq_le : q ≤ a * (p + (n : ℝ)) := by
    have hcard : Real.log (T.card : ℝ) = (d : ℝ) * (n : ℝ) * Real.log 3 := by
      rw [finiteCutoff_descendants_card_rpow Q n, Real.log_rpow (by norm_num)]
    dsimp only [q, a]
    rw [hcard]
    nlinarith only [mul_nonneg hlog hp₀.le, Nat.cast_nonneg (α := ℝ) n]
  let J := A₀ * (a * (p + (n : ℝ))) ^ ι
  have hR (R : TriadicCube d) (hR : R ∈ T) :
      eLpNorm (W R) (ENNReal.ofReal q) P.toMeasure ≤ ENNReal.ofReal J := by
    have hRr := (scale_eq_sub_of_mem_descendantsAtDepth hR).trans hr
    change eLpNorm (fun ω => relativeCoarseEllipticity R (F ω) (1 / 64) s₀) _ _ ≤ _
    rw [finiteCutoff_ellipticity_eLpNorm_eq_origin hP hκ ν R (by norm_num), hRr]
    exact (hm q hq).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans hq) hq_le (zero_le_one.trans hι))
      (zero_le_one.trans hA)))
  have hsup : T.sup (fun R => eLpNorm (W R) (ENNReal.ofReal q) P.toMeasure) ≤
      ENNReal.ofReal J := Finset.sup_le hR
  have hmax : eLpNorm V (ENNReal.ofReal (2 * p)) P.toMeasure ≤
      ENNReal.ofReal (Real.exp 1 * J) := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact (finite_max_moment hT (fun R _ => hWa R) (fun R _ => hW R) hp₂).trans
      (mul_le_mul' (finite_max_card_factor hT.card_pos hp₂) hsup)
  have hbig : eLpNorm Y (ENNReal.ofReal (2 * p)) P.toMeasure ≤
      ENNReal.ofReal (K * (p + (n : ℝ)) ^ ι) := by
    change eLpNorm ((2 * L) • V) _ _ ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * L)]
    refine (mul_le_mul_right hmax _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * L)]
    congr 1
    dsimp only [K, J]
    rw [Real.mul_rpow ha (by positivity : 0 ≤ p + (n : ℝ))]
    ring
  have hsplit := finiteCutoff_good_bad_eLpNorm hZa hYa {ω | M < Z ω} hp hM.le
    (show 0 ≤ K * (p + (n : ℝ)) ^ ι by positivity) (show 0 ≤ ε by dsimp only [ε]; positivity)
    (fun ω hw => by rw [Real.norm_of_nonneg (hZ ω)]; exact le_of_not_gt hw) hdom hbig hprob
  refine hsplit.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show Cₚ p = M + K * C ^ (1 / (2 * p)) * B p hp by simp only [Cₚ, dite_eq_left hp]]
  have hε : ε ^ (1 / (2 * p)) = C ^ (1 / (2 * p)) *
      Real.exp (-(c / (2 * p)) * (3 : ℝ) ^ (c * (n : ℝ))) := by
    dsimp only [ε]
    rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  rw [hε]
  apply add_le_add_right
  calc
    _ = (K * C ^ (1 / (2 * p))) *
        ((p + (n : ℝ)) ^ ι * Real.exp (-(c / (2 * p)) * (3 : ℝ) ^ (c * (n : ℝ)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hAbs p hp n) (by positivity)

end SpontaneousStochasticity.Deductions.Defect
