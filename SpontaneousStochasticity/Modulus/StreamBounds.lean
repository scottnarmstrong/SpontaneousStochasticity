module

public import SpontaneousStochasticity.Modulus.Convergence
import SpontaneousStochasticity.Modulus.ShellIncrements
import SpontaneousStochasticity.Modulus.Scale
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import SpontaneousStochasticity.Viscous.Data.Series
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # The sharp modulus and growth of the anchored stream -/

public section

namespace SpontaneousStochasticity.Modulus

open Homogenization Homogenization.Book.Ch02
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma : ℝ}

private theorem origin_norm : vecNorm (0 : Vec d) = 0 := by
  simp only [vecNorm, WithLp.toLp_zero, norm_zero]

private theorem matrixSummable {ι : Type*} {f : ι → Mat d}
    (h : Summable (fun n => matrixOperatorNorm (f n))) : Summable f :=
  h.of_norm_bounded fun n => Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm (f n)

private theorem descending_injective (m : ℤ) :
    Function.Injective (fun n : ℕ => m - (n : ℤ)) := by
  intro i k h
  change m - (i : ℤ) = m - (k : ℤ) at h
  omega

private theorem ascending_injective :
    Function.Injective (fun n : ℕ => (n : ℤ) + 1) :=
  (add_left_injective (1 : ℤ)).comp Nat.cast_injective

private theorem anchoredStream_upper_summable {j : ShellSequence d} {A : ℝ}
    (hA : omegaRegWitness j gamma A) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {R : ℝ} (hR : 1 ≤ R) {x : Vec d} (hx : vecNorm x < R) :
    Summable (fun n : ℕ => j ((n : ℤ) + 1) x - j ((n : ℤ) + 1) 0) := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨_, _, hsum⟩ := shell_increments_summable hg.1 (by linarith only [hg.2])
  have hs := (hsum j A hA hR hx (by rwa [origin_norm]) (r := R)
    (by simpa only [sub_zero] using hx.le) _ (triadic_ceiling_bounds hR₀ hg.1.le).1).1
  exact matrixSummable (hs.comp_injective ascending_injective)

private theorem anchoredStream_increment_le_tsum {A : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hA : omegaRegWitness j.1 gamma A) {R : ℝ} (hR : 1 ≤ R) {x y : Vec d}
    (hx : vecNorm x < R) (hy : vecNorm y < R)
    (hs : Summable (fun n : ℤ => matrixOperatorNorm (j.1 n x - j.1 n y))) :
    matrixOperatorNorm (anchoredStream hg j x - anchoredStream hg j y) ≤
      ∑' n : ℤ, matrixOperatorNorm (j.1 n x - j.1 n y) := by
  let f (n : ℤ) := j.1 n x - j.1 n y
  have hs' : Summable f := matrixSummable hs
  have hneg : Function.Injective (fun n : ℤ => -n) := neg_injective
  have heq : anchoredStream hg j x - anchoredStream hg j y = ∑' n : ℤ, f n := by
    have hl (z : Vec d) (hz : vecNorm z < R) :
        Summable (fun n : ℕ => j.1 (-(n : ℤ)) z) := by
      simpa only [zero_sub] using matrixSummable (cutoff_shells_summable hA hg.1 hR 0 hz)
    have hu := (anchoredStream_upper_summable hA hg hR hx).tsum_sub
      (anchoredStream_upper_summable hA hg hR hy)
    have hsplit := tsum_nat_add_neg_add_one (hs'.comp_injective hneg)
    change (∑' n : ℕ, (f (-(n : ℤ)) + f (-(-((n : ℤ) + 1))))) =
      (∑' n : ℤ, f (-n)) at hsplit
    simp only [neg_neg] at hsplit
    have hlow : Summable (fun n : ℕ => f (-(n : ℤ))) :=
      hs'.comp_injective (hneg.comp Nat.cast_injective)
    have hhigh : Summable (fun n : ℕ => f ((n : ℤ) + 1)) :=
      hs'.comp_injective ascending_injective
    rw [hlow.tsum_add hhigh] at hsplit
    have hflip := (Equiv.neg ℤ).tsum_eq f
    change (∑' n : ℤ, f (-n)) = _ at hflip
    rw [hflip] at hsplit
    rw [anchoredStream, anchoredStream, add_sub_add_comm, ← (hl x hx).tsum_sub (hl y hy), ← hu]
    simp only [sub_sub_sub_cancel_right]
    exact hsplit
  rw [heq]
  exact matrixOperatorNorm_tsum_bound hs

private theorem localCutoff_increment_le_tsum {A : ℝ}
    (hg : 0 < gamma) (j : OmegaReg d gamma) (hA : omegaRegWitness j.1 gamma A)
    {R : ℝ} (hR : 1 ≤ R) (U : Set (Vec d)) [CompactSpace (closure U)]
    (m : ℤ) {x y : closure U} (hx : vecNorm x.1 < R) (hy : vecNorm y.1 < R)
    (hs : Summable (fun n : ℤ => matrixOperatorNorm (j.1 n x.1 - j.1 n y.1))) :
    matrixOperatorNorm (CoarseObservables.localCutoff U m j.1 x -
      CoarseObservables.localCutoff U m j.1 y) ≤
        ∑' n : ℤ, matrixOperatorNorm (j.1 n x.1 - j.1 n y.1) := by
  rw [CoarseObservables.localCutoff_eq_tsum_of_omegaReg U hg,
    CoarseObservables.localCutoff_eq_tsum_of_omegaReg U hg,
    ← (matrixSummable (cutoff_shells_summable hA hg hR m hx)).tsum_sub
        (matrixSummable (cutoff_shells_summable hA hg hR m hy))]
  have hsub := hs.comp_injective (descending_injective m)
  exact (matrixOperatorNorm_tsum_bound hsub).trans
    (hsub.tsum_le_tsum_of_inj _ (descending_injective m)
      (fun _ _ => matrixOperatorNorm_nonneg _) (fun _ => le_rfl) hs)

private theorem anchoredStream_origin_bound (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {d : ℕ} (j : OmegaReg d gamma) (A : ℝ), omegaRegWitness j.1 gamma A →
      matrixOperatorNorm (anchoredStream hg j 0) ≤ A * B := by
  let W (n : ℕ) := (2 + (n : ℝ)) * (3 : ℝ) ^ (-gamma * (n : ℝ))
  have hs : Summable W := Viscous.anchoredStream_summable_shellWeight (neg_neg_of_pos hg.1) 2
  refine ⟨∑' n, W n, tsum_nonneg (fun _ => by unfold W; positivity), ?_⟩
  intro d j A hA
  have h0 : vecNorm (0 : Vec d) < 1 := by rw [origin_norm]; exact zero_lt_one
  have hc := cutoff_shells_summable hA hg.1 le_rfl 0 h0
  have hb (n : ℕ) : matrixOperatorNorm (j.1 (-(n : ℤ)) 0) ≤ A * W n := by
    simpa only [W, zero_sub, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one, Real.logb_one,
      Int.natAbs_zero, Nat.cast_zero, add_zero] using cutoff_shell_majorant hA le_rfl 0 n h0
  have hcs : Summable (fun n : ℕ => matrixOperatorNorm (j.1 (-(n : ℤ)) 0)) := by
    simpa only [zero_sub] using hc
  simp only [anchoredStream, sub_self, tsum_zero, add_zero]
  exact (matrixOperatorNorm_tsum_bound hcs).trans
    ((hcs.tsum_le_tsum hb (hs.mul_left A)).trans_eq tsum_mul_left)

private theorem sharp_scale_bound {A C L R r u : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hL : 0 ≤ L) (hr : 0 < r)
    (hg : 0 ≤ gamma)
    (hw : Real.sqrt (2 + Real.logb 2 R + (⌈Real.logb 3 r⌉ : ℤ).natAbs) ≤
      L * Real.sqrt (Real.log (2 + R)) * Real.sqrt (Real.log (1 / r)))
    (hu : u ≤ C * A * Real.sqrt (2 + Real.logb 2 R + (⌈Real.logb 3 r⌉ : ℤ).natAbs) *
      (3 : ℝ) ^ (gamma * (⌈Real.logb 3 r⌉ : ℤ))) :
    u ≤ (C * L * (3 : ℝ) ^ gamma) * A * Real.sqrt (Real.log (2 + R)) *
      r ^ gamma * Real.sqrt (Real.log (1 / r)) := by
  have hp := (triadic_ceiling_bounds hr hg).2
  calc
    u ≤ _ := hu
    _ ≤ C * A * (L * Real.sqrt (Real.log (2 + R)) * Real.sqrt (Real.log (1 / r))) *
        ((3 : ℝ) ^ gamma * r ^ gamma) := by gcongr
    _ = _ := by ring

/-- Two quantitative bounds for the anchored stream, with the same constant
for the increment modulus of every cutoff. The constant depends only on
`gamma` and applies to every witness of the regularity event. -/
theorem anchoredStream_quantitative_bounds (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (j : OmegaReg d gamma) (A : ℝ), omegaRegWitness j.1 gamma A →
      (∀ R : ℝ, 1 ≤ R → ∀ x y : Vec d, vecNorm x < R → vecNorm y < R →
        let r := vecNorm (x - y)
        0 < r → r ≤ 1 / 2 →
        matrixOperatorNorm (anchoredStream hg j x - anchoredStream hg j y) ≤
          C * A * Real.sqrt (Real.log (2 + R)) * r ^ gamma * Real.sqrt (Real.log (1 / r))) ∧
      (∀ x : Vec d, matrixOperatorNorm (anchoredStream hg j x) ≤
        C * A * Real.sqrt (1 + vecNorm x)) ∧
      (∀ (U : Set (Vec d)) [CompactSpace (closure U)] (m : ℤ) (R : ℝ), 1 ≤ R →
        ∀ x y : closure U, vecNorm x.1 < R → vecNorm y.1 < R →
        let r := vecNorm (x.1 - y.1)
        0 < r → r ≤ 1 / 2 →
        matrixOperatorNorm (CoarseObservables.localCutoff U m j.1 x -
          CoarseObservables.localCutoff U m j.1 y) ≤
          C * A * Real.sqrt (Real.log (2 + R)) * r ^ gamma * Real.sqrt (Real.log (1 / r))) := by
  obtain ⟨C, hC, hsum⟩ := shell_increments_summable hg.1 (by linarith only [hg.2])
  obtain ⟨L, hL, hmod⟩ := triadic_ceiling_modulus_weight
  obtain ⟨G, hG, hgrowth⟩ := triadic_ceiling_growth_weight hg.2
  obtain ⟨B, hB, hzero⟩ := anchoredStream_origin_bound hg
  let M := C * L * (3 : ℝ) ^ gamma
  let P := C * (3 : ℝ) ^ gamma * G + B
  have hM : 0 < M := by unfold M; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨M + P, add_pos_of_pos_of_nonneg hM hP, ?_⟩
  intro d j A hA
  have hA₀ := hA.1
  have small {R r u : ℝ} (hR : 1 ≤ R) (hr : 0 < r) (hr₂ : r ≤ 1 / 2)
      (hu : u ≤ C * A * Real.sqrt (2 + Real.logb 2 R + (⌈Real.logb 3 r⌉ : ℤ).natAbs) *
        (3 : ℝ) ^ (gamma * (⌈Real.logb 3 r⌉ : ℤ))) :
      u ≤ (M + P) * A * Real.sqrt (Real.log (2 + R)) * r ^ gamma *
        Real.sqrt (Real.log (1 / r)) := by
    refine (sharp_scale_bound hA₀ hC.le hL.le hr hg.1.le (hmod hR hr hr₂) hu).trans ?_
    change M * A * _ * _ * _ ≤ _
    gcongr
    exact le_add_of_nonneg_right hP
  refine ⟨?_, ?_, ?_⟩
  · intro R hR x y hx hy r hr hr₂
    have ⟨hs, ht⟩ := hsum j.1 A hA hR hx hy (r := r) le_rfl _
      (triadic_ceiling_bounds hr hg.1.le).1
    exact small hR hr hr₂ ((anchoredStream_increment_le_tsum hg j hA hR hx hy hs).trans ht)
  · intro x
    let R := 1 + vecNorm x
    have hR : 1 ≤ R := le_add_of_nonneg_right (vecNorm_nonneg x)
    have hR₀ : 0 < R := zero_lt_one.trans_le hR
    have hx : vecNorm x < R := lt_one_add _
    have hz : vecNorm (0 : Vec d) < R := by rwa [origin_norm]
    have hnorm : vecNorm (x - 0) ≤ R := by simpa only [sub_zero] using hx.le
    have ⟨hs, ht⟩ := hsum j.1 A hA hR hx hz hnorm _ (triadic_ceiling_bounds hR₀ hg.1.le).1
    have hinc := (anchoredStream_increment_le_tsum hg j hA hR hx hz hs).trans ht
    have hp := (triadic_ceiling_bounds hR₀ hg.1.le).2
    have hw := hgrowth hR
    have hinc' : matrixOperatorNorm (anchoredStream hg j x - anchoredStream hg j 0) ≤
        C * (3 : ℝ) ^ gamma * G * A * Real.sqrt R := by
      refine hinc.trans ?_
      calc
        _ ≤ C * A * Real.sqrt (2 + Real.logb 2 R + (⌈Real.logb 3 R⌉ : ℤ).natAbs) *
            ((3 : ℝ) ^ gamma * R ^ gamma) := by gcongr
        _ = C * (3 : ℝ) ^ gamma * A *
            (Real.sqrt (2 + Real.logb 2 R + (⌈Real.logb 3 R⌉ : ℤ).natAbs) * R ^ gamma) := by ring
        _ ≤ C * (3 : ℝ) ^ gamma * A * (G * Real.sqrt R) := by gcongr
        _ = _ := by ring
    have hB' : A * B ≤ A * B * Real.sqrt R :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.2 hR)
    calc
      _ ≤ matrixOperatorNorm (anchoredStream hg j 0) +
          matrixOperatorNorm (anchoredStream hg j x - anchoredStream hg j 0) :=
        matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub _ _
      _ ≤ A * B * Real.sqrt R + C * (3 : ℝ) ^ gamma * G * A * Real.sqrt R :=
        add_le_add ((hzero j A hA).trans hB') hinc'
      _ = P * A * Real.sqrt R := by unfold P; ring
      _ ≤ (M + P) * A * Real.sqrt R := by
        gcongr
        exact le_add_of_nonneg_left hM.le
  · intro U hU m R hR x y hx hy r hr hr₂
    have ⟨hs, ht⟩ := hsum j.1 A hA hR hx hy (r := r) le_rfl _
      (triadic_ceiling_bounds hr hg.1.le).1
    exact small hR hr hr₂ ((localCutoff_increment_le_tsum hg.1 j hA hR U m hx hy hs).trans ht)

private theorem sqrt_log_modulus_to_holder {r : ℝ} (hr : 0 < r) (hg : 0 < gamma) :
    r ^ gamma * Real.sqrt (Real.log (1 / r)) ≤ Real.sqrt (1 / gamma) * r ^ (gamma / 2) := by
  have h := Real.log_le_rpow_div (div_nonneg zero_le_one hr.le) hg
  calc
    _ ≤ r ^ gamma * Real.sqrt ((1 / r) ^ gamma / gamma) := by
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.rpow_nonneg hr.le _)
    _ = _ := by
      rw [div_eq_mul_inv ((1 / r) ^ gamma), mul_comm ((1 / r) ^ gamma),
        Real.sqrt_mul (inv_nonneg.mpr hg.le), Real.sqrt_eq_rpow ((1 / r) ^ gamma),
        ← Real.rpow_mul (by positivity), one_div r, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
        mul_left_comm, ← Real.rpow_add hr, one_div gamma]
      congr 2
      ring

private theorem vecNorm_sub_le (x y : Vec d) : vecNorm (x - y) ≤ vecNorm x + vecNorm y :=
  norm_sub_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y)

private theorem eq_of_vecNorm_sub_eq_zero {x y : Vec d} (h : vecNorm (x - y) = 0) : x = y := by
  have hxy := Algsuperdiff.Frozen.Assumptions.ShellField.norm_vec_le_vecNorm (x - y)
  rw [h, norm_le_zero_iff, sub_eq_zero] at hxy
  exact hxy

/-- On each origin-centred ball the anchored stream and every cutoff are
Hölder continuous of exponent `gamma / 2`. One constant works for every
cutoff and every regularity witness after factoring out its amplitude. -/
theorem anchoredStream_and_cutoff_holder (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (j : OmegaReg d gamma) (A : ℝ), omegaRegWitness j.1 gamma A →
      (∀ x y : Vec d, vecNorm x < R → vecNorm y < R →
        matrixOperatorNorm (anchoredStream hg j x - anchoredStream hg j y) ≤
          C * A * vecNorm (x - y) ^ (gamma / 2)) ∧
      (∀ (U : Set (Vec d)) [CompactSpace (closure U)] (m : ℤ)
        (x y : closure U), vecNorm x.1 < R → vecNorm y.1 < R →
        matrixOperatorNorm (CoarseObservables.localCutoff U m j.1 x -
          CoarseObservables.localCutoff U m j.1 y) ≤
          C * A * vecNorm (x.1 - y.1) ^ (gamma / 2)) := by
  obtain ⟨S, hS, hsharp⟩ := anchoredStream_quantitative_bounds hg
  obtain ⟨T, hT, hsum⟩ := shell_increments_summable hg.1 (by linarith only [hg.2])
  let N := ⌈Real.logb 3 (2 * R)⌉
  let L := S * Real.sqrt (Real.log (2 + R)) * Real.sqrt (1 / gamma)
  let B := T * Real.sqrt (2 + Real.logb 2 R + (N.natAbs : ℝ)) * (3 : ℝ) ^ (gamma * (N : ℝ))
  let P := (1 / 2 : ℝ) ^ (gamma / 2)
  have hP : 0 < P := by unfold P; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  let C := 1 + L + B / P
  have hLP : L ≤ C := by unfold C; linarith only [div_nonneg hB hP.le]
  have hBP : B / P ≤ C := by unfold C; linarith only [hL]
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro d j A hA
  have hA₀ := hA.1
  have hlarge (x y : Vec d) (hx : vecNorm x < R) (hy : vecNorm y < R) :
      Summable (fun n : ℤ => matrixOperatorNorm (j.1 n x - j.1 n y)) ∧
        (∑' n : ℤ, matrixOperatorNorm (j.1 n x - j.1 n y)) ≤ B * A := by
    have hr : vecNorm (x - y) ≤ 2 * R := (vecNorm_sub_le x y).trans
      (by linarith only [hx, hy])
    have hR₀ : 0 < 2 * R := by linarith only [hR]
    obtain ⟨hs, ht⟩ := hsum j.1 A hA hR hx hy hr N (triadic_ceiling_bounds hR₀ hg.1.le).1
    exact ⟨hs, ht.trans_eq (by unfold B; ring)⟩
  have convert_bound {r u : ℝ} (hr : 0 < r)
      (hs : r ≤ 1 / 2 → u ≤ S * A * Real.sqrt (Real.log (2 + R)) *
        r ^ gamma * Real.sqrt (Real.log (1 / r)))
      (hb : u ≤ B * A) : u ≤ C * A * r ^ (gamma / 2) := by
    by_cases h : r ≤ 1 / 2
    · calc
        _ ≤ _ := hs h
        _ = S * A * Real.sqrt (Real.log (2 + R)) *
            (r ^ gamma * Real.sqrt (Real.log (1 / r))) := by ring
        _ ≤ S * A * Real.sqrt (Real.log (2 + R)) *
            (Real.sqrt (1 / gamma) * r ^ (gamma / 2)) := by
          exact mul_le_mul_of_nonneg_left (sqrt_log_modulus_to_holder hr hg.1) (by positivity)
        _ = L * A * r ^ (gamma / 2) := by unfold L; ring
        _ ≤ _ := by gcongr
    · have hp : P ≤ r ^ (gamma / 2) :=
        Real.rpow_le_rpow (by norm_num) (le_of_not_ge h) (by linarith only [hg.1])
      calc
        _ ≤ _ := hb
        _ = (B / P) * A * P := by field_simp
        _ ≤ _ := by gcongr
  obtain ⟨hstream, _, hcutoff⟩ := hsharp j A hA
  constructor
  · intro x y hx hy
    by_cases hr : 0 < vecNorm (x - y)
    · obtain ⟨hs, ht⟩ := hlarge x y hx hy
      exact convert_bound hr (hstream R hR x y hx hy hr)
        ((anchoredStream_increment_le_tsum hg j hA hR hx hy hs).trans ht)
    · have hxy := eq_of_vecNorm_sub_eq_zero (le_antisymm (le_of_not_gt hr) (vecNorm_nonneg _))
      subst y
      rw [sub_self, matrixOperatorNorm_zero]
      exact mul_nonneg (mul_nonneg (by unfold C; positivity) hA₀)
        (Real.rpow_nonneg (vecNorm_nonneg _) _)
  · intro U hU m x y hx hy
    by_cases hr : 0 < vecNorm (x.1 - y.1)
    · obtain ⟨hs, ht⟩ := hlarge x.1 y.1 hx hy
      exact convert_bound hr (hcutoff U m R hR x y hx hy hr)
        ((localCutoff_increment_le_tsum hg.1 j hA hR U m hx hy hs).trans ht)
    · have hxy := eq_of_vecNorm_sub_eq_zero (le_antisymm (le_of_not_gt hr) (vecNorm_nonneg _))
      have he : x = y := Subtype.ext hxy
      subst y
      rw [sub_self, matrixOperatorNorm_zero]
      exact mul_nonneg (mul_nonneg (by unfold C; positivity) hA₀)
        (Real.rpow_nonneg (vecNorm_nonneg _) _)

end SpontaneousStochasticity.Modulus
