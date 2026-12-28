module

public import SpontaneousStochasticity.Newton.CubeBounds
import SpontaneousStochasticity.Deductions.Newton.FarKernel
import SpontaneousStochasticity.Deductions.Newton.Radial
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The logarithmic modulus of the Newtonian field -/

public section

open Homogenization MeasureTheory WithLp Set Metric
open SpontaneousStochasticity.Newton
open scoped ENNReal

namespace SpontaneousStochasticity.Deductions.Newton

variable {d : ℕ} {z : Vec d} {a : ℝ} {b : Vec d → ℝ}

private theorem cube_radius (hd : 0 < d) (ha : 0 < a) {x y : Vec d}
    (hx : x ∈ closure (openCube z a)) (hy : y ∈ openCube z a) :
    ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ < Real.sqrt d * a := by
  have hc : ∀ i : Fin d, |x i - y i| < a := by
    rw [Classical.closure_openCube_eq_supClosedBall z ha, Metric.mem_closedBall,
      dist_pi_le_iff (half_pos ha).le] at hx
    intro i
    have hxi := abs_le.mp (show |x i - z i| ≤ a / 2 from hx i)
    have hyi := hy i (mem_univ i)
    change z i - a / 2 < y i ∧ y i < z i + a / 2 at hyi
    rw [abs_lt]
    constructor <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2]
  have hsum : ∑ i : Fin d, (x i - y i) ^ 2 < d * a ^ 2 := by
    calc
      _ < ∑ _i : Fin d, a ^ 2 := Finset.sum_lt_sum_of_nonempty
        ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i _ => sq_lt_sq' (abs_lt.mp (hc i)).1
          (abs_lt.mp (hc i)).2
      _ = _ := by simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt (by positivity) (by positivity)]
  change (∑ i : Fin d, ‖x i - y i‖ ^ 2) < (Real.sqrt d * a) ^ 2
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact hsum

private theorem near_load (hd : 0 < d) (ha : 0 < a)
    (hb : MemLp b ∞ (volume.restrict (openCube z a))) {x : Vec d}
    (hx : x ∈ closure (openCube z a)) {S : Set (Vec d)} (hS : S ⊆ openCube z a)
    {R : ℝ} (hR : 0 < R)
    (hball : ∀ y ∈ S, ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ < R) :
    (∫ y in S, ‖b y • newtonKernel (toLp 2 (x - y))‖) ≤
      lpNorm b ∞ (volume.restrict (openCube z a)) * R := by
  let B := lpNorm b ∞ (volume.restrict (openCube z a))
  let A := newtonSphereArea d
  have hA : 0 < A := newton_sphereArea_pos hd
  have hB : 0 ≤ B := lpNorm_nonneg
  have hfac : 0 ≤ B * A⁻¹ := mul_nonneg hB (inv_nonneg.mpr hA.le)
  obtain ⟨hi, hI⟩ := near_radial_bound hd hR x S hball
  have hf := (newton_field_integrableOn hd ha hb hx).mono_set hS
  have hbS := ae_mono (Measure.restrict_mono_set volume hS) (ae_le_lpNorm_exponent_top hb)
  calc
    _ ≤ ∫ y in S, (B * A⁻¹) * ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ ^ ((1 : ℝ) - d) := by
      apply integral_mono_ae hf.norm (hi.const_mul _)
      filter_upwards [hbS] with y hy
      rw [norm_smul, mul_assoc]
      exact mul_le_mul hy (newton_kernel_norm_le hd _) (norm_nonneg _) hB
    _ ≤ (B * A⁻¹) * (A * R) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hI hfac
    _ = _ := by field_simp; rfl

private theorem far_load (hd : 0 < d) (ha : 0 < a)
    (hb : MemLp b ∞ (volume.restrict (openCube z a))) {x x' : Vec d}
    (hx : x ∈ closure (openCube z a)) (hx' : x' ∈ closure (openCube z a))
    {S : Set (Vec d)} (hS : S ⊆ openCube z a) (hm : MeasurableSet S)
    (r : ℝ) (hr : 0 < r)
    (hr_eq : r = ‖(toLp 2 (x - x') : EuclideanSpace ℝ (Fin d))‖)
    (hfar : ∀ y ∈ S, 2 * r ≤ ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖) :
    (∫ y in S, ‖b y • newtonKernel (toLp 2 (x - y)) -
        b y • newtonKernel (toLp 2 (x' - y))‖) ≤
      lpNorm b ∞ (volume.restrict (openCube z a)) * ((1 + 2 * d) * (2 : ℝ) ^ d) *
        r * max 0 (Real.log (Real.sqrt d * a / (2 * r))) := by
  let A := newtonSphereArea d
  let B := lpNorm b ∞ (volume.restrict (openCube z a))
  let K : ℝ := (1 + 2 * d) * (2 : ℝ) ^ d
  let R : ℝ := Real.sqrt d * a
  let T : Set (EuclideanSpace ℝ (Fin d)) := {w | ‖w‖ ∈ Ico (2 * r) R}
  have hR : 0 < R := mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hd)) ha
  have hA : 0 < A := newton_sphereArea_pos hd
  have hB : 0 ≤ B := lpNorm_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨hi, hI⟩ := annular_radial_integral hd (show 0 < 2 * r by positivity) hR
  obtain ⟨hg, hG⟩ := radial_subset x S T (measurable_norm measurableSet_Ico) (-(d : ℝ))
    (fun y hy => by
      change ‖(toLp 2 (y - x) : EuclideanSpace ℝ (Fin d))‖ ∈ Ico (2 * r) R
      rw [show ‖(toLp 2 (y - x) : EuclideanSpace ℝ (Fin d))‖ =
        ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ from norm_sub_rev _ _]
      exact ⟨hfar y hy, cube_radius hd ha hx (hS hy)⟩) hi
  have hf := ((newton_field_integrableOn hd ha hb hx).sub
    (newton_field_integrableOn hd ha hb hx')).mono_set hS
  have hbS := ae_mono (Measure.restrict_mono_set volume hS) (ae_le_lpNorm_exponent_top hb)
  have hfac : 0 ≤ B * A⁻¹ * K * r := by positivity
  calc
    _ ≤ ∫ y in S, (B * A⁻¹ * K * r) * ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ ^ (-(d : ℝ)) := by
      apply integral_mono_ae hf.norm (hg.const_mul _)
      filter_upwards [hbS, ae_restrict_mem hm] with y hy hyS
      have he : (toLp 2 (x - y) : EuclideanSpace ℝ (Fin d)) - toLp 2 (x' - y) =
          toLp 2 (x - x') := by
        change toLp 2 ((x - y) - (x' - y)) = toLp 2 (x - x')
        congr 1
        abel
      have hfar' := hfar y hyS
      have hk := kernel_far hd (lt_of_lt_of_le (by positivity : 0 < 2 * r) hfar')
        (show 2 * ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d)) - toLp 2 (x' - y)‖ ≤ _ by
          rw [he, ← hr_eq]; exact hfar')
      rw [he, ← hr_eq] at hk
      change ‖b y • newtonKernel (toLp 2 (x - y)) - b y • newtonKernel (toLp 2 (x' - y))‖ ≤ _
      rw [← smul_sub, norm_smul]
      exact (mul_le_mul hy hk (norm_nonneg _) hB).trans_eq (by dsimp [K, A]; ring)
    _ ≤ (B * A⁻¹ * K * r) * (A * max 0 (Real.log (R / (2 * r)))) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hG.trans_eq hI) hfac
    _ = _ := by dsimp [K, B, R]; field_simp

private theorem split_estimate (hd : 0 < d) (ha : 0 < a)
    (hb : MemLp b ∞ (volume.restrict (openCube z a))) {x x' : Vec d}
    (hx : x ∈ closure (openCube z a)) (hx' : x' ∈ closure (openCube z a))
    (r : ℝ) (hr : 0 < r)
    (hr_eq : r = ‖(toLp 2 (x - x') : EuclideanSpace ℝ (Fin d))‖) :
    ‖newtonField z a b x - newtonField z a b x'‖ ≤
      lpNorm b ∞ (volume.restrict (openCube z a)) * r *
        (5 + ((1 + 2 * d) * (2 : ℝ) ^ d) * max 0 (Real.log (Real.sqrt d * a / (2 * r)))) := by
  let Q := openCube z a
  let μ := volume.restrict Q
  let f (w y : Vec d) := b y • newtonKernel (toLp 2 (w - y))
  let N : Set (Vec d) := {y | ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ < 2 * r}
  let S := N ∩ Q
  let T := Nᶜ ∩ Q
  have hm : MeasurableSet N := by
    change MeasurableSet ((fun y : Vec d => ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖) ⁻¹' Iio (2 * r))
    apply MeasurableSet.preimage measurableSet_Iio
    exact measurable_norm.comp ((MeasurableEquiv.toLp 2 (Vec d)).measurable.comp
      (measurable_const.sub measurable_id))
  have hi := newton_field_integrableOn hd ha hb hx
  have hi' := newton_field_integrableOn hd ha hb hx'
  have hf : Integrable (fun y => f x y - f x' y) μ := hi.sub hi'
  have hN := near_load hd ha hb hx (S := S) inter_subset_right (by positivity : 0 < 2 * r)
    (fun y hy => hy.1)
  have hN' := near_load hd ha hb hx' (S := S) inter_subset_right (by positivity : 0 < 3 * r)
    (fun y hy => by
      have hn : ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ < 2 * r := hy.1
      have htri := norm_add_le (toLp 2 (x' - x) : EuclideanSpace ℝ (Fin d)) (toLp 2 (x - y))
      rw [show (toLp 2 (x' - x) : EuclideanSpace ℝ (Fin d)) + toLp 2 (x - y) =
        toLp 2 (x' - y) by
          change toLp 2 ((x' - x) + (x - y)) = _; congr 1; abel] at htri
      rw [show ‖(toLp 2 (x' - x) : EuclideanSpace ℝ (Fin d))‖ = r from
        (norm_sub_rev (toLp 2 x' : EuclideanSpace ℝ (Fin d)) (toLp 2 x)).trans hr_eq.symm] at htri
      linarith only [hn, htri])
  have hT := far_load hd ha hb hx hx' (S := T) inter_subset_right
    (hm.compl.inter (newton_cube_measurable z a)) r hr hr_eq
    (fun y hy => le_of_not_gt hy.1)
  calc
    _ = ‖∫ y, f x y - f x' y ∂μ‖ := congrArg norm (integral_sub hi hi').symm
    _ ≤ ∫ y, ‖f x y - f x' y‖ ∂μ := norm_integral_le_integral_norm _
    _ = (∫ y in S, ‖f x y - f x' y‖) + (∫ y in T, ‖f x y - f x' y‖) := by
      rw [← integral_add_compl hm hf.norm, Measure.restrict_restrict hm,
        Measure.restrict_restrict hm.compl]
    _ ≤ ((∫ y in S, ‖f x y‖) + (∫ y in S, ‖f x' y‖)) +
        (∫ y in T, ‖f x y - f x' y‖) := by
      apply add_le_add_left
      rw [← integral_add (hi.mono_set (show S ⊆ Q from inter_subset_right)).norm
        (hi'.mono_set (show S ⊆ Q from inter_subset_right)).norm]
      exact integral_mono (hf.norm.mono_measure (Measure.restrict_mono_set volume inter_subset_right))
        ((hi.mono_set (show S ⊆ Q from inter_subset_right)).norm.add
          (hi'.mono_set (show S ⊆ Q from inter_subset_right)).norm) (fun y => norm_sub_le _ _)
    _ ≤ _ := by
      have h := add_le_add (add_le_add hN hN') hT
      exact h.trans_eq (by ring)

/-- The Newtonian divergence lift has a logarithmic modulus of continuity
on the closed cube, with a dimension-only constant (Lemma 3.7). -/
theorem logModulus (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (a : ℝ) (b : Vec d → ℝ),
      0 < a → MemLp b ∞ (volume.restrict (openCube z a)) →
      ∀ x ∈ closure (openCube z a), ∀ x' ∈ closure (openCube z a),
        let r := ‖(toLp 2 (x - x') : EuclideanSpace ℝ (Fin d))‖
        ‖newtonField z a b x - newtonField z a b x'‖ ≤
          C * r * (1 + max 0 (Real.log (a / r))) * lpNorm b ∞ (volume.restrict (openCube z a)) := by
  let K : ℝ := (1 + 2 * d) * (2 : ℝ) ^ d
  let D : ℝ := Real.sqrt d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD : 0 < D := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  let C := 5 + K * (1 + max 0 (Real.log D)) + 2 * (d + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro z a b ha hb x hx x' hx' r
  let B := lpNorm b ∞ (volume.restrict (openCube z a))
  have hB : 0 ≤ B := lpNorm_nonneg
  have hr0 : 0 ≤ r := norm_nonneg _
  by_cases hr : r = 0
  · have he : x = x' := sub_eq_zero.mp ((toLp_eq_zero 2).mp (norm_eq_zero.mp hr))
    subst x'
    simp [r]
  have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
  by_cases hlarge : a < r
  · have hsize := norm_sub_le (newtonField z a b x) (newtonField z a b x')
    have h1 := newton_field_norm_le (by omega : 0 < d) ha hb hx
    have h2 := newton_field_norm_le (by omega : 0 < d) ha hb hx'
    have hC' : 2 * (d + 1 : ℝ) ≤ C := by
      dsimp [C]
      have hnon : 0 ≤ K * (1 + max 0 (Real.log D)) := by positivity
      linarith only [hnon]
    calc
      _ ≤ 2 * (d + 1) * a * B := (hsize.trans (add_le_add h1 h2)).trans_eq (by ring)
      _ ≤ C * r * B := by gcongr
      _ ≤ _ := by
        have hlog : 1 ≤ 1 + max 0 (Real.log (a / r)) := by linarith [le_max_left 0 (Real.log (a / r))]
        calc
          _ = C * r * 1 * B := by ring
          _ ≤ _ := by gcongr
  · have hsplit := split_estimate (by omega : 0 < d) ha hb hx hx' r hrp rfl
    let l := max 0 (Real.log (a / r))
    let m := max 0 (Real.log D)
    have hl : 0 ≤ l := le_max_left _ _
    have hm : 0 ≤ m := le_max_left _ _
    have hlog : max 0 (Real.log (D * a / (2 * r))) ≤ m + l := by
      apply max_le (by positivity)
      calc
        _ ≤ Real.log (D * (a / r)) := Real.log_le_log (by positivity) (by
          rw [show D * a / (2 * r) = D * (a / r) / 2 by ring]; linarith [show 0 ≤ D * (a / r) by positivity])
        _ = Real.log D + Real.log (a / r) := Real.log_mul hD.ne' (div_pos ha hrp).ne'
        _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)
    have hcoef : 5 + K * max 0 (Real.log (D * a / (2 * r))) ≤ C * (1 + l) := by
      calc
        _ ≤ 5 + K * (m + l) := by gcongr
        _ ≤ C * (1 + l) := by
          dsimp [C]
          nlinarith only [hK, hl, hm, Nat.cast_nonneg (α := ℝ) d,
            mul_nonneg hK hm, mul_nonneg (mul_nonneg hK hm) hl,
            mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hl]
    calc
      _ ≤ B * r * (5 + K * max 0 (Real.log (D * a / (2 * r)))) := hsplit
      _ ≤ B * r * (C * (1 + l)) := mul_le_mul_of_nonneg_left hcoef (mul_nonneg hB hr0)
      _ = _ := by dsimp [l]; ring

end SpontaneousStochasticity.Deductions.Newton
