module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Load
import SpontaneousStochasticity.Bilinear.LoadContinuity
import SpontaneousStochasticity.LocalBlock.HolderClosure
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.HolderCalculus
import Algsuperdiff.Section5.Provider.DivergenceContraction
import Algsuperdiff.Section5.Support.ShellPerturbation

/-! # Hölder control of the divergence load with an arbitrary centering point -/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalAnalysis

open Homogenization MeasureTheory Pairing Perturb Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support Algsuperdiff.Section5.Provider
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

theorem pointwise_sup {f : Vec d → ℝ} (hf : Continuous f) {z : Vec d} {j : ℤ} :
    let U := cube z j
    let A := eLpNorm f ∞ (volume.restrict U)
    A ≠ ∞ ∧ ∀ x ∈ U, f x ≤ A.toReal := by
  intro U A
  have hm := memLp_top_cube (z := z) (j := j) hf.continuousOn
  have ht : A ≠ ∞ := hm.eLpNorm_ne_top
  refine ⟨ht, ?_⟩
  have ha : (fun x => max (f x) A.toReal) =ᵐ[volume.restrict U] fun _ => A.toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict U)] with x hx
    rw [← eLpNorm_exponent_top hm.aestronglyMeasurable, ← ofReal_norm] at hx
    exact max_eq_right ((le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal ht).mp hx))
  intro x hx
  exact max_eq_right_iff.mp
    (Measure.eqOn_open_of_ae_eq ha (cube_open z j) (hf.max continuous_const).continuousOn
      continuousOn_const hx)

theorem first_derivative {H : Vec d → Mat d} (hH : ContDiff ℝ 2 H) (z : Vec d) (j : ℤ) :
    let U := cube z j
    let A := eLpNorm (fun x => ShellField.matrixDerivativeNorm (fderiv ℝ H x)) ∞
      (volume.restrict U)
    A ≠ ∞ ∧ ∀ x ∈ U, ‖fderiv ℝ H x‖ ≤ (d : ℝ) * A.toReal := by
  obtain ⟨ht, h⟩ := pointwise_sup (z := z) (j := j)
    (ShellField.matrixDerivativeNorm_continuous.comp (hH.continuous_fderiv (by norm_num)))
  exact ⟨ht, fun x hx => (norm_le_dim_mul_matrixDerivativeNorm _).trans
    (mul_le_mul_of_nonneg_left (h x hx) (Nat.cast_nonneg _))⟩

private theorem divergence {H : Vec d → Mat d} (hH : ContDiff ℝ 2 H) (z : Vec d) (j : ℤ) :
    let U := cube z j
    let A := eLpNorm (fun x => ShellField.matrixDerivativeNorm (fderiv ℝ H x)) ∞
      (volume.restrict U)
    let B := eLpNorm (fun x => ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ H) x))
      ∞ (volume.restrict U)
    let D := HilbertVec.ofVec ∘ blockColumnDivergence H
    A ≠ ∞ ∧ B ≠ ∞ ∧
    (∀ x ∈ U, ‖D x‖ ≤ (d : ℝ) ^ 3 * A.toReal) ∧
    ∀ x ∈ U, ∀ y ∈ U, ‖D x - D y‖ ≤ (d : ℝ) ^ 3 * B.toReal * euclideanDist x y := by
  intro U A B D
  obtain ⟨ht, ha⟩ := first_derivative hH z j
  have hD : ContDiff ℝ 1 (fderiv ℝ H) := ((contDiff_succ_iff_fderiv (n := 1)).mp hH).2.2
  obtain ⟨ht', hb⟩ := pointwise_sup (z := z) (j := j)
    (ShellField.matrixSecondDerivativeNorm_continuous.comp (hD.continuous_fderiv one_ne_zero))
  have hd (x : Vec d) := (hH.differentiable (by norm_num) x).hasFDerivAt
  have hbound (x : Vec d) (hx : x ∈ U) :
      ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ (d : ℝ) * B.toReal :=
    (norm_le_dim_mul_matrixSecondDerivativeNorm _).trans
      (mul_le_mul_of_nonneg_left (hb x hx) (Nat.cast_nonneg _))
  have hc : Convex ℝ U := by
    rw [show U = Metric.ball z ((3 : ℝ) ^ j / 2) from
      Classical.openCube_eq_supBall z (by positivity)]
    exact convex_ball _ _
  refine ⟨ht, ht',?_,?_⟩
  · intro x hx
    refine (HilbertVec.norm_ofVec_le_mul_norm (matFieldDiv H x)).trans ?_
    have h := (norm_matFieldDiv_le (hd x)).trans
      (mul_le_mul_of_nonneg_left (ha x hx) (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)).trans_eq (by ring)
  · intro x hx y hy
    have he := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun p _ => (hD.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt) hbound hy hx
    have hdist : ‖x - y‖ ≤ euclideanDist x y := by
      rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
      exact HilbertVec.norm_le_norm_ofVec _
    have h := (norm_matFieldDiv_sub_le (hd x) (hd y)).trans (mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_left hdist (by positivity))) (Nat.cast_nonneg _))
    change ‖HilbertVec.ofVec (matFieldDiv H x - matFieldDiv H y)‖ ≤ _
    exact (HilbertVec.norm_ofVec_le_mul_norm _).trans
      ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)).trans_eq (by ring))

theorem closed_increment {α : ℝ} (ha : 0 < α) {j : ℤ} {z : Vec d} {w : Vec d → ℝ}
    (hw : pairingHolderSeminormOn (closure (cube z j)) α w < ∞)
    {x y : Vec d} (hx : x ∈ closure (cube z j)) (hy : y ∈ closure (cube z j)) :
    |w x - w y| ≤ (pairingHolderSeminormOn (cube z j) α w).toReal *
      ((d : ℝ) * (3 : ℝ) ^ j) ^ α := by
  have hc := Bilinear.bilinear_continuousOn_of_finite_holder ha hw
  have ht := lt_of_le_of_lt (perturb_holder_mono subset_closure) hw
  have hle := LocalBlock.localBlock_holderSeminorm_closure α ha w hc ht
  have hdist : euclideanDist x y ≤ (d : ℝ) * (3 : ℝ) ^ j := by
    rw [cube, Classical.closure_openCube_eq_supClosedBall _ (by positivity),
      Metric.mem_closedBall] at hx hy
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    refine (HilbertVec.norm_ofVec_le_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [← dist_eq_norm]
    linarith only [hx, hy, dist_triangle_right x y z]
  rw [← Real.norm_eq_abs]
  exact (perturb_pair_norm_le hw hx hy).trans (mul_le_mul (ENNReal.toReal_mono ht.ne hle)
    (Real.rpow_le_rpow (euclideanDist_nonneg _ _) hdist ha.le)
    (Real.rpow_nonneg (euclideanDist_nonneg _ _) _) ENNReal.toReal_nonneg)

private theorem product_bound {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1) {j : ℤ} {z : Vec d}
    {w : Vec d → ℝ} (hw : pairingHolderSeminormOn (closure (cube z j)) α w < ∞)
    {b : Vec d} (hb : b ∈ closure (cube z j)) {D : Vec d → Vec d} {A B : ℝ}
    (hB : 0 ≤ B)
    (hn : ∀ x ∈ cube z j, ‖HilbertVec.ofVec (D x)‖ ≤ A)
    (hl : ∀ x ∈ cube z j, ∀ y ∈ cube z j,
      ‖HilbertVec.ofVec (D x) - HilbertVec.ofVec (D y)‖ ≤ B * euclideanDist x y) :
    pairingHolderSeminormOn (cube z j) α (HilbertVec.ofVec ∘ fun x => (w x - w b) • D x) ≤
      ENNReal.ofReal ((pairingHolderSeminormOn (cube z j) α w).toReal *
        (A + ((d : ℝ) * (3 : ℝ) ^ j) * B)) := by
  let P := (pairingHolderSeminormOn (cube z j) α w).toReal
  let R := (d : ℝ) * (3 : ℝ) ^ j
  have hp : 0 ≤ P := ENNReal.toReal_nonneg
  have hr : 0 ≤ R := by unfold R; positivity
  have he : R ^ α * R ^ (1 - α) = R := by
    rcases hr.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow ha.ne', zero_mul]
    · rw [← Real.rpow_add h, add_sub_cancel, Real.rpow_one]
  apply perturb_holder_le_of_pairs
  intro x hx y hy
  let t := euclideanDist x y
  let v := HilbertVec.ofVec ∘ D
  have hxy := perturb_pair_norm_le (lt_of_le_of_lt (perturb_holder_mono subset_closure) hw) hx hy
  have hyb := closed_increment ha hw (subset_closure hy) hb
  have hpow : t ≤ R ^ (1 - α) * t ^ α := by
    simpa only [Real.rpow_one] using perturb_holder_power_le (by positivity) ha ha' hx hy
  have ht : 0 ≤ t := euclideanDist_nonneg _ _
  change ‖(w x - w b) • v x - (w y - w b) • v y‖ ≤ _
  rw [show (w x - w b) • v x - (w y - w b) • v y =
      (w x - w y) • v x + (w y - w b) • (v x - v y) by
    simp only [sub_smul, smul_sub]; abel]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs (w y - w b)]
  calc
    _ ≤ (P * t ^ α) * A + (P * R ^ α) * (B * (R ^ (1 - α) * t ^ α)) :=
      add_le_add (mul_le_mul hxy (hn x hx) (norm_nonneg _) (by positivity))
        (mul_le_mul hyb ((hl x hx y hy).trans (mul_le_mul_of_nonneg_left hpow hB))
          (norm_nonneg _) (by positivity))
    _ = P * (A + R * B) * t ^ α := by linear_combination P * B * t ^ α * he

theorem power_split (m : ℤ) (β : ℝ) :
    (3 : ℝ) ^ ((1 - β) * (m : ℝ)) = (3 : ℝ) ^ m * (3 : ℝ) ^ (-β * (m : ℝ)) := by
  rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 1
  ring

private theorem scale_product (hd : 1 ≤ d) (m : ℤ) (k : ℕ) (β : ℝ)
    {A B P : ℝ} (ha : 0 ≤ A) (hp : 0 ≤ P) :
    (3 : ℝ) ^ ((1 - β) * (m : ℝ)) *
      (P * ((d : ℝ) ^ 3 * A + ((d : ℝ) * (3 : ℝ) ^ (m + k)) * ((d : ℝ) ^ 3 * B))) ≤
      ((d : ℝ) ^ 4 * 3 ^ k) * ((3 : ℝ) ^ m * A + (3 : ℝ) ^ (2 * m) * B) *
        ((3 : ℝ) ^ (-β * (m : ℝ)) * P) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  rw [power_split, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast,
    two_mul m, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  have he : (d : ℝ) ^ 3 * A ≤ (d : ℝ) ^ 3 * A * (d * 3 ^ k) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hd' hk)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left he _) hp) (by positivity)).trans_eq (by ring)

/-- Recentering at a closed-cube value costs at most one factor of the
ratio of the side length to the derivative scale. -/
theorem load_product (hd : 1 ≤ d) (m : ℤ) (k : ℕ) (z : Vec d) {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 4) {H : Vec d → Mat d} (hH : ContDiff ℝ 2 H)
    (w : Vec d → ℝ) (hw : pairingHolderSeminormOn (closure (cube z (m + k))) (1 - β) w < ∞)
    (b : Vec d) (hb : b ∈ closure (cube z (m + k))) :
    let U := cube z (m + k)
    loadSize m β 1 U (fun x => (w x - w b) • blockColumnDivergence H x) ≤
      ENNReal.ofReal ((d : ℝ) ^ 4 * 3 ^ k) * forcingHolderGauge m 1 U H *
        (ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) * pairingHolderSeminormOn U (1 - β) w) := by
  intro U
  let A := eLpNorm (fun x => ShellField.matrixDerivativeNorm (fderiv ℝ H x)) ∞
    (volume.restrict U)
  let B := eLpNorm (fun x => ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ H) x))
    ∞ (volume.restrict U)
  have ht : pairingHolderSeminormOn U (1 - β) w < ∞ := lt_of_le_of_lt (perturb_holder_mono subset_closure) hw
  obtain ⟨ha, hb', hn, hl⟩ := divergence hH z (m + k)
  have he := product_bound (by linarith only [hβ']) (sub_le_self _ hβ) hw hb
    (D := blockColumnDivergence H) (B := (d : ℝ) ^ 3 * B.toReal) (by positivity) hn hl
  have hG : forcingHolderGauge m 1 U H = ENNReal.ofReal
      ((3 : ℝ) ^ m * A.toReal + (3 : ℝ) ^ (2 * m) * B.toReal) := by
    rw [forcingHolderGauge, inv_one, ENNReal.ofReal_one, one_mul,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb']
  rw [loadSize, inv_one, one_mul, hG]
  refine (mul_le_mul' le_rfl he).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_toReal ht.ne, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (scale_product hd m k β ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg)

end SpontaneousStochasticity.BlockExpansion.LocalAnalysis
