module

public import SpontaneousStochasticity.BlockExpansion.AffineGroup.Comparison
import SpontaneousStochasticity.LocalBlock.CellColors
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! # Uniform finite covers and bounds for the derivative gauge -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.AffineGroup

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing
open Interfaces.Dirmean Interfaces.Blocksetup Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Algsuperdiff.Frozen.Assumptions

theorem child_subset {m k : ℤ} (hk : 2 ≤ k) {x y : Vec d} (hy : y ∈ cube x (m+k)) :
    cube y (m+2) ⊆ cube x (m+(k-1)+2) := by
  unfold cube at *
  rw [Classical.openCube_eq_supBall x (by positivity)] at hy
  rw [Classical.openCube_eq_supBall y (by positivity), Classical.openCube_eq_supBall x (by positivity)]
  intro t ht
  have hh : (3:ℝ)^(m+2) ≤ 3^(m+k) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [Metric.mem_ball] at ht hy ⊢
  refine (dist_triangle t y x).trans_lt ?_
  rw [show m+(k-1)+2 = m+k+1 by omega, zpow_add_one₀ (by norm_num : (3:ℝ) ≠ 0)]
  linarith only [ht,hy,hh,show (0:ℝ) < 3^(m+k) by positivity]

private theorem separation {j : ℤ} {y z : Vec d} (hy : OnGrid j y) (hz : OnGrid j z)
    (hyz : y ≠ z) : (3 : ℝ)^j ≤ dist y z := by
  obtain ⟨a,rfl⟩ := hy
  obtain ⟨b,rfl⟩ := hz
  have hab : a ≠ b := by rintro rfl; exact hyz rfl
  obtain ⟨i,hi⟩ := LocalBlock.localBlock_color_center_gap 1 (by norm_num) hab (by simp)
  norm_num at hi
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [← Real.norm_eq_abs] at hi
  exact hi.trans (norm_le_pi_norm ((fun i => (a i : ℝ)) - fun i => (b i : ℝ)) i)

/-- The same cover by small cubes bounds the number of fine lattice
points and the derivative gauge. The count depends only on dimension and width. -/
theorem finite_cover (d N : ℕ) :
    ∃ J : ℕ, ∀ (m : ℤ) (x : Vec d),
    ∃ S : Finset (Vec d), S.card ≤ J ∧
      (∀ y ∈ cube x (m+N), ∃ z ∈ S, y ∈ cube z (m-1)) ∧
      ∀ G : Finset (Vec d), (∀ y ∈ G, OnGrid (m-1) y ∧ y ∈ cube x (m+N)) → G.card ≤ J := by
  classical
  let R := (3 : ℝ)^(N+1)
  obtain ⟨T, _, ht, hc⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Vec d) (R/2)) (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨ht.toFinset.card, ?_⟩
  intro m x
  let a := (3 : ℝ)^(m-1)
  have ha : 0 < a := by unfold a; positivity
  let S := ht.toFinset.image (fun t => x + a • t)
  have hS : S.card ≤ ht.toFinset.card := Finset.card_image_le
  have cover : ∀ y ∈ cube x (m+N), ∃ z ∈ S, y ∈ cube z (m-1) := by
    intro y hy
    let w := a⁻¹ • (y-x)
    have hw : w ∈ Metric.closedBall (0 : Vec d) (R/2) := by
      rw [Metric.mem_closedBall, dist_zero_right, show w = a⁻¹ • (y-x) from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha, ← dist_eq_norm]
      rw [cube, Classical.openCube_eq_supBall x (by positivity), Metric.mem_ball] at hy
      refine hy.le.trans_eq ?_
      unfold a R
      rw [← mul_div_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (3:ℝ) ≠ 0)]
      push_cast
      congr 2
      omega
    obtain ⟨t,ht',hw'⟩ := Set.mem_iUnion₂.mp (hc hw)
    refine ⟨x + a • t, Finset.mem_image.mpr ⟨t, ht.mem_toFinset.mpr ht', rfl⟩, ?_⟩
    rw [cube, Classical.openCube_eq_supBall _ ha, Metric.mem_ball, dist_eq_norm]
    have he : y - (x + a • t) = a • (w-t) := by
      rw [smul_sub, show a • w = y-x from smul_inv_smul₀ ha.ne' _]
      abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    rw [Metric.mem_ball, dist_eq_norm] at hw'
    exact (mul_lt_mul_of_pos_left hw' ha).trans_eq (by ring)
  refine ⟨S, hS, cover, ?_⟩
  intro G hG
  choose! f hf hf' using fun y (hy : y ∈ G) => cover y (hG y hy).2
  refine (Finset.card_le_card_of_injOn f hf ?_).trans hS
  intro y hy z hz he
  by_contra hn
  have h1 := hf' y hy
  have h2 := hf' z hz
  rw [he, cube, Classical.openCube_eq_supBall _ ha, Metric.mem_ball] at h1
  rw [cube, Classical.openCube_eq_supBall _ ha, Metric.mem_ball] at h2
  have h3 := separation (hG y hy).1 (hG z hz).1 hn
  linarith only [h1,h2,h3,dist_triangle_right y z (f z)]

private theorem sup_cover (f : Vec d → ℝ) (hf : Continuous f)
    {U : Set (Vec d)} (hU : MeasurableSet U) {j : ℤ} {S : Finset (Vec d)}
    (hc : ∀ x ∈ U, ∃ z ∈ S, x ∈ cube z j) :
    eLpNorm f ∞ (volume.restrict U) ≤ ∑ z ∈ S, eLpNorm f ∞ (volume.restrict (cube z j)) := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  have h (z : Vec d) : ∀ᵐ x ∂volume, x ∈ cube z j →
      ‖f x‖ₑ ≤ eLpNorm f ∞ (volume.restrict (cube z j)) := by
    apply (ae_restrict_iff' (Resolvent.killed_openCube_domain z ((3:ℝ)^j)).isOpen.measurableSet).mp
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact enorm_ae_le_eLpNormEssSup _ _
  apply (ae_restrict_iff' hU).mpr
  filter_upwards [ae_ball_iff (S := (↑S : Set (Vec d))) S.countable_toSet |>.mpr (fun z _ => h z)] with x hx hxU
  obtain ⟨z,hz,hxz⟩ := hc x hxU
  exact (hx z hz hxz).trans (Finset.single_le_sum (f := fun z => eLpNorm f ∞ (volume.restrict (cube z j)))
    (fun _ _ => bot_le) hz)

theorem gauge_cover (H : Vec d → Mat d) (hH : ContDiff ℝ 2 H)
    {U : Set (Vec d)} (hU : MeasurableSet U) {m j : ℤ} {S : Finset (Vec d)}
    (hc : ∀ x ∈ U, ∃ z ∈ S, x ∈ cube z j) :
    forcingHolderGauge m 1 U H ≤ ∑ z ∈ S, forcingHolderGauge m 1 (cube z j) H := by
  have h1 := ShellField.matrixDerivativeNorm_continuous.comp (hH.continuous_fderiv (by norm_num))
  have h2 := ShellField.matrixSecondDerivativeNorm_continuous.comp
    ((hH.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  unfold forcingHolderGauge
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_right (add_le_add (mul_le_mul_right (sup_cover _ h1 hU hc) _)
    (mul_le_mul_right (sup_cover _ h2 hU hc) _)) _

end SpontaneousStochasticity.BlockExpansion.AffineGroup
