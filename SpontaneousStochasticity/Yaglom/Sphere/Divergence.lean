module

public import SpontaneousStochasticity.Yaglom.Sphere.Cutoff
public import SpontaneousStochasticity.Yaglom.Sphere.Measure
import SpontaneousStochasticity.Yaglom.Sphere.Polar
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The divergence theorem for continuous fields with continuous weak divergence -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace SpontaneousStochasticity.Yaglom.Sphere

variable {d : ℕ}

private theorem norm_radial_smul {t : ℝ} (ht : 0 ≤ t) (e : S d) : ‖t • e.1‖ = t := by
  rw [norm_smul, Real.norm_of_nonneg ht, norm_direction, mul_one]

private theorem radial_smul_mem_ball {r0 t : ℝ} (ht : t ∈ Ioo 0 r0) (e : S d) :
    t • e.1 ∈ ball (0 : E d) r0 := by
  rw [mem_ball_zero_iff, norm_radial_smul ht.1.le]
  exact ht.2

private theorem continuous_normal_component {r r0 : ℝ} {F : E d → E d}
    (hF : ContinuousOn F (ball 0 r0)) (hr : r ∈ Ioo 0 r0) :
    Continuous (fun e : S d ↦ inner ℝ (F (r • e.1)) e.1) := by
  have hc : Continuous (fun e : S d ↦ r • e.1) :=
    (continuous_subtype_val : Continuous (fun e : S d ↦ e.1)).const_smul r
  have hcomp : Continuous (fun e : S d ↦ F (r • e.1)) :=
    hF.comp_continuous hc (radial_smul_mem_ball hr)
  exact hcomp.inner (continuous_subtype_val : Continuous (fun e : S d ↦ e.1))

private noncomputable def fluxProfile (F : E d → E d) (t : ℝ) : ℝ :=
  t ^ (d - 1) * ∫ e : S d, inner ℝ (F (t • e.1)) e.1 ∂(volume : Measure (E d)).toSphere

private theorem continuousOn_fluxProfile {r0 : ℝ} {F : E d → E d}
    (hF : ContinuousOn F (ball 0 r0)) :
    ContinuousOn (fluxProfile F) (Ioo 0 r0) := by
  have hc : ContinuousOn (fun p : ℝ × S d ↦ F (p.1 • p.2.1)) (Ioo 0 r0 ×ˢ univ) :=
    hF.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun p hp ↦ radial_smul_mem_ball hp.1 p.2)
  have he : ContinuousOn (fun p : ℝ × S d ↦
      inner ℝ (F (p.1 • p.2.1)) p.2.1) (Ioo 0 r0 ×ˢ univ) :=
    hc.inner (continuous_subtype_val.comp continuous_snd).continuousOn
  exact ((continuous_id.pow _).continuousOn).mul
    (continuousOn_integral_of_compact_support (μ := (volume : Measure (E d)).toSphere)
      isCompact_univ he (fun _ _ _ h ↦ (h (mem_univ _)).elim))

private theorem integrable_of_closedBall {R : ℝ} {f : E d → ℝ}
    (hc : ContinuousOn f (closedBall 0 R)) (hz : ∀ x ∉ closedBall 0 R, f x = 0) :
    Integrable f := by
  apply (integrableOn_iff_integrable_of_support_subset (fun x hx ↦ by
    by_contra hn
    exact hx (hz x hn))).mp
  exact hc.integrableOn_compact (isCompact_closedBall _ _)

private theorem integrable_mul_ballCutoff {r R r0 : ℝ} {g : E d → ℝ}
    (hg : ContinuousOn g (ball 0 r0)) (hr : 0 ≤ r) (hrR : r < R) (hRr0 : R < r0) :
    Integrable (fun y ↦ g y * ballCutoff r R y) := by
  apply integrable_of_closedBall
    ((hg.mono (closedBall_subset_ball hRr0)).mul (contDiff_ballCutoff r R).continuous.continuousOn)
  intro x hx
  have hnot : x ∉ tsupport (ballCutoff r R) :=
    fun h ↦ hx (tsupport_ballCutoff_subset hr hrR h)
  change g x * ballCutoff r R x = 0
  rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

private theorem integrable_fderiv_ballCutoff {r R r0 : ℝ} {F : E d → E d}
    (hF : ContinuousOn F (ball 0 r0)) (hr : 0 ≤ r) (hrR : r < R) (hRr0 : R < r0) :
    Integrable (fun y ↦ fderiv ℝ (ballCutoff r R) y (F y)) := by
  apply integrable_of_closedBall
    (((contDiff_ballCutoff r R).continuous_fderiv (by simp)).continuousOn.clm_apply
      (hF.mono (closedBall_subset_ball hRr0)))
  intro x hx
  have hnot : x ∉ tsupport (ballCutoff r R) :=
    fun h ↦ hx (tsupport_ballCutoff_subset hr hrR h)
  rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply]

private theorem integral_cutoff_gradient {r R r0 : ℝ} {F : E d → E d}
    (hd : 1 ≤ d) (hF : ContinuousOn F (ball 0 r0)) (hr : 0 < r)
    (hrR : r < R) (hRr0 : R < r0) :
    -(∫ y, fderiv ℝ (ballCutoff r R) y (F y)) =
      ∫ t in r..R, fluxProfile F t * radialWeight r R t := by
  rw [integral_volume_polar hd (integrable_fderiv_ballCutoff hF hr.le hrR hRr0),
    ← integral_neg]
  calc
    _ = ∫ t in Ioi (0 : ℝ), fluxProfile F t * radialWeight r R t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp
      simp_rw [fderiv_ballCutoff_smul r R t ht.out, integral_const_mul]
      unfold fluxProfile
      ring
    _ = _ := by
      rw [intervalIntegral.integral_of_le hrR.le, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun t ht ↦ hr.trans_le ht.1) ?_
      intro t ht
      rw [radialWeight_eq_zero hr.le hrR ht.1 ht.2, mul_zero]

private theorem eventually_outer_radius {r b : ℝ} (hrb : r < b) :
    ∀ᶠ R in 𝓝[>] r, r < R ∧ R < b := by
  have hleft : ∀ᶠ R in 𝓝[>] r, r < R := self_mem_nhdsWithin
  have hright : ∀ᶠ R in 𝓝[>] r, R < b :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrb)
  exact hleft.and hright

private theorem tendsto_integral_ballCutoff {r r0 : ℝ} {g : E d → ℝ}
    (hg : ContinuousOn g (ball 0 r0)) (hr : 0 < r) (hrr0 : r < r0) :
    Tendsto (fun R ↦ ∫ y, g y * ballCutoff r R y) (𝓝[>] r)
      (𝓝 (∫ y in ball 0 r, g y)) := by
  let b := (r + r0) / 2
  have hrb : r < b := by dsimp [b]; linarith
  have hbr0 : b < r0 := by dsimp [b]; linarith
  let B : Set (E d) := closedBall 0 b
  have hbound : Integrable (B.indicator (fun y ↦ ‖g y‖)) := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact ((hg.mono (closedBall_subset_ball hbr0)).integrableOn_compact
      (isCompact_closedBall _ _)).norm
  rw [← integral_indicator measurableSet_ball]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbound ?_
  · filter_upwards [eventually_outer_radius hrb] with R hR
    exact (integrable_mul_ballCutoff hg hr.le hR.1 (hR.2.trans hbr0)).aestronglyMeasurable
  · filter_upwards [eventually_outer_radius hrb] with R hR
    filter_upwards with y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, norm_mul, ballCutoff_eq_radial]
      have h := radialCutoff_mem_Icc r R ‖y‖
      rw [Real.norm_of_nonneg h.1]
      exact mul_le_of_le_one_right (norm_nonneg _) h.2
    · have hby : b < ‖y‖ := lt_of_not_ge (fun h ↦ hy (mem_closedBall_zero_iff.mpr h))
      rw [indicator_of_notMem hy, ballCutoff_eq_radial,
        radialCutoff_eq_zero hr.le hR.1 (hR.2.trans hby).le, mul_zero, norm_zero]
  · have hs : ∀ᵐ y : E d ∂volume, y ∉ sphere (0 : E d) r := by
      rw [ae_iff]
      change (volume : Measure (E d)) {y | ¬ y ∉ sphere (0 : E d) r} = 0
      simpa only [not_not, ofPred_mem_eq] using
        (volume : Measure (E d)).addHaar_sphere_of_ne_zero 0 hr.ne'
    filter_upwards [hs] with y hy
    refine tendsto_const_nhds.congr' ?_
    have hne : ‖y‖ ≠ r := fun h ↦ hy (mem_sphere_zero_iff_norm.mpr h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [eventually_outer_radius hrb] with R hR
      rw [indicator_of_mem (mem_ball_zero_iff.mpr hlt), ballCutoff_eq_radial,
        radialCutoff_eq_one (norm_nonneg _) hlt.le hR.1, mul_one]
    · filter_upwards [eventually_outer_radius hgt] with R hR
      rw [indicator_of_notMem (fun hy' ↦ hgt.not_gt (mem_ball_zero_iff.mp hy')),
        ballCutoff_eq_radial, radialCutoff_eq_zero hr.le hR.1 hR.2.le, mul_zero]

private theorem tendsto_radial_average {p : ℝ → ℝ} {r r0 : ℝ}
    (hp : ContinuousOn p (Ioo 0 r0)) (hr : 0 < r) (hrr0 : r < r0) :
    Tendsto (fun R ↦ ∫ t in r..R, p t * radialWeight r R t) (𝓝[>] r) (𝓝 (p r)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont := hp.continuousAt (isOpen_Ioo.mem_nhds ⟨hr, hrr0⟩)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
  filter_upwards [eventually_outer_radius (lt_min hrr0 (lt_add_of_pos_right r hδ))] with R hR
  have hrR := hR.1
  have hRr0 : R < r0 := hR.2.trans_le (min_le_left _ _)
  have hc : ContinuousOn p (Icc r R) :=
    hp.mono (fun _ ht ↦ ⟨hr.trans_le ht.1, ht.2.trans_lt hRr0⟩)
  have hw := continuous_radialWeight r R
  have hi : IntervalIntegrable (fun t ↦ (p t - p r) * radialWeight r R t) volume r R :=
    ((hc.sub continuousOn_const).mul hw.continuousOn).intervalIntegrable_of_Icc hrR.le
  have hj := ((continuous_const.mul hw).intervalIntegrable r R : IntervalIntegrable
    (fun t ↦ (ε / 2) * radialWeight r R t) volume r R)
  have hbound : ‖∫ t in r..R, (p t - p r) * radialWeight r R t‖ ≤ ε / 2 := calc
    _ ≤ ∫ t in r..R, ‖(p t - p r) * radialWeight r R t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hrR.le
    _ ≤ ∫ t in r..R, (ε / 2) * radialWeight r R t := by
      apply intervalIntegral.integral_mono_on hrR.le hi.norm hj
      intro t ht
      have hw0 := radialWeight_nonneg hr.le hrR (hr.trans_le ht.1)
      rw [norm_mul, Real.norm_of_nonneg hw0]
      apply mul_le_mul_of_nonneg_right _ hw0
      rw [← dist_eq_norm]
      apply (hclose ?_).le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hRt := hR.2.trans_le (min_le_right _ _)
      linarith [ht.2]
    _ = ε / 2 := by rw [intervalIntegral.integral_const_mul,
      intervalIntegral_radialWeight hr.le hrR, mul_one]
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  have hsub :
      (∫ t in r..R, (p t - p r) * radialWeight r R t) =
        (∫ t in r..R, p t * radialWeight r R t) - p r := by
    simp_rw [sub_mul]
    have hpw : IntervalIntegrable (fun t ↦ p t * radialWeight r R t) volume r R :=
      (hc.mul hw.continuousOn).intervalIntegrable_of_Icc hrR.le
    have hcw : IntervalIntegrable (fun t ↦ p r * radialWeight r R t) volume r R :=
      (hw.const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hpw hcw, intervalIntegral.integral_const_mul,
      intervalIntegral_radialWeight hr.le hrR, mul_one]
  rw [hsub] at hbound
  exact hbound.trans_lt (by linarith)

private theorem fluxProfile_eq_ballIntegral (hd : 1 ≤ d) {r0 : ℝ} {F : E d → E d}
    {g : E d → ℝ} (hF : ContinuousOn F (ball 0 r0)) (hg : ContinuousOn g (ball 0 r0))
    (hdiv : ∀ ψ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball 0 r0 → ∫ y, g y * ψ y = -∫ y, fderiv ℝ ψ y (F y))
    {r : ℝ} (hr : 0 < r) (hrr0 : r < r0) :
    fluxProfile F r = ∫ y in ball 0 r, g y := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (tendsto_radial_average (continuousOn_fluxProfile hF) hr hrr0)
    (tendsto_integral_ballCutoff hg hr hrr0)
  filter_upwards [eventually_outer_radius hrr0] with R hR
  rw [← integral_cutoff_gradient hd hF hr hR.1 hR.2]
  exact (hdiv _ (contDiff_ballCutoff r R) (hasCompactSupport_ballCutoff hr.le hR.1)
    ((tsupport_ballCutoff_subset hr.le hR.1).trans (closedBall_subset_ball hR.2))).symm

/-- The normalized boundary flux equals `r / d` times the ball mean of the continuous weak
divergence. Both the boundary flux and the divergence are integrable on their respective sets. -/
theorem dirMeasure_ball_divergence (hd : 1 ≤ d) {r0 : ℝ} (F : E d → E d) (g : E d → ℝ)
    (hF : ContinuousOn F (ball 0 r0)) (hg : ContinuousOn g (ball 0 r0))
    (hdiv : ∀ ψ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball 0 r0 → ∫ y, g y * ψ y = -∫ y, fderiv ℝ ψ y (F y))
    {r : ℝ} (hr : 0 < r) (hrr0 : r < r0) :
    Integrable (fun e : S d ↦ inner ℝ (F (r • e.1)) e.1) (dirMeasure d) ∧
    IntegrableOn g (ball 0 r) ∧
    ∫ e : S d, inner ℝ (F (r • e.1)) e.1 ∂dirMeasure d =
      (r / (d : ℝ)) * (((volume : Measure (E d)).real (ball 0 r))⁻¹ *
        ∫ y in ball 0 r, g y) := by
  let := dirMeasure_isProbabilityMeasure hd
  refine ⟨(continuous_normal_component hF ⟨hr, hrr0⟩).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_, ?_⟩
  · exact ((hg.mono (closedBall_subset_ball hrr0)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  · rw [← fluxProfile_eq_ballIntegral hd hF hg hdiv hr hrr0, dirMeasure,
      integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, smul_eq_mul,
      ball_volume_scaling d hr]
    unfold fluxProfile
    have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    have hb := (ball_volume_pos d zero_lt_one).ne'
    have hpow : r ^ d = r * r ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    rw [hpow]
    field_simp [hd', hb, hr.ne', pow_ne_zero _ hr.ne']

end SpontaneousStochasticity.Yaglom.Sphere
