module

import SpontaneousStochasticity.Deductions.FellerEndpoint.Weighted
public import SpontaneousStochasticity.Deductions.FellerEndpoint.Occupation
import SpontaneousStochasticity.Deductions.FellerEndpoint.LocalData
import SpontaneousStochasticity.Domain.Close.GradientTest
import SpontaneousStochasticity.CurrentResults.Defects.Physical
import SpontaneousStochasticity.Gauge.Covariance
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction
import SpontaneousStochasticity.Classical.CubeGeometry
public import SpontaneousStochasticity.Resolvent.MaxPrinciple
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # The uniform local estimate along the exhaustion by killed cubes -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open Filter Homogenization MeasureTheory TopologicalSpace Set Yaglom CurrentResults
open DivergenceFormProcess.Form PathResults Resolvent
open scoped Distributions BoundedContinuousFunction ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {γ : ℝ}

theorem cube_le {M N : ℕ+} (h : M ≤ N) : triadicCube d M ≤ triadicCube d N := by
  change openCube (0 : Vec d) ((3 : ℝ)^M.val) ⊆ openCube 0 ((3 : ℝ)^N.val)
  rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (show M.val ≤ N.val from h)) (by norm_num))

theorem cube_closure_subset {M N : ℕ+} (h : M < N) :
    closure (triadicCube d M : Set (Vec d)) ⊆ (triadicCube d N : Set (Vec d)) := by
  change closure (openCube (0 : Vec d) ((3 : ℝ)^M.val)) ⊆ openCube 0 ((3 : ℝ)^N.val)
  rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball
    (div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) (show M.val < N.val from h)) (by norm_num)))

theorem cube_closure_compact (M : ℕ+) : IsCompact (closure (triadicCube d M : Set (Vec d))) :=
  (CurrentResults.Defects.cube_domain d M).2.1.isBounded.isCompact_closure

/-- A nonnegative compactly supported weight equal to one on a neighborhood of the
closed inner cube. -/
theorem cube_cutoff (M : ℕ+) :
    ∃ η : Vec d →ᵇ ℝ, HasCompactSupport η ∧
      tsupport (⇑η) ⊆ (triadicCube d (M+1) : Set (Vec d)) ∧ (∀ x, 0 ≤ η x) ∧
      closure (triadicCube d M : Set (Vec d)) ⊆ interior {x | η x = 1} := by
  obtain ⟨χ, hχ, h1⟩ := SpontaneousStochasticity.Domain.domain_exists_nonneg_cutoff
    (triadicCube d (M+1)) (cube_closure_compact M) (cube_closure_subset (by
      change M.val < (M+1).val
      simp))
  let η : Vec d →ᵇ ℝ := (⟨⟨χ, χ.continuous⟩, χ.hasCompactSupport⟩ :
    CompactlySupportedContinuousMap (Vec d) ℝ).toBoundedContinuousFunction
  exact ⟨η, χ.hasCompactSupport, χ.tsupport_subset, hχ, h1⟩

/-- The nonnegative killed mean has nonnegative values. -/
theorem killedMean_nonneg (L : Vec d → PathLaw d) (Q : Opens (Vec d))
    (lam : ℝ) (η : Vec d →ᵇ ℝ) (hη : ∀ x, 0 ≤ η x) (x : Vec d) :
    0 ≤ killedMean L Q lam η x := by
  unfold killedMean Viscous.occupationIntegral
  exact integral_nonneg fun w => integral_nonneg fun t => mul_nonneg (Real.exp_pos _).le (hη _)

/-- Testing the primal solution by the reversed weight times the solution and
the reversed equation by the squared solution bounds the local energy,
uniformly in the outer cube. -/
theorem restricted_killed_energy [NeZero d] (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (s : OmegaReg d γ) (ν : PosReal) {L Lr : Vec d → PathLaw d}
    (hL : IsViscousPathFamily hg s ν L)
    (hLr : IsViscousPathFamily hg (Gauge.negateOmegaReg s) ν Lr)
    (M N : ℕ+) (hMN : M+1 ≤ N) (f η : Vec d →ᵇ ℝ)
    (hη : ∀ x, 0 ≤ η x) (hsupp : tsupport (⇑η) ⊆ (triadicCube d (M+1) : Set (Vec d)))
    (b : ℝ) (hb : 0 < b)
    (hlo : ∀ x ∈ (triadicCube d M : Set (Vec d)), b ≤ killedMean Lr (triadicCube d (M+1)) 2 η x)
    (hmono : type_of% (@killedWeak_domain_mono)) :
    ∃ w : H1Function (triadicCube d M : Set (Vec d)),
      IsScalarForcedWeakSolution (fun x => ν.1 • (1 : Mat d) + anchoredStream hg s x)
        (triadicCube d M : Set (Vec d)) (fun x => f x - w x) w ∧
      (∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)),
        w.toScalarL2 x = killedMean L (triadicCube d N) 1 f x) ∧
      2 * ν.1 * ‖w.gradToHilbertVectorL2‖ ^ 2 ≤ (∫ x, η x) * ‖f‖ ^ 2 / b := by
  let G := triadicCube d M
  let Q := triadicCube d N
  have hM : M ≤ M+1 := by change M.val ≤ (M+1).val; simp
  let hGQ : G ≤ Q := cube_le (hM.trans hMN)
  have hQ := CurrentResults.Defects.cube_domain d N
  let : IsFiniteMeasure (volume.restrict (Q : Set (Vec d))) := hQ.isFiniteMeasure_restrict_volume
  let k := anchoredStream hg s
  obtain ⟨V, ⟨_, _, u, hu, hweak⟩, hV⟩ := killedMean_represents hg s ν hL N zero_le_one f
  obtain ⟨W, hW, hWval⟩ := killedMean_represents hg (Gauge.negateOmegaReg s) ν hLr N (show (0 : ℝ) ≤ 2 by norm_num) η
  obtain ⟨X, ⟨_, _, p, hp, hpweak⟩, hX⟩ := killedMean_represents hg s ν hL N (show (0 : ℝ) ≤ 2 by norm_num) (1 : Vec d →ᵇ ℝ)
  have hrev : anchoredStream hg (Gauge.negateOmegaReg s) = -k :=
    funext (Gauge.anchoredStream_negate_omegaReg hg s)
  rw [hrev] at hW
  have hWrep := hW
  obtain ⟨_, _, ρ, hρ, hρweak⟩ := hW
  have hrw : IsScalarForcedWeakSolution (fun x => ν.1 • (1 : Mat d) - k x) (Q : Set (Vec d))
      (fun x => η x - 2 * ρ.toH1Function.toFun x) ρ.toH1Function := by
    simpa only [sub_eq_add_neg, Pi.neg_apply] using hρweak
  have hpow : ∀ᵐ x ∂volume.restrict (Q : Set (Vec d)), p.toH1Function.toFun x ≤ 1/2 := by
    filter_upwards [hp, ae_restrict_mem Q.isOpen.measurableSet] with x hx hxQ
    rw [hx, hX x hxQ]
    have H := killedMean_bound L Q (by norm_num : (0 : ℝ) < 2) (1 : Vec d →ᵇ ℝ) x
    simp only [norm_one, one_mul, Real.norm_eq_abs, one_div] at H ⊢
    exact (le_abs_self _).trans H
  have hη₂ : MemLp η 2 (volume.restrict (Q : Set (Vec d))) :=
    MemLp.of_bound η.continuous.aestronglyMeasurable ‖η‖ (.of_forall η.norm_coe_le_norm)
  have hmass := reversed_weight_mass hQ (killed_anchoredStream_skew hg s) η hη₂ hη p ρ
    (by simpa only [BoundedContinuousFunction.coe_one, Pi.one_apply] using hpweak) hrw hpow W hρ
  have hWpos : ∀ᵐ x ∂volume.restrict (Q : Set (Vec d)), 0 ≤ W x := by
    apply ae_restrict_of_forall_mem Q.isOpen.measurableSet
    intro x hx
    rw [hWval x hx]
    exact killedMean_nonneg Lr Q 2 η hη x
  have hWlower : ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), b ≤ W x := by
    let U := triadicCube d (M+1)
    have hU := CurrentResults.Defects.cube_domain d (M+1)
    obtain ⟨Y, ⟨_, _, y, hy, hyweak⟩, hY⟩ := killedMean_represents hg
      (Gauge.negateOmegaReg s) ν hLr (M+1) (show (0 : ℝ) ≤ 2 by norm_num) η
    rw [hrev] at hyweak
    have hk := killed_anchoredStream_skew hg (Gauge.negateOmegaReg s)
    rw [hrev] at hk
    have hc := killed_anchoredStream_continuous hg (Gauge.negateOmegaReg s)
    rw [hrev] at hc
    obtain ⟨_, hell⟩ := killed_exists_viscous_ellipticity hU ν.2 hk hc.continuousOn
    have hne : (U : Set (Vec d)).Nonempty := by
      change (openCube (0 : Vec d) ((3 : ℝ) ^ (M+1).val)).Nonempty
      rw [Classical.openCube_eq_supBall 0 (by positivity)]
      exact ⟨0, Metric.mem_ball_self (by positivity)⟩
    have hcmp := hmono hQ hU hne (cube_le hMN) ν.2
      (by norm_num : (0 : ℝ) ≤ 2) (.of_forall hk) hell ρ y hρweak hyweak (.of_forall hη)
    have hGU : (G : Set (Vec d)) ⊆ (U : Set (Vec d)) := cube_le hM
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hGU hcmp,
      ae_restrict_of_ae_restrict_of_subset hGU hy, ae_restrict_of_ae_restrict_of_subset hGQ hρ,
      ae_restrict_mem G.isOpen.measurableSet] with x hx hy' hρ' hxG
    rw [← hρ']
    exact le_trans (by rw [hy', hY x (hGU hxG)]; exact hlo x hxG) hx.2
  have hf₂ : MemScalarL2 (Q : Set (Vec d)) f :=
    MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall f.norm_coe_le_norm)
  have hηtop : MemLp η ∞ (volume.restrict (Q : Set (Vec d))) :=
    memLp_top_of_bound η.continuous.aestronglyMeasurable ‖η‖ (.of_forall η.norm_coe_le_norm)
  have huF : ∀ᵐ x ∂volume.restrict (Q : Set (Vec d)), |u.toH1Function.toFun x| ≤ ‖f‖ := by
    filter_upwards [hu, ae_restrict_mem Q.isOpen.measurableSet] with x hx hxQ
    rw [hx, hV x hxQ]
    simpa only [inv_one, mul_one, Real.norm_eq_abs] using killedMean_bound L Q zero_lt_one f x
  have hWrep' : represents (Q : Set (Vec d)) ν.1 (2 * 1) (-anchoredStream hg s) η W := by
    simpa only [mul_one, k] using hWrep
  have H := weighted_energy_bound hQ ν.2 (killed_anchoredStream_skew hg s)
    (killed_anchoredStream_continuous hg s) hGQ hηtop hη hWrep' hWpos hf₂ u hweak
    ‖f‖ b (norm_nonneg _) (.of_forall f.norm_coe_le_norm) huF hWlower hmass
  let w := u.toH1Function.restrict G.isOpen hGQ
  refine ⟨w, ?_, ?_, ?_⟩
  · change IsScalarForcedWeakSolution _ (G : Set (Vec d)) (fun x => f x - w x) w
    simpa only [one_mul, w, H1Function.restrict] using hweak.restrictSubset G.isOpen hGQ
  · filter_upwards [w.coeFn_toScalarL2, ae_mono (Measure.restrict_mono hGQ le_rfl) hu,
      ae_restrict_mem G.isOpen.measurableSet] with x hx hy hxG
    exact hx.trans (hy.trans (hV x (hGQ hxG)))
  · have hset : (∫ x in (Q : Set (Vec d)), η x) = ∫ x, η x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun h => hx (cube_le hMN (hsupp h)))
    rw [hset, integral_const_mul, show (∫ x in (G : Set (Vec d)), vecNormSq (u.toH1Function.grad x)) =
      ∫ x in (G : Set (Vec d)), vecNormSq (w.grad x) from rfl, integral_gradient_sq] at H
    apply (le_div_iff₀ hb).mpr
    nlinarith only [H]

end

end SpontaneousStochasticity.Deductions.FellerEndpoint
