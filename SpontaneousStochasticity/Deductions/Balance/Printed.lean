module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.Yaglom.Surface.Basic
import SpontaneousStochasticity.Yaglom.Translation.Fourier
import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Yaglom.Translation.L2
import SpontaneousStochasticity.Yaglom.Translation.Derivative
import SpontaneousStochasticity.Yaglom.Translation.Density
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Continuity and small-radius limits of the translated balance -/

public section

namespace SpontaneousStochasticity.Deductions.Balance

open CurrentResults Filter Homogenization MeasureTheory Set Yaglom
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- The two normalized terms in the translated balance. -/
@[expose] def translatedRhs (ν lam : PosReal) (f : WholeL2 d) (w : H1Pair d) (r : PosReal) : ℝ :=
  (4 * ν.1 / r.1) * sphereMean (molecularPair w r) -
    (4 / (d : ℝ)) * ballMean r (sourceCorrelation lam f w)

private theorem continuous_integral_of_bound {X A : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {F : X → A → ℝ} {M : X → ℝ} (hM : Continuous M)
    (hbound : ∀ x a, ‖F x a‖ ≤ M x) (hm : ∀ x, AEStronglyMeasurable (F x) μ)
    (hcont : ∀ a, Continuous (fun x => F x a)) :
    Continuous (fun x => ∫ a, F x a ∂μ) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply continuousAt_of_dominated (bound := fun _ => M x + 1)
  · exact .of_forall hm
  · filter_upwards [hM.continuousAt.eventually_lt (continuousAt_const (x := x))
      (lt_add_one (M x))] with z hz
    exact .of_forall fun a => (hbound z a).trans hz.le
  · exact integrable_const _
  · exact .of_forall fun a => (hcont a).continuousAt

private theorem molecular_joint (r : PosReal) :
    Continuous (fun p : H1Pair d × UnitSphere d => molecularPair p.1 r p.2) := by
  let X := H1Pair d × UnitSphere d
  have he : Continuous (fun p : X => p.2.1) := continuous_subtype_val.comp continuous_snd
  have hw : Continuous (fun p : X => p.1.1) := continuous_fst.comp continuous_fst
  have hg : Continuous (fun p : X => balanceGrad p.1.2) :=
    balance_grad_continuous.comp (continuous_snd.comp continuous_fst)
  have hi : Continuous (fun p : X => balanceIncrement p.1.1 (r.1 • p.2.1)) :=
    Continuous.comp (f := fun p : X => (r.1 • p.2.1, p.1.1))
      (balance_increment_continuous (d := d) (F := ℝ)) ((he.const_smul r.1).prodMk hw)
  have hc : Continuous (fun p : X => balanceDirection p.2.1 (balanceGrad p.1.2)) :=
    Continuous.comp (f := fun p : X => (p.2.1, balanceGrad p.1.2))
      (balance_direction_continuous (d := d)) (he.prodMk hg)
  exact hc.inner hi

/-- The molecular pairing is bounded by the gradient norm times twice the scalar norm. -/
theorem molecular_bound (w : H1Pair d) (r : PosReal) (e : UnitSphere d) :
    ‖molecularPair w r e‖ ≤ ‖w.2‖ * (2 * ‖w.1‖) := by
  have hD : ‖balanceDirection e.1 (balanceGrad w.2)‖ ≤ ‖w.2‖ := by
    calc
      _ ≤ ‖innerSL ℝ e.1‖ * ‖balanceGrad w.2‖ :=
        (((innerSL ℝ e.1).compLpL 2 _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((innerSL ℝ e.1).norm_compLpL_le) (norm_nonneg _))
      _ = _ := by rw [innerSL_apply_norm, balance_unitSphere_norm, balance_grad_norm, one_mul]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul hD (balance_increment_norm_le _ _)
    (norm_nonneg _) (norm_nonneg _))

/-- The molecular mean is a bounded quadratic form of the scalar and gradient. -/
theorem continuous_molecularMean (hd : 1 ≤ d) (r : PosReal) :
    Continuous (fun w : H1Pair d => sphereMean (molecularPair w r)) := by
  let := directionMeasure_isProbabilityMeasure hd
  unfold sphereMean
  have hM : Continuous (fun w : H1Pair d => ‖w.2‖ * (2 * ‖w.1‖)) :=
    continuous_snd.norm.mul (continuous_fst.norm.const_mul 2)
  exact continuous_integral_of_bound (μ := directionMeasure d) hM
    (fun w e => molecular_bound w r e)
    (fun w => (Continuous.comp (f := fun e : UnitSphere d => (w, e))
      (molecular_joint r) (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun e => Continuous.comp (f := fun w : H1Pair d => (w, e))
      (molecular_joint r) (continuous_id.prodMk continuous_const))

theorem sourceCorrelation_continuous (lam : PosReal) (f : WholeL2 d) (w : H1Pair d) :
    Continuous (sourceCorrelation lam f w) := by
  unfold sourceCorrelation
  exact (continuous_const (y := f - lam.1 • w.1)).inner (translateL2_continuous_norm w.1).1

private theorem translated_inner_integrable (g u : WholeL2 d) (r : PosReal) :
    IntegrableOn (fun y : EVec d => inner ℝ g (balanceTranslate y u)) (Metric.ball 0 r.1) := by
  have hc : Continuous (fun y : EVec d => inner ℝ g (balanceTranslate y u)) :=
    (continuous_const (y := g)).inner (translateL2_continuous_norm u).1
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : EVec d) r.1)
  exact hi.mono_set Metric.ball_subset_closedBall

/-- The averaged translated source is the sum of a bounded linear and a bounded quadratic form. -/
theorem continuous_correlationMean (lam : PosReal) (f : WholeL2 d) (r : PosReal) :
    Continuous (fun w : H1Pair d => ballMean r (sourceCorrelation lam f w)) := by
  let B := Metric.ball (0 : EVec d) r.1
  let μ : Measure (EVec d) := volume.restrict B
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using measure_ball_lt_top⟩
  have hbilinear (z : H1Pair d → WholeL2 d) (hz : Continuous z) :
      Continuous (fun w : H1Pair d => ∫ y, inner ℝ (z w) (balanceTranslate y w.1) ∂μ) := by
    let X := H1Pair d × EVec d
    have hu : Continuous (fun p : X => p.1.1) := continuous_fst.comp continuous_fst
    have ht : Continuous (fun p : X => balanceTranslate p.2 p.1.1) :=
      Continuous.comp (f := fun p : X => (p.2, p.1.1))
        (balance_translate_continuous (d := d) (F := ℝ)) (continuous_snd.prodMk hu)
    have hjoint : Continuous (fun p : X => inner ℝ (z p.1) (balanceTranslate p.2 p.1.1)) :=
      (hz.comp continuous_fst).inner ht
    refine continuous_integral_of_bound (μ := μ) (hz.norm.mul continuous_fst.norm)
      (fun w y => ?_) (fun w => ?_) (fun y => ?_)
    · change ‖inner ℝ (z w) (balanceTranslate y w.1)‖ ≤ ‖z w‖ * ‖w.1‖
      simpa only [LinearIsometry.norm_map] using norm_inner_le_norm (z w) (balanceTranslate y w.1)
    · exact (Continuous.comp (f := fun y : EVec d => (w, y))
        hjoint (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Continuous.comp (f := fun w : H1Pair d => (w, y))
        hjoint (continuous_id.prodMk continuous_const)
  have he (w : H1Pair d) :
      ballMean r (sourceCorrelation lam f w) = (volume.real B)⁻¹ *
        ((∫ y, inner ℝ f (balanceTranslate y w.1) ∂μ) -
          lam.1 * (∫ y, inner ℝ w.1 (balanceTranslate y w.1) ∂μ)) := by
    simp only [ballMean, sourceCorrelation, inner_sub_left, real_inner_smul_left, μ]
    rw [integral_sub (translated_inner_integrable f w.1 r)
      ((translated_inner_integrable w.1 w.1 r).const_mul _), integral_const_mul]
  simp_rw [he]
  exact continuous_const.mul ((hbilinear (fun _ => f) continuous_const).sub
    ((hbilinear Prod.fst continuous_fst).const_mul lam.1))

/-- At each positive radius, both averaged pairings are continuous on H¹. -/
theorem translatedRhs_continuous (hd : 1 ≤ d) (ν lam : PosReal) (f : WholeL2 d) (r : PosReal) :
    Continuous (fun w : H1Pair d => translatedRhs ν lam f w r) :=
  ((continuous_molecularMean hd r).const_mul _).sub ((continuous_correlationMean lam f r).const_mul _)

theorem translatedBalance_rhs (hd : 1 ≤ d) (ν lam : PosReal) (f : WholeL2 d) (w : H1Pair d)
    (r : PosReal) : TranslatedBalance ν lam f w r (r.1 * translatedRhs ν lam f w r) := by
  let := directionMeasure_isProbabilityMeasure hd
  have hm : Continuous (molecularPair w r) :=
    Continuous.comp (f := fun e : UnitSphere d => (w, e))
      (molecular_joint r) (continuous_const.prodMk continuous_id)
  exact ⟨hm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    translated_inner_integrable (f - lam.1 • w.1) w.1 r, mul_div_cancel_left₀ _ r.2.ne'⟩

private theorem radius_tendsto_zero : Tendsto (Subtype.val : PosReal → ℝ) rightZero (𝓝 0) :=
  (tendsto_rightZero_iff (R := id)).mp tendsto_id

theorem ballMean_abs_le {d : ℕ} (r : PosReal) (a : EVec d → ℝ) (C : ℝ)
    (ha : ∀ y ∈ Metric.ball 0 r.1, |a y| ≤ C) : |ballMean r a| ≤ C := by
  have hvol := sepBall_volume_pos d r
  have hi := norm_setIntegral_le_of_norm_le_const_ae
    (μ := (volume : Measure (EVec d))) (f := a) measure_ball_lt_top
    ((ae_restrict_iff' measurableSet_ball).2
      (.of_forall fun y hy => by simpa only [Real.norm_eq_abs] using ha y hy))
  rw [ballMean, abs_mul, abs_of_nonneg (inv_nonneg.mpr hvol.le)]
  calc
    _ ≤ _⁻¹ * (C * (volume : Measure (EVec d)).real (Metric.ball 0 r.1)) :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hi)
        (inv_nonneg.mpr hvol.le)
    _ = C := by field_simp

/-- The means of a continuous correlation converge to its value at zero. -/
theorem ballMean_tendsto_zero {a : EVec d → ℝ} (ha : Continuous a) :
    Tendsto (fun r : PosReal => ballMean r a) rightZero (𝓝 (a 0)) := by
  have he (r : PosReal) :
      ballMean r a - a 0 = ballMean r (fun y => a y - a 0) := by
    have hi := (ha.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_closedBall (0 : EVec d) r.1)).mono_set Metric.ball_subset_closedBall
    rw [ballMean, ballMean, integral_sub hi (integrableOn_const measure_ball_lt_top.ne),
      setIntegral_const, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ (sepBall_volume_pos d r).ne', one_mul]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff_ball.mp
    (ha.continuousAt (Metric.ball_mem_nhds _ (half_pos hε)))
  filter_upwards [radius_tendsto_zero.eventually (gt_mem_nhds hδ)] with r hr
  rw [Real.dist_eq, he]
  exact (ballMean_abs_le r _ (ε / 2) (fun y hy =>
    (by simpa only [Metric.mem_ball, Real.dist_eq] using (hnear y (Metric.ball_subset_ball hr.le hy)).le))).trans_lt
    (half_lt_self hε)

/-- Translation by zero fixes every whole-space L² representative. -/
theorem translate_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Lp F 2 (volume.restrict (univ : Set (Vec d)))) : balanceTranslate 0 v = v := by
  apply Lp.ext
  have h := (balance_translate_ae v 0).mono fun x hx => by
    simpa only [WithLp.ofLp_zero, add_zero] using hx
  exact ae_restrict_of_ae h

private theorem molecular_limit (hd : 1 ≤ d) (w : H1Pair d)
    (hw : HasWeakGradientOn univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x))) :
    Tendsto (fun r : PosReal => sphereMean (molecularPair w r) / r.1) rightZero
      (𝓝 (‖w.2‖ ^ 2 / (d : ℝ))) := by
  let := directionMeasure_isProbabilityMeasure hd
  let : rightZero.IsCountablyGenerated := by unfold rightZero; infer_instance
  obtain ⟨D, _, hD, hDae, hquot⟩ := translateL2_hasFDerivAt w hw
  obtain ⟨D', hD', hdir⟩ := balance_translate_hasFDerivAt w hw
  have he (e : UnitSphere d) : D 0 e.1 = balanceDirection e.1 (balanceGrad w.2) := by
    rw [(hD 0).unique (hD' 0), hdir, translate_zero]
  let q (r : PosReal) (e : UnitSphere d) := r.1⁻¹ • balanceIncrement w.1 (r.1 • e.1)
  have hq (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ r in rightZero, ∀ e : UnitSphere d, ‖q r e - D 0 e.1‖ < ε := by
    obtain ⟨δ, hδ, hnear⟩ := hquot ε hε
    exact (radius_tendsto_zero.eventually (gt_mem_nhds hδ)).mono fun r hr e => hnear r e hr
  have hlim (e : UnitSphere d) : Tendsto (fun r => q r e) rightZero (𝓝 (D 0 e.1)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hq ε hε).mono fun r hr => by simpa only [dist_eq_norm] using hr e
  have hp (r : PosReal) (e : UnitSphere d) :
      inner ℝ (D 0 e.1) (q r e) = r.1⁻¹ * molecularPair w r e := by
    rw [he, real_inner_smul_right]
    rfl
  have hbound (e : UnitSphere d) : ‖D 0 e.1‖ ≤ ‖D 0‖ := by
    simpa only [balance_unitSphere_norm, mul_one] using (D 0).le_opNorm e.1
  have hi : Tendsto (fun r : PosReal => ∫ e, inner ℝ (D 0 e.1) (q r e) ∂directionMeasure d)
      rightZero (𝓝 (∫ e : UnitSphere d, ‖D 0 e.1‖^2 ∂directionMeasure d)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => ‖D 0‖ * (‖D 0‖ + 1))
    · exact .of_forall fun r => by
        simp only [hp]
        exact ((molecular_joint r).comp (continuous_const.prodMk continuous_id)
          |>.const_mul r.1⁻¹).aestronglyMeasurable
    · filter_upwards [hq 1 zero_lt_one] with r hr
      refine .of_forall fun e => (norm_inner_le_norm _ _).trans
        (mul_le_mul (hbound e) ?_ (norm_nonneg _) (norm_nonneg _))
      calc
        ‖q r e‖ ≤ ‖q r e - D 0 e.1‖ + ‖D 0 e.1‖ := norm_le_norm_sub_add _ _
        _ ≤ 1 + ‖D 0‖ := add_le_add (hr e).le (hbound e)
        _ = _ := add_comm _ _
    · exact integrable_const _
    · exact .of_forall fun e => by
        rw [← real_inner_self_eq_norm_sq]
        exact tendsto_const_nhds.inner (hlim e)
  have hsq (e : UnitSphere d) : ‖D 0 e.1‖^2 = ∫ x, (inner ℝ e.1 (w.2 x))^2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, setIntegral_univ]
    apply integral_congr_ae
    filter_upwards [hDae 0 e.1] with x hx
    rw [hx, WithLp.ofLp_zero, add_zero, Real.inner_apply, sq]
  simp_rw [hsq, hp, integral_const_mul] at hi
  have hmoment := (sphereMean_second_moment_memLp hd volume (⇑w.2) (Lp.memLp w.2)).2
  unfold sphereMean at hmoment
  rw [hmoment, show (∫ x, ‖w.2 x‖ ^ 2 ∂volume) = ‖w.2‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]] at hi
  exact hi.congr (fun r => by rw [div_eq_inv_mul]; rfl)

/-- At fixed viscosity, the two limits cancel by the resolvent energy identity. -/
theorem translatedRhs_tendsto (hd : 1 ≤ d) (ν lam : PosReal) (f : WholeL2 d) (w : H1Pair d)
    (hw : HasWeakGradientOn univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x)))
    (henergy : inner ℝ (f - lam.1 • w.1) w.1 = ν.1 * ‖w.2‖ ^ 2) :
    Tendsto (translatedRhs ν lam f w) rightZero (𝓝 0) := by
  have hm := (molecular_limit hd w hw).const_mul (4 * ν.1)
  have hs := (ballMean_tendsto_zero (sourceCorrelation_continuous lam f w)).const_mul
    (4 / (d : ℝ))
  have hz : sourceCorrelation lam f w 0 = ν.1 * ‖w.2‖ ^ 2 := by
    rw [sourceCorrelation, translate_zero, henergy]
  have h := hm.sub hs
  rw [hz, show 4 * ν.1 * (‖w.2‖ ^ 2 / (d : ℝ)) - 4 / (d : ℝ) * (ν.1 * ‖w.2‖ ^ 2) = 0 by ring] at h
  exact h.congr (fun r => by unfold translatedRhs; ring)

end

end SpontaneousStochasticity.Deductions.Balance
