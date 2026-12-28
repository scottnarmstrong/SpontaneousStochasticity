module

public import SpontaneousStochasticity.Coverage.Stationary.Mean
public import MarkovProcess.Path.Shift
import SpontaneousStochasticity.Deductions.Variance.Compact
import SpontaneousStochasticity.Scalar.Variance
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # The discounted occupation identity on real L² -/

public section

namespace SpontaneousStochasticity.Deductions.Variance

open Coverage Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory ProbabilityTheory Set
open Interfaces.Invariance
open scoped BoundedContinuousFunction ContDiff NNReal Topology

variable {d : ℕ}

private noncomputable abbrev startPathMeasure {L : Vec d → PathLaw d} (hL : Measurable L) :
    Measure (Vec d × ContinuousPath (Vec d)) :=
  (volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL

private theorem occupation_ae_congr {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (lam : PositiveShift)
    {f g : Vec d → ℝ} (hf : Measurable f) (hg : Measurable g) (he : f =ᵐ[volume] g) :
    ∀ᵐ z ∂startPathMeasure hL,
      Viscous.occupationIntegral univ lam f z.2 = Viscous.occupationIntegral univ lam g z.2 := by
  let e (p : (Vec d × ContinuousPath (Vec d)) × ℝ) := p.1.2 p.2.toNNReal
  have hm : Measurable e :=
    stationary_measurable_eval.comp (measurable_fst.snd.prodMk measurable_snd)
  let R (z : Vec d × ContinuousPath (Vec d)) (t : ℝ) : Prop :=
    f (z.2 t.toNNReal) = g (z.2 t.toNNReal)
  have hR : MeasurableSet {p : (Vec d × ContinuousPath (Vec d)) × ℝ | R p.1 p.2} :=
    measurableSet_eq_fun (hf.comp hm) (hg.comp hm)
  have he' : ∀ᵐ z ∂startPathMeasure hL, ∀ᵐ t ∂stationaryTimeMeasure lam, R z t := by
    refine (Measure.ae_ae_comm (p := R) hR).mpr ?_
    exact ae_of_all _ fun t =>
      (stationary_eval_preserving hL hInv t.toNNReal).quasiMeasurePreserving.ae_eq_comp he
  filter_upwards [he'] with z hz
  rw [stationaryOccupation_eq, stationaryOccupation_eq]
  exact integral_congr_ae hz

private theorem occupation_memLp {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (lam : PositiveShift)
    (f : ScalarL2 (univ : Set (Vec d))) :
    MemLp (fun z => Viscous.occupationIntegral univ lam (⇑f) z.2) 2 (startPathMeasure hL) :=
  (memLp_two_iff_integrable_sq ((stationary_measurable_occupation lam
    (Lp.stronglyMeasurable f).measurable).comp measurable_snd).aestronglyMeasurable).mpr
    (stationary_occupation_bound hL hInv lam f).2.1

private noncomputable def occupationLp {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (lam : PositiveShift)
    (f : ScalarL2 (univ : Set (Vec d))) : Lp ℝ 2 (startPathMeasure hL) :=
  (occupation_memLp hL hInv lam f).toLp _

private theorem occupationLp_sub {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (lam : PositiveShift)
    (f g : ScalarL2 (univ : Set (Vec d))) :
    occupationLp hL hInv lam (f - g) = occupationLp hL hInv lam f - occupationLp hL hInv lam g := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hg := (Lp.stronglyMeasurable g).measurable
  have hfg : ⇑(f - g) =ᵐ[volume] fun x => f x - g x := by
    simpa only [Measure.restrict_univ, Pi.sub_def] using Lp.coeFn_sub f g
  have hcongr := occupation_ae_congr hL hInv lam (Lp.stronglyMeasurable (f - g)).measurable
    (hf.sub hg) hfg
  have hsub : ∀ᵐ z ∂startPathMeasure hL,
      Viscous.occupationIntegral univ lam (fun x => f x - g x) z.2 =
        Viscous.occupationIntegral univ lam (⇑f) z.2 -
        Viscous.occupationIntegral univ lam (⇑g) z.2 := by
    filter_upwards [(stationary_occupation_bound hL hInv lam f).1,
      (stationary_occupation_bound hL hInv lam g).1] with z hzf hzg
    simp only [stationaryOccupation_eq, stationaryTime_integral, mul_sub]
    rw [restrict_Ioi_eq_restrict_Ici]
    exact integral_sub hzf hzg
  apply Lp.ext
  have hl := (occupation_memLp hL hInv lam (f - g)).coeFn_toLp.trans hcongr
  have hr := (Lp.coeFn_sub (occupationLp hL hInv lam f) (occupationLp hL hInv lam g)).trans
    ((occupation_memLp hL hInv lam f).coeFn_toLp.sub
      (occupation_memLp hL hInv lam g).coeFn_toLp)
  filter_upwards [hl, hr, hsub] with z hz hz' hs
  exact hz.trans (hs.trans hz'.symm)

private theorem integrated_moment_eq_norm_sq {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (lam : PositiveShift)
    (f : ScalarL2 (univ : Set (Vec d))) :
    (∫ x, ∫ w, (Viscous.occupationIntegral univ lam (⇑f) w) ^ 2 ∂(L x).toMeasure) =
      ‖occupationLp hL hInv lam f‖ ^ 2 := by
  change (∫ x, ∫ w, (Viscous.occupationIntegral univ lam (⇑f) (x, w).2) ^ 2
    ∂Markov.selectedPathKernel L hL x) = _
  rw [← Measure.integral_compProd (stationary_occupation_bound hL hInv lam f).2.1,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(occupation_memLp hL hInv lam f).coeFn_toLp] with z hz
  simp only [RCLike.inner_apply, conj_trivial, pow_two]
  change _ = (occupationLp hL hInv lam f) z * (occupationLp hL hInv lam f) z
  rw [show (occupationLp hL hInv lam f) z = _ from hz]

private theorem norm_occupationLp_le {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (lam : PositiveShift)
    (f : ScalarL2 (univ : Set (Vec d))) :
    ‖occupationLp hL hInv lam f‖ ≤ (lam : ℝ)⁻¹ * ‖f‖ := by
  have hi := (stationary_occupation_bound hL hInv lam f).2
  have hb := hi.2
  rw [Measure.integral_compProd hi.1] at hb
  change (∫ x, ∫ w, (Viscous.occupationIntegral univ lam (⇑f) w) ^ 2 ∂(L x).toMeasure) ≤ _ at hb
  rw [integrated_moment_eq_norm_sq hL hInv lam f, ← mul_pow] at hb
  exact le_of_pow_le_pow_left₀ (by norm_num)
    (mul_nonneg (inv_nonneg.mpr lam.2.le) (norm_nonneg _)) hb

private theorem continuous_second_moment {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (lam : PositiveShift) :
    Continuous (fun f : ScalarL2 (univ : Set (Vec d)) =>
      ∫ x, ∫ w, (Viscous.occupationIntegral univ lam (⇑f) w) ^ 2 ∂(L x).toMeasure) := by
  let A := occupationLp hL hInv lam
  have hdist (f g : ScalarL2 (univ : Set (Vec d))) :
      ‖A f - A g‖ ≤ (lam : ℝ)⁻¹ * ‖f - g‖ := by
    change ‖occupationLp hL hInv lam f - occupationLp hL hInv lam g‖ ≤ _
    rw [← occupationLp_sub]
    exact norm_occupationLp_le hL hInv lam _
  have hA : LipschitzWith ⟨(lam : ℝ)⁻¹, inv_nonneg.mpr lam.2.le⟩ A :=
    LipschitzWith.of_dist_le_mul fun f g => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hdist f g
  let Q (f : ScalarL2 (univ : Set (Vec d))) := ‖A f‖ ^ 2
  have hQ (f g : ScalarL2 (univ : Set (Vec d))) :
      ‖Q f - Q g‖ ≤ ((lam : ℝ)⁻¹ * ‖f - g‖) * (‖A f‖ + ‖A g‖) := by
    have he : Q f - Q g = inner ℝ (A f - A g) (A f + A g) := by
      dsimp only [Q]
      rw [inner_sub_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (A g) (A f)]
      ring
    rw [he]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hdist f g) (norm_add_le _ _) (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr lam.2.le) (norm_nonneg _)))
  simp_rw [integrated_moment_eq_norm_sq hL hInv lam]
  change Continuous Q
  rw [continuous_iff_continuousAt]
  intro g
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hid : Tendsto id (𝓝 g) (𝓝 g) := tendsto_id
  have h₁ := (hid.sub (tendsto_const_nhds (x := g))).norm.const_mul (lam : ℝ)⁻¹
  have h₂ := (hA.continuous.continuousAt (x := g)).norm.add (tendsto_const_nhds (x := ‖A g‖))
  have h := h₁.mul h₂
  rw [sub_self, norm_zero, mul_zero, zero_mul] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun f => hQ f g) h

/-- The compact-data second moment identity extends to every real L² datum
by the occupation bound and Cauchy–Schwarz. -/
theorem integrated_second_moment {L : Vec d → PathLaw d} (hL : Continuous L)
    (hm : Measurable L) (hInv : hasDissipationLebesgueInvariance L)
    (hRestart : ∀ (t : ℝ≥0) (x : Vec d) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ),
        Measurable[ContinuousPath.canonicalFiltration t] Xi →
        (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(L x).toMeasure) =
          ∫ w, Xi w * (∫ u, F u ∂(L (w t)).toMeasure) ∂(L x).toMeasure)
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (univ : Set (Vec d))))
    (hS : isWholeSpacePathSemigroup L S) (lam : PositiveShift) (f : ScalarL2 (univ : Set (Vec d))) :
    let O := Viscous.occupationIntegral univ lam (⇑f)
    (∫ x, ∫ w, O w ^ 2 ∂(L x).toMeasure) =
      (lam : ℝ)⁻¹ * (∫ x, f x * (S.resolvent lam f) x) := by
  intro O
  let U := S.resolvent lam
  let Q (f : ScalarL2 (univ : Set (Vec d))) :=
    ∫ x, ∫ w, (Viscous.occupationIntegral univ lam (⇑f) w) ^ 2 ∂(L x).toMeasure
  let P (f : ScalarL2 (univ : Set (Vec d))) := (lam : ℝ)⁻¹ * inner ℝ f (U f)
  have hP (f : ScalarL2 (univ : Set (Vec d))) : P f = (lam : ℝ)⁻¹ * (∫ x, f x * U f x) := by
    change (lam : ℝ)⁻¹ * inner ℝ f (U f) = _
    rw [scalarInner_eq_integral, Measure.restrict_univ]
  have hQc : Continuous Q := continuous_second_moment hm hInv lam
  have hPc : Continuous P := (continuous_id.inner U.continuous).const_mul _
  have hdense := Lp.dense_hasCompactSupport_contDiff (F := ℝ)
    (μ := (volume : Measure (Vec d)).restrict univ) (p := 2) (by norm_num)
  have heq : EqOn Q P {f | ∃ g : Vec d → ℝ,
      ⇑f =ᵐ[volume.restrict univ] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g} := by
    rintro a ⟨g, hag, hgK, hgs⟩
    let b := (⟨⟨g, hgs.continuous⟩, hgK⟩ : CompactlySupportedContinuousMap (Vec d) ℝ).toBoundedContinuousFunction
    have hab : ⇑a =ᵐ[volume] b := by
      change ⇑a =ᵐ[volume] g
      simpa only [Measure.restrict_univ] using hag
    have he := occupation_ae_congr hm hInv lam (Lp.stronglyMeasurable a).measurable
      b.continuous.measurable hab
    have hfiber : ∀ᵐ x ∂volume,
        (fun w => Viscous.occupationIntegral univ lam (⇑a) w) =ᵐ[(L x).toMeasure]
          (fun w => Viscous.occupationIntegral univ lam b w) :=
      Measure.ae_ae_of_ae_compProd he
    have hmean := stationary_resolvent_eq_mean hm hInv S hS lam a
    have hmean' : ⇑(U a) =ᵐ[volume] (fun x =>
        ∫ w, Viscous.occupationIntegral univ lam b w ∂(L x).toMeasure) := by
      filter_upwards [hmean, hfiber] with x hx hw
      exact hx.trans (integral_congr_ae hw)
    calc
      Q a = ∫ x, ∫ w, (Viscous.occupationIntegral univ lam b w) ^ 2 ∂(L x).toMeasure :=
        integral_congr_ae (hfiber.mono fun _ hw => integral_congr_ae (hw.pow_const 2))
      _ = (lam : ℝ)⁻¹ * ∫ x, b x * (∫ w, Viscous.occupationIntegral univ lam b w ∂(L x).toMeasure) :=
        integrated_second_moment_compact hL hm hInv hRestart lam b hgK
      _ = P a := by
        rw [hP]
        congr 1
        exact integral_congr_ae (hab.symm.mul hmean'.symm)
  have he := heq.closure hQc hPc
  rw [hdense.closure_eq] at he
  exact (he (mem_univ f)).trans (hP f)

/-- Proposition 11.1 identifies the integrated occupation variance with the
resolvent pairing after subtracting the squared mean. -/
theorem integrated_variance {L : Vec d → PathLaw d} (hL : Continuous L)
    (hm : Measurable L) (hInv : hasDissipationLebesgueInvariance L)
    (hRestart : ∀ (t : ℝ≥0) (x : Vec d) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ),
        Measurable[ContinuousPath.canonicalFiltration t] Xi →
        (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(L x).toMeasure) =
          ∫ w, Xi w * (∫ u, F u ∂(L (w t)).toMeasure) ∂(L x).toMeasure)
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (univ : Set (Vec d))))
    (hS : isWholeSpacePathSemigroup L S) (lam : PositiveShift) (f : ScalarL2 (univ : Set (Vec d))) :
    let O := Viscous.occupationIntegral univ lam (⇑f)
    let u := S.resolvent lam f
    let v := fun x => variance O (L x).toMeasure
    Integrable v volume ∧
      (∫ x, f x * u x) - (lam : ℝ) * ‖u‖ ^ 2 = (lam : ℝ) * ∫ x, v x := by
  intro O u v
  have hO := stationary_measurable_occupation lam (Lp.stronglyMeasurable f).measurable
  have hi := (stationary_occupation_bound hm hInv lam f).2.1
  obtain ⟨hOmem, hq, _⟩ := stationary_fiber_moments hm hO hi
  have hmean := stationary_resolvent_eq_mean hm hInv S hS lam f
  have hv : v =ᵐ[volume] (fun x => (∫ w, O w ^ 2 ∂(L x).toMeasure) - u x ^ 2) := by
    filter_upwards [hOmem, hmean] with x hx hu
    exact (variance_eq_sub hx).trans (congrArg (fun m => (∫ w, O w ^ 2 ∂(L x).toMeasure) - m ^ 2) hu.symm)
  have hu : Integrable (fun x => u x ^ 2) (volume : Measure (Vec d)) := by
    simpa only [Measure.restrict_univ] using (Lp.memLp u).integrable_sq
  refine ⟨(hq.sub hu).congr hv.symm, ?_⟩
  rw [integral_congr_ae hv, integral_sub hq hu, integrated_second_moment hL hm hInv hRestart S hS lam f,
    Scalar.scalar_integral_sq_eq u, mul_sub, ← mul_assoc, mul_inv_cancel₀ lam.2.ne', one_mul]

end SpontaneousStochasticity.Deductions.Variance
