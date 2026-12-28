module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.HasWeakDivergence
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weak divergence on the separation ball and passage to the limit -/

public section

namespace SpontaneousStochasticity.Yaglom

open Filter MeasureTheory Set
open scoped Distributions NNReal ENNReal Topology

variable {d : ℕ} {r0 : PosReal}

local notation "E" => EVec d

private theorem local_integrable_test_mul {a : SepBall d r0 → ℝ} (ha : Continuous a)
    {b : E → ℝ} (hb : Continuous b) (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ SepBall d r0) :
    Integrable (fun y : SepBall d r0 => a y * b y.1) (volume.comap Subtype.val) := by
  let a₀ : E → ℝ := Function.extend Subtype.val a (fun _ => 0)
  have he (y : SepBall d r0) : a₀ y.1 = a y :=
    Subtype.val_injective.extend_apply a (fun _ => 0) y
  have ha₀ : ContinuousOn a₀ (SepBall d r0) :=
    continuousOn_iff_continuous_domRestrict.mpr (ha.congr fun y => (he y).symm)
  have h : IntegrableOn (fun y => a₀ y * b y) (tsupport b) volume :=
    ContinuousOn.integrableOn_compact hbc ((ha₀.mono hbs).mul hb.continuousOn)
  have hi : Integrable (fun y => a₀ y * b y) (volume : Measure E) := by
    apply (integrableOn_iff_integrable_of_support_subset ?_).mp h
    intro y hy
    exact subset_tsupport _ (fun h => hy (mul_eq_zero_of_right _ h))
  have hs : MeasurableSet (SepBall d r0) := Metric.isOpen_ball.measurableSet
  have hc := (integrableOn_iff_comap_subtypeVal hs).mp (hi.integrableOn (s := SepBall d r0))
  exact hc.congr (.of_forall fun y => by dsimp only [Function.comp_apply]; rw [he y])

private theorem local_integrable_test_fderiv {F : SepBall d r0 → E} (hF : Continuous F)
    (psi : 𝓓(separationOpen d r0, ℝ)) :
    Integrable (fun y : SepBall d r0 => fderiv ℝ (⇑psi) y.1 (F y)) (volume.comap Subtype.val) := by
  let F₀ : E → E := Function.extend Subtype.val F (fun _ => 0)
  have he (y : SepBall d r0) : F₀ y.1 = F y :=
    Subtype.val_injective.extend_apply F (fun _ => 0) y
  have hF₀ : ContinuousOn F₀ (SepBall d r0) :=
    continuousOn_iff_continuous_domRestrict.mpr (hF.congr fun y => (he y).symm)
  let b (y : E) := fderiv ℝ (⇑psi) y (F₀ y)
  have hi : Integrable b (volume : Measure E) := by
    have hb : ContinuousOn b (tsupport (⇑psi)) :=
      (psi.contDiff.continuous_fderiv (by simp)).continuousOn.clm_apply
        (hF₀.mono psi.tsupport_subset)
    apply (integrableOn_iff_integrable_of_support_subset ?_).mp
      (ContinuousOn.integrableOn_compact psi.hasCompactSupport hb)
    intro y hy
    by_contra hn
    exact hy (by dsimp only [b]; rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply])
  have hS : MeasurableSet (SepBall d r0) := Metric.isOpen_ball.measurableSet
  have hc := (integrableOn_iff_comap_subtypeVal hS).mp (hi.integrableOn (s := SepBall d r0))
  exact hc.congr (.of_forall fun y => by dsimp only [Function.comp_apply, b]; rw [he y])

/-- Coordinatewise integration by parts on the ambient space gives the weak identity on the ball. -/
theorem local_weakDivergence_of_smooth {f : Fin d → E → ℝ}
    (hLip : ∀ i, ∃ C : ℝ≥0, LipschitzWith C (f i))
    (hf : ∀ i, ContDiff ℝ 1 (f i)) :
    HasWeakDivergence
      (fun y : SepBall d r0 => WithLp.toLp 2 (fun i => f i y.1))
      (fun y : SepBall d r0 => ∑ i, fderiv ℝ (f i) y.1 (EuclideanSpace.single i 1)) := by
  let a (y : E) := ∑ i, fderiv ℝ (f i) y (EuclideanSpace.single i 1)
  let F (y : E) := WithLp.toLp 2 (fun i => f i y)
  have ha : Continuous a := continuous_finsetSum _ fun i _ =>
    ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF : Continuous F := (PiLp.continuous_toLp _ _).comp
    (continuous_pi fun i => (hf i).continuous)
  intro psi
  have hs : MeasurableSet (SepBall d r0) := Metric.isOpen_ball.measurableSet
  refine ⟨local_integrable_test_mul (ha.comp continuous_subtype_val)
    psi.continuous psi.hasCompactSupport psi.tsupport_subset,
    local_integrable_test_fderiv (hF.comp continuous_subtype_val) psi, ?_⟩
  have hz (y : E) (hy : y ∉ SepBall d r0) : y ∉ tsupport (⇑psi) :=
    fun ht => hy (psi.tsupport_subset ht)
  change (∫ y : SepBall d r0, a y.1 * psi y.1 ∂volume.comap Subtype.val) =
    -(∫ y : SepBall d r0, fderiv ℝ (⇑psi) y.1 (F y.1) ∂volume.comap Subtype.val)
  rw [integral_subtype_comap hs (fun y => a y * psi y),
    integral_subtype_comap hs (fun y => fderiv ℝ (⇑psi) y (F y)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (hz y hy))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [fderiv_of_notMem_tsupport ℝ (hz y hy), zero_apply])]
  obtain ⟨D, hD⟩ := psi.contDiff.lipschitzWith_of_hasCompactSupport psi.hasCompactSupport (by simp)
  have hsumm (y : E) : F y = ∑ i : Fin d, f i y • EuclideanSpace.single i 1 := by
    ext j
    simp [F, Finset.sum_apply, Pi.single_apply]
  have hleft (i : Fin d) : Integrable
      (fun y : E => fderiv ℝ (f i) y (EuclideanSpace.single i 1) * psi y) := by
    have hc := ((hf i).continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
    exact (hc.mul psi.continuous).integrable_of_hasCompactSupport psi.hasCompactSupport.mul_left
  have hright (i : Fin d) : Integrable
      (fun y : E => f i y * fderiv ℝ (⇑psi) y (EuclideanSpace.single i 1)) := by
    have hc := (psi.contDiff.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
    exact ((hf i).continuous.mul hc).integrable_of_hasCompactSupport
      (psi.hasCompactSupport.fderiv_apply ℝ _).mul_left
  have he (i : Fin d) :
      (∫ y : E, fderiv ℝ (f i) y (EuclideanSpace.single i 1) * psi y) =
        -(∫ y : E, f i y * fderiv ℝ (⇑psi) y (EuclideanSpace.single i 1)) := by
    obtain ⟨_, hLi⟩ := hLip i
    have h := hLi.integral_lineDeriv_mul_eq (μ := (volume : Measure E)) hD psi.hasCompactSupport (EuclideanSpace.single i 1)
    simp_rw [((hf i).differentiable one_ne_zero _).lineDeriv_eq_fderiv,
      ((psi.contDiff.differentiable (by simp)) _).lineDeriv_eq_fderiv, map_neg,
      neg_mul, mul_comm _ (f i _), integral_neg] at h
    exact h
  simp only [a, Finset.sum_mul]
  conv_rhs =>
    enter [1, 2, y]
    rw [hsumm y, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [integral_finsetSum _ (fun i _ => hleft i), integral_finsetSum _ (fun i _ => hright i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => he i

/-- Uniform convergence of continuous fields and their continuous weak divergences
preserves the weak identity on the separation ball. -/
theorem local_weakDivergence_limit {F : SepBall d r0 → E} {g : SepBall d r0 → ℝ}
    {Fs : ℕ → SepBall d r0 → E} {gs : ℕ → SepBall d r0 → ℝ}
    {err : ℕ → ℝ} (herr : Tendsto err atTop (𝓝 0))
    (hF : Continuous F) (hg : Continuous g) (hdiv : ∀ n, HasWeakDivergence (Fs n) (gs n))
    (hbound : ∀ n y, ‖Fs n y - F y‖ ≤ err n ∧ ‖gs n y - g y‖ ≤ err n) :
    HasWeakDivergence F g := by
  intro psi
  let μ : Measure (SepBall d r0) := (volume : Measure E).comap Subtype.val
  let a (y : SepBall d r0) := g y * psi y.1
  let b (y : SepBall d r0) := fderiv ℝ (⇑psi) y.1 (F y)
  let aₙ (n : ℕ) (y : SepBall d r0) := gs n y * psi y.1
  let bₙ (n : ℕ) (y : SepBall d r0) := fderiv ℝ (⇑psi) y.1 (Fs n y)
  have hia : Integrable a μ :=
    local_integrable_test_mul hg psi.continuous psi.hasCompactSupport psi.tsupport_subset
  have hib : Integrable b μ := local_integrable_test_fderiv hF psi
  have hui (y : SepBall d r0) : Tendsto (fun n => gs n y) atTop (𝓝 (g y)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ => norm_nonneg _) (fun n => (hbound n y).2) herr
  have hvi (y : SepBall d r0) : Tendsto (fun n => Fs n y) atTop (𝓝 (F y)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ => norm_nonneg _) (fun n => (hbound n y).1) herr
  have hb₀ : Integrable (fun y : SepBall d r0 => ‖fderiv ℝ (⇑psi) y.1‖) μ := by
    have hc : HasCompactSupport (fun y => ‖fderiv ℝ (⇑psi) y‖) :=
      (psi.hasCompactSupport.fderiv ℝ).comp_left norm_zero
    have hsub : tsupport (fun y => ‖fderiv ℝ (⇑psi) y‖) ⊆ SepBall d r0 := by
      refine (closure_minimal ?_ (isClosed_tsupport (⇑psi))).trans psi.tsupport_subset
      intro y hy
      by_contra hn
      exact hy (by dsimp only; rw [fderiv_of_notMem_tsupport ℝ hn, norm_zero])
    simpa only [one_mul] using local_integrable_test_mul
      (a := fun _ => 1) continuous_const (psi.contDiff.continuous_fderiv (by simp)).norm hc hsub
  have ha₀ : Integrable (fun y : SepBall d r0 => ‖psi y.1‖) μ :=
    (local_integrable_test_mul (a := fun _ => 1) continuous_const psi.continuous
      psi.hasCompactSupport psi.tsupport_subset).norm |>.congr (.of_forall fun _ => by simp only [one_mul])
  have haLim : Tendsto (fun n => ∫ y, aₙ n y ∂μ) atTop (𝓝 (∫ y, a y ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y : SepBall d r0 => ‖a y‖ + ‖psi y.1‖)
    · exact .of_forall fun n => (hdiv n psi).1.aestronglyMeasurable
    · filter_upwards [herr.eventually_le_const zero_lt_one] with n hn
      filter_upwards with y
      calc
        ‖aₙ n y‖ ≤ ‖a y‖ + ‖aₙ n y - a y‖ := norm_le_insert' _ _
        _ ≤ ‖a y‖ + ‖psi y.1‖ := by
          rw [show aₙ n y - a y = (gs n y - g y) * psi y.1 by dsimp [aₙ, a]; ring]
          simp only [norm_mul]
          exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ((hbound n y).2.trans hn))
    · exact hia.norm.add ha₀
    · exact .of_forall fun y => (hui y).mul tendsto_const_nhds
  have hbLim : Tendsto (fun n => ∫ y, bₙ n y ∂μ) atTop (𝓝 (∫ y, b y ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun y : SepBall d r0 => ‖b y‖ + ‖fderiv ℝ (⇑psi) y.1‖)
    · exact .of_forall fun n => (hdiv n psi).2.1.aestronglyMeasurable
    · filter_upwards [herr.eventually_le_const zero_lt_one] with n hn
      filter_upwards with y
      calc
        ‖bₙ n y‖ ≤ ‖b y‖ + ‖bₙ n y - b y‖ := norm_le_insert' _ _
        _ ≤ ‖b y‖ + ‖fderiv ℝ (⇑psi) y.1‖ := by
          change ‖b y‖ + ‖fderiv ℝ (⇑psi) y.1 (Fs n y) - fderiv ℝ (⇑psi) y.1 (F y)‖ ≤ _
          rw [← map_sub]
          exact add_le_add le_rfl (((fderiv ℝ (⇑psi) y.1).le_opNorm _).trans
            (mul_le_of_le_one_right (norm_nonneg _) ((hbound n y).1.trans hn)))
    · exact hib.norm.add hb₀
    · exact .of_forall fun y => ((fderiv ℝ (⇑psi) y.1).continuous.tendsto _).comp (hvi y)
  exact ⟨hia, hib, tendsto_nhds_unique haLim
    (hbLim.neg.congr (fun n => (hdiv n psi).2.2.symm))⟩

end SpontaneousStochasticity.Yaglom
