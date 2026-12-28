module

public import SpontaneousStochasticity.Sharp.Statement
public import SpontaneousStochasticity.Deductions.Spreading.Rates
import SpontaneousStochasticity.Gauss.Scales
import SpontaneousStochasticity.Fit.Measurability
import SpontaneousStochasticity.Fit.MatchedGaussian
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Deductions.Chain.Viscous
import SpontaneousStochasticity.Deductions.Invariance.Sample
import SpontaneousStochasticity.Deductions.Event.Selection
import SpontaneousStochasticity.SpreadingTheorem.Product
import SpontaneousStochasticity.SpreadingTheorem.Separation
import SpontaneousStochasticity.SpreadingTheorem.Threshold
import SpontaneousStochasticity.Gauss.Asymptotics

/-! # Gaussian approximation and separation of two particles at a fixed time -/

public section

namespace SpontaneousStochasticity.Deductions.Spreading

open Filter Homogenization MarkovProcess MeasureTheory Set
open Gauss SpreadingTheorem Viscous Sharp PathResults
open scoped ENNReal NNReal Topology

variable {d : ℕ} {γ cstar : ℝ}

private theorem fit_bounds (μ : ProbabilityMeasure (Vec d)) :
    0 ≤ gaussianFitDistance μ ∧ gaussianFitDistance μ ≤ boundedLipschitzDist μ (normal d) := by
  unfold gaussianFitDistance
  let S : Set ℝ := {v | ∃ (a : Vec d) (B : Mat d) (hB : B.PosSemidef),
    v = boundedLipschitzDist μ (gaussianLaw a B hB)}
  have hm : boundedLipschitzDist μ (normal d) ∈ S :=
    ⟨0, Matrix.diagonal (fun _ => 2), Matrix.PosSemidef.diagonal (fun _ => by norm_num), rfl⟩
  have hl : ∀ v ∈ S, 0 ≤ v := by
    rintro _ ⟨a, B, hB, rfl⟩
    exact Fit.fit_boundedLipschitzDist_nonneg _ _
  exact ⟨le_csInf ⟨_, hm⟩ hl, csInf_le ⟨0, hl⟩ hm⟩

private theorem integral_of_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (h2 : ∀ x, f x ≤ 2)
    {p b : ℝ} (hb : 0 ≤ b) {G : Set Ω} (hG : MeasurableSet G)
    (hp : ENNReal.ofReal (1 - Real.exp (-p)) ≤ μ G) (hgood : ∀ x ∈ G, f x ≤ b) :
    (∫ x, f x ∂μ) ≤ b + 2 * Real.exp (-p) := by
  have hprob : 1 - Real.exp (-p) ≤ μ.real G :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hp
  have hI := (integrable_const (μ := μ) (2 : ℝ)).indicator hG.compl
  refine (integral_mono hf ((integrable_const b).add hI) ?_).trans ?_
  · intro x
    change f x ≤ b + Gᶜ.indicator (fun _ => (2 : ℝ)) x
    by_cases hx : x ∈ G
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hx), add_zero]
      exact hgood x hx
    · rw [indicator_of_mem (mem_compl hx)]
      exact (h2 x).trans (le_add_of_nonneg_left hb)
  · rw [integral_add' (integrable_const b) hI, integral_const, probReal_univ, one_smul,
      integral_indicator hG.compl, setIntegral_const, probReal_compl_eq_one_sub hG, smul_eq_mul]
    linarith only [hprob]

private theorem measurable_rescale (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar)
    (t : ℝ≥0) (ht : 0 < t) :
    @Measurable _ _ (borel (PathLaw d)) (borel (ProbabilityMeasure (Vec d)))
      (rescaledTimeLaw hg hc t ht) := by
  let : MeasurableSpace (PathLaw d) := borel _
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  let : MeasurableSpace (ProbabilityMeasure (Vec d)) := borel _
  let : BorelSpace (ProbabilityMeasure (Vec d)) := ⟨rfl⟩
  exact (ProbabilityMeasure.continuous_map
    ((ContinuousPath.continuous_eval (alpha := Vec d) t).const_smul
      (inviscidSpreadingLength hg hc t)⁻¹)).measurable

private theorem event_average {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {A : Set Ω} (hA : MeasurableSet A) {f : A → ℝ}
    [IsProbabilityMeasure (P.toMeasure.comap ((↑) : A → Ω))]
    (hf : Integrable f (P.toMeasure.comap ((↑) : A → Ω))) (h2 : ∀ x, f x ≤ 2)
    {p b : ℝ} (hb : 0 ≤ b) {G : Set Ω} (hGA : G ⊆ A) (hG : MeasurableSet G)
    (hp : ENNReal.ofReal (1 - Real.exp (-p)) ≤ P.toMeasure G)
    (hgood : ∀ j, ∀ hj : j ∈ G, f ⟨j, hGA hj⟩ ≤ b) :
    (∫ j, f j ∂(P.toMeasure.comap ((↑) : A → Ω))) ≤ b + 2 * Real.exp (-p) := by
  apply integral_of_event _ hf h2 hb (hG.preimage (measurable_subtype_coe (p := (· ∈ A))))
  · rw [comap_subtype_coe_apply hA, image_preimage_eq_of_subset]
    · exact hp
    · rwa [Subtype.range_coe]
  · exact fun j hj => hgood j.1 hj

/-- Theorem 1.2. The Gaussian approximation at two probability orders gives the
mean upper bound and the simultaneous event for one and two particles. -/
theorem spreadingAtFixedTime (h_gauss : gaussianApproximationStmt)
    (h_deviation : deviationStmt) (hv : viscousLawsStmt) : spreadingAtFixedTimeStmt := by
  intro d hd
  obtain ⟨Cd, hCd, hgauss⟩ := h_gauss d hd
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨c₀, hc₀, hr⟩ := spreading_power_small (C := Cd) hdpos
    (show (0 : ℝ) < 1 / 8 by norm_num)
  have hradius : Cd * c₀ ^ d ≤ 1 / 8 := by
    simpa only [Real.rpow_natCast] using hr c₀ hc₀ le_rfl
  refine ⟨c₀, Cd, hc₀, hCd, ?_⟩
  intro cstar hc
  obtain ⟨gs, c, hcpos, hlower⟩ := h_deviation d hd cstar hc
  obtain ⟨gu, U, hU, hu⟩ := hgauss cstar hc
  let C := 2 * U + 2
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨go, hgo, _, ho⟩ := order_threshold
  obtain ⟨gb, hgb, hball⟩ := spreading_power_small (C := C)
    (show 0 < (d : ℝ) / (4 * (d + 1)) by positivity) (show (0 : ℝ) < 1 / 8 by norm_num)
  let g := min gs.1 (min gu.1 (min go gb))
  have hgs : g ≤ gs.1 := min_le_left _ _
  have hgu : g ≤ gu.1 := (min_le_right _ _).trans (min_le_left _ _)
  have hgo' : g ≤ go := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgb' : g ≤ gb := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨g, lt_min gs.2.1 (lt_min gu.2.1 (lt_min hgo hgb)), hgs.trans gs.2.2⟩,
    c / 10, C, by positivity, hC, ?_⟩
  intro γ hγ P hP hg viscous hvis A hA L hL t ht timeLaw normal2 normal4
  have hcanonical : viscous = livePathLawFor hd hg := by
    funext j ν
    exact Chain.identify hd hg j ν hv (hvis j ν)
  subst viscous
  let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
  let : IsProbabilityMeasure μ := by
    constructor
    rw [comap_subtype_coe_apply hL.2.1, image_univ, Subtype.range_coe, hL.2.2.1]
  obtain ⟨m, hm, _⟩ := gaussianTimeScaleExistsUnique γ cstar hg hc t ht
  have hp := ho γ hg.1 (hγ.2.trans hgo')
  have hsmall := hball γ hg.1 (hγ.2.trans hgb')
  have hevent (p : ℝ) (hp1 : 1 ≤ p) :=
    (hu γ ⟨hg.1, hγ.2.trans hgu⟩ P hP t ht m hm p hp1).2 A hA L hL
  have hmeas : @Measurable _ _ inferInstance (borel (ProbabilityMeasure (Vec d))) timeLaw :=
    (measurable_rescale hg hc t ht).comp
      ((Event.selected_measurable hv hd hg hA L (Invariance.canonical_selected hd hg hL)).comp
        (measurable_id.prodMk measurable_const))
  let f := fun j => gaussianFitDistance (timeLaw j)
  have hfmeas : Measurable f := (Fit.fit_measurable_gaussianFitDistance d).comp hmeas
  have htwo (j : A) : f j ≤ 2 :=
    (fit_bounds (timeLaw j)).2.trans (Fit.fit_boundedLipschitzDist_le_two _ _)
  have hint : Integrable f μ := by
    apply Integrable.of_bound hfmeas.aestronglyMeasurable 2
    exact Eventually.of_forall fun j => (abs_of_nonneg (fit_bounds (timeLaw j)).1).le.trans (htwo j)
  refine ⟨?_, hfmeas, ?_, ?_⟩
  · obtain ⟨G, hGA, hG, hprob, hgood⟩ :=
      hevent (sharpOrder γ) ((gaussianLogScale_ge_one γ).trans hp)
    refine ⟨G, hGA, hG, by simpa only [sharpOrder, gaussianLogScale, Real.rpow_eq_pow] using hprob, ?_⟩
    intro j hj sample law paths
    have H := sharp_bounds hg.1 hU hp (hgood j hj)
    have hBL : boundedLipschitzDist law normal2 ≤ C * γ ^ (1 / 4 : ℝ) := H.1
    have hmass (r : ℝ) (hr : 0 < r) (y : Vec d) :
        law.toMeasure {z | euclideanDist z y ≤ r} ≤ ENNReal.ofReal
          (Cd * r ^ d + C * γ ^ ((d : ℝ) / (4 * (d + 1)))) := by
      have hb := H.2 r hr y
      rw [← Real.rpow_mul hg.1.le,
        show (1 / 4 : ℝ) * (d / ((d : ℝ) + 1)) = d / (4 * ((d : ℝ) + 1)) by rw [← div_div]; ring] at hb
      exact hb
    refine ⟨hBL, hmass, ?_, ?_⟩
    · exact (spreading_difference_bl_le hg hc t ht paths).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hBL (by norm_num))
    · apply spreading_separation_prob hg hc t ht paths c₀
      intro y
      have hquarter : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [← hquarter]
      apply (hmass c₀ hc₀ y).trans
      apply ENNReal.ofReal_le_ofReal
      linarith only [hradius, hsmall]
  · exact (hlower γ ⟨hg.1, hγ.2.trans hgs⟩ P hP A hA L hL t ht).2.2.2
  · obtain ⟨G, hGA, hG, hprob, hgood⟩ :=
      hevent (gaussianLogScale γ) (gaussianLogScale_ge_one γ)
    have hrate : 0 ≤ U * gaussianError γ (gaussianLogScale γ) := by
      unfold gaussianError
      positivity
    refine (event_average P hL.2.1 hint htwo hrate hGA hG hprob
      (fun j hj => (fit_bounds _).2.trans (hgood j hj).1)).trans ?_
    exact error_mean U γ hU hg.1 (hg.2.trans (by norm_num))

end SpontaneousStochasticity.Deductions.Spreading
