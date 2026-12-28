module

public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
public import SpontaneousStochasticity.Shell.Actions

public import Homogenization.Ambient.Euclidean
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import SpontaneousStochasticity.Statements.Defs.GaussianFitDistance
public import SpontaneousStochasticity.Statements.Defs.RescaledTimeLaw
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Semicontinuity.Basic

/-! # Countable Gaussian fitting -/

public section

namespace SpontaneousStochasticity.Fit

open Algsuperdiff.Frozen.Assumptions Homogenization
open MarkovProcess Matrix MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction Matrix.Norms.Elementwise MatrixOrder NNReal Topology

private abbrev BLTest (d : ℕ) :=
  {g : Vec d →ᵇ ℝ // ∃ K : ℝ, 0 ≤ K ∧ ‖g‖ + K ≤ 1 ∧
    ∀ x y, |g x - g y| ≤ K * euclideanDist x y}

private theorem fit_BLTest_norm_le {d : ℕ} (g : BLTest d) : ‖g.1‖ ≤ 1 := by
  obtain ⟨K, hK, hnorm, _⟩ := g.2
  exact (le_add_of_nonneg_right hK).trans hnorm

private theorem fit_BL_eq_iSup {d : ℕ} (μ ν : ProbabilityMeasure (Vec d)) :
    boundedLipschitzDist μ ν =
      ⨆ g : BLTest d, |(∫ x, g.1 x ∂μ.toMeasure) - ∫ x, g.1 x ∂ν.toMeasure| := by
  unfold boundedLipschitzDist iSup
  congr 1
  ext r
  constructor
  · rintro ⟨g, K, hK, hnorm, hLip, rfl⟩
    exact ⟨⟨g, K, hK, hnorm, hLip⟩, rfl⟩
  · rintro ⟨⟨g, K, hK, hnorm, hLip⟩, rfl⟩
    exact ⟨g, K, hK, hnorm, hLip, rfl⟩

private instance fit_BLTest_nonempty (d : ℕ) : Nonempty (BLTest d) :=
  ⟨⟨0, 0, le_rfl, by simp, by simp⟩⟩

private theorem fit_BLTest_integral_abs_le {d : ℕ} (g : BLTest d)
    (μ : ProbabilityMeasure (Vec d)) : |∫ x, g.1 x ∂μ.toMeasure| ≤ 1 :=
  (BoundedContinuousFunction.norm_integral_le_norm (μ := μ.toMeasure) g.1).trans
    (fit_BLTest_norm_le g)

private theorem fit_BL_bddAbove {d : ℕ} (μ ν : ProbabilityMeasure (Vec d)) :
    BddAbove (range fun g : BLTest d =>
      |(∫ x, g.1 x ∂μ.toMeasure) - ∫ x, g.1 x ∂ν.toMeasure|) := by
  refine ⟨1 + 1, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact (abs_sub _ _).trans
    (add_le_add (fit_BLTest_integral_abs_le g μ) (fit_BLTest_integral_abs_le g ν))

/-- The probability-measure distance defined by the normalized bounded Lipschitz tests
is nonnegative. -/
theorem fit_boundedLipschitzDist_nonneg {d : ℕ} (μ ν : ProbabilityMeasure (Vec d)) :
    0 ≤ boundedLipschitzDist μ ν := by
  rw [fit_BL_eq_iSup]
  exact (abs_nonneg _).trans
    (le_ciSup (fit_BL_bddAbove μ ν) (Classical.choice (fit_BLTest_nonempty d)))

/-- A normalized bounded Lipschitz test is bounded by the distance. -/
theorem fit_boundedLipschitz_test_le {d : ℕ} (μ ν : ProbabilityMeasure (Vec d))
    (g : Vec d →ᵇ ℝ) (K : ℝ) (hK : 0 ≤ K) (hnorm : ‖g‖ + K ≤ 1)
    (hLip : ∀ x y, |g x - g y| ≤ K * euclideanDist x y) :
    |(∫ x, g x ∂μ.toMeasure) - ∫ x, g x ∂ν.toMeasure| ≤ boundedLipschitzDist μ ν := by
  rw [fit_BL_eq_iSup]
  exact le_ciSup (fit_BL_bddAbove μ ν) (⟨g, K, hK, hnorm, hLip⟩ : BLTest d)

/-- The difference of integrals against any bounded Lipschitz test. -/
theorem fit_boundedLipschitz_test_le_mul {d : ℕ} (μ ν : ProbabilityMeasure (Vec d))
    (g : Vec d →ᵇ ℝ) {K H : ℝ} (hK : 0 ≤ K) (hH : 0 < H)
    (hnorm : ‖g‖ + K ≤ H) (hLip : ∀ x y, |g x - g y| ≤ K * euclideanDist x y) :
    |(∫ x, g x ∂μ.toMeasure) - ∫ x, g x ∂ν.toMeasure| ≤
      H * boundedLipschitzDist μ ν := by
  let f := H⁻¹ • g
  have hn : ‖f‖ + H⁻¹ * K ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hH.le), ← mul_add]
    simpa only [inv_mul_cancel₀ hH.ne'] using
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.2 hH.le)
  have hl (x y : Vec d) : |f x - f y| ≤ (H⁻¹ * K) * euclideanDist x y := by
    change |H⁻¹ * g x - H⁻¹ * g y| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 hH.le), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip x y) (inv_nonneg.2 hH.le)
  have ht := fit_boundedLipschitz_test_le μ ν f _ (mul_nonneg (inv_nonneg.2 hH.le) hK) hn hl
  change |(∫ x, H⁻¹ • g x ∂μ.toMeasure) - ∫ x, H⁻¹ • g x ∂ν.toMeasure| ≤ _ at ht
  rw [integral_smul, integral_smul] at ht
  simp only [smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 hH.le)] at ht
  exact (div_le_iff₀ hH).1 (by simpa only [div_eq_mul_inv, mul_comm] using ht) |>.trans_eq (mul_comm _ _)

/-- Weak lower semicontinuity of the distance with one measure held fixed. -/
theorem fit_measurable_boundedLipschitzDist {d : ℕ} (ν : ProbabilityMeasure (Vec d)) :
    @Measurable _ _ (borel (ProbabilityMeasure (Vec d))) inferInstance
      (boundedLipschitzDist · ν) := by
  let : MeasurableSpace (ProbabilityMeasure (Vec d)) := borel _
  let : BorelSpace (ProbabilityMeasure (Vec d)) := ⟨rfl⟩
  simp only [fit_BL_eq_iSup]
  refine LowerSemicontinuous.measurable (lowerSemicontinuous_ciSup
    (fun μ => fit_BL_bddAbove μ ν) fun g => ?_)
  exact ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g.1).sub continuous_const).abs
    |>.lowerSemicontinuous

private theorem fit_BL_abs_sub_le {d : ℕ} (μ ν η : ProbabilityMeasure (Vec d))
    {b : ℝ} (hb : ∀ g : BLTest d, |(∫ x, g.1 x ∂ν.toMeasure) -
      ∫ x, g.1 x ∂η.toMeasure| ≤ b) :
    |boundedLipschitzDist μ ν - boundedLipschitzDist μ η| ≤ b := by
  simp only [fit_BL_eq_iSup]
  apply abs_le'.2
  constructor
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun g => ?_
    have hη := le_ciSup (fit_BL_bddAbove μ η) g
    calc
      _ ≤ |(∫ x, g.1 x ∂μ.toMeasure) - ∫ x, g.1 x ∂η.toMeasure| +
          |(∫ x, g.1 x ∂ν.toMeasure) - ∫ x, g.1 x ∂η.toMeasure| :=
        (abs_sub_le (∫ x, g.1 x ∂μ.toMeasure) (∫ x, g.1 x ∂η.toMeasure)
          (∫ x, g.1 x ∂ν.toMeasure)).trans_eq (congrArg (_ + ·) (abs_sub_comm _ _))
      _ ≤ _ := by simpa only [add_comm b] using add_le_add hη (hb g)
  · rw [neg_sub, sub_le_iff_le_add]
    refine ciSup_le fun g => ?_
    have hν := le_ciSup (fit_BL_bddAbove μ ν) g
    calc
      _ ≤ |(∫ x, g.1 x ∂μ.toMeasure) - ∫ x, g.1 x ∂ν.toMeasure| +
          |(∫ x, g.1 x ∂ν.toMeasure) - ∫ x, g.1 x ∂η.toMeasure| := abs_sub_le _ _ _
      _ ≤ _ := by simpa only [add_comm b] using add_le_add hν (hb g)

private local instance fit_matrix_secondCountable (d : ℕ) : SecondCountableTopology (Mat d) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

private abbrev FitRoots (d : ℕ) : Set (Mat d) := {B | B.PosSemidef}

private local instance fit_roots_secondCountable (d : ℕ) : SecondCountableTopology (FitRoots d) :=
  TopologicalSpace.secondCountableTopology_induced (FitRoots d) (Mat d) Subtype.val

private abbrev FitParams (d : ℕ) := Vec d × (FitRoots d)

private noncomputable def fitGaussian {d : ℕ} (p : FitParams d) : ProbabilityMeasure (Vec d) :=
  gaussianLaw p.1 (p.2.1 * p.2.1.conjTranspose) (Matrix.posSemidef_self_mul_conjTranspose p.2.1)

private theorem fit_sqrt_mul_conjTranspose {d : ℕ} {S : Mat d} (hS : S.PosSemidef) :
    CFC.sqrt S * (CFC.sqrt S).conjTranspose = S := by
  have hB : (CFC.sqrt S).PosSemidef := (CFC.sqrt_nonneg S).posSemidef
  rw [hB.isHermitian.eq, ← pow_two, CFC.sq_sqrt S hS.nonneg]

private theorem fitGaussian_surjective {d : ℕ} (a : Vec d) (S : Mat d) (hS : S.PosSemidef) :
    ∃ p : FitParams d, fitGaussian p = gaussianLaw a S hS := by
  refine ⟨(a, ⟨CFC.sqrt S, (CFC.sqrt_nonneg S).posSemidef⟩), ?_⟩
  unfold fitGaussian
  generalize_proofs
  congr 1
  exact fit_sqrt_mul_conjTranspose hS

private theorem fitGaussian_integral {d : ℕ} (p : FitParams d) (g : Vec d →ᵇ ℝ) :
    ∫ x, g x ∂(fitGaussian p).toMeasure =
      ∫ x, g (p.1 + (toEuclideanCLM (𝕜 := ℝ) p.2.1 x).ofLp)
        ∂(stdGaussian (HilbertVec d)) := by
  have hB := p.2.2
  have hroot : CFC.sqrt (p.2.1 * p.2.1.conjTranspose) = p.2.1 := by
    rw [hB.isHermitian.eq, ← pow_two, CFC.sqrt_sq _ hB.nonneg]
  change ∫ x, g x ∂((multivariateGaussian (HilbertVec.ofVec p.1)
    (p.2.1 * p.2.1.conjTranspose)).map HilbertVec.toVec) = _
  rw [multivariateGaussian, hroot]
  rw [integral_map (PiLp.continuous_ofLp _ _).measurable.aemeasurable
    g.continuous.aestronglyMeasurable]
  have hF : Continuous (fun x : HilbertVec d => HilbertVec.ofVec p.1 +
      toEuclideanCLM (𝕜 := ℝ) p.2.1 x) := continuous_const.add (ContinuousLinearMap.continuous _)
  have hg : Continuous (fun x : HilbertVec d => g x.ofLp) :=
    g.continuous.comp (PiLp.continuous_ofLp _ _)
  rw [integral_map hF.measurable.aemeasurable hg.aestronglyMeasurable]
  rfl

private theorem fit_continuous_affine {d : ℕ} (x : HilbertVec d) :
    Continuous (fun p : FitParams d => p.1 + (toEuclideanCLM (𝕜 := ℝ) p.2.1 x).ofLp) := by
  have harg : Continuous (fun p : FitParams d => (p.2.1, x)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk continuous_const
  have hEval : Continuous (fun p : Mat d × HilbertVec d =>
      toEuclideanCLM (n := Fin d) (𝕜 := ℝ) p.1 p.2) :=
    continuous_uncurry_toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  have hCLM := hEval.comp harg
  exact continuous_fst.add ((PiLp.continuous_ofLp _ _).comp hCLM)

private theorem fit_continuous_affine_sample {d : ℕ} (p : FitParams d) :
    Continuous (fun x : HilbertVec d => p.1 + (toEuclideanCLM (𝕜 := ℝ) p.2.1 x).ofLp) :=
  continuous_const.add ((PiLp.continuous_ofLp _ _).comp (ContinuousLinearMap.continuous _))

private theorem fitGaussian_continuous (d : ℕ) : Continuous (fitGaussian (d := d)) := by
  refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.2 fun g => ?_
  simp only [fitGaussian_integral]
  refine continuous_of_dominated (bound := fun _ => ‖g‖)
    (fun p => (g.continuous.comp (fit_continuous_affine_sample p)).aestronglyMeasurable)
    (fun p => ae_of_all _ fun x => g.norm_coe_le_norm _) (integrable_const _) ?_
  exact ae_of_all _ fun x => g.continuous.comp (fit_continuous_affine x)

private theorem fit_continuous_euclideanDist {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f g : X → Vec d} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => euclideanDist (f x) (g x)) := by
  have h : Continuous (fun x => HilbertVec.ofVec (f x - g x)) :=
    (PiLp.continuous_toLp _ _).comp (hf.sub hg)
  simpa only [euclideanDist, euclideanNorm_eq_norm_ofVec] using h.norm

private theorem fit_boundedLipschitzDist_continuous_gaussian {d : ℕ}
    (μ : ProbabilityMeasure (Vec d)) :
    Continuous (fun p => boundedLipschitzDist μ (fitGaussian p)) := by
  let f (p : FitParams d) (x : HilbertVec d) :=
    p.1 + (toEuclideanCLM (𝕜 := ℝ) p.2.1 x).ofLp
  rw [continuous_iff_continuousAt]
  intro q
  let b (p : FitParams d) (x : HilbertVec d) := min 2 (euclideanDist (f p x) (f q x))
  have hb₀ (p : FitParams d) (x : HilbertVec d) : 0 ≤ b p x :=
    le_min (by norm_num) (euclideanDist_nonneg _ _)
  have hb₂ (p : FitParams d) (x : HilbertVec d) : ‖b p x‖ ≤ 2 := by
    rw [Real.norm_of_nonneg (hb₀ p x)]
    exact min_le_left _ _
  have hbmeas (p : FitParams d) : Continuous (b p) := continuous_const.min
    (fit_continuous_euclideanDist (fit_continuous_affine_sample p) (fit_continuous_affine_sample q))
  have hbc : Continuous (fun p => ∫ x, b p x ∂(stdGaussian (HilbertVec d))) :=
    continuous_of_dominated (bound := fun _ => 2)
      (fun p => (hbmeas p).aestronglyMeasurable) (fun p => ae_of_all _ (hb₂ p))
      (integrable_const _) (ae_of_all _ fun x => continuous_const.min
        (fit_continuous_euclideanDist (fit_continuous_affine x) continuous_const))
  have hbq : (∫ x, b q x ∂(stdGaussian (HilbertVec d))) = 0 := by
    simp [b]
  have hbound (p : FitParams d) : ‖boundedLipschitzDist μ (fitGaussian p) -
      boundedLipschitzDist μ (fitGaussian q)‖ ≤ ∫ x, b p x ∂(stdGaussian (HilbertVec d)) := by
    rw [Real.norm_eq_abs]
    refine fit_BL_abs_sub_le _ _ _ fun g => ?_
    have hcont (a : FitParams d) : Continuous (fun x => g.1 (f a x)) :=
      g.1.continuous.comp (fit_continuous_affine_sample a)
    have hInt (a : FitParams d) : Integrable (fun x => g.1 (f a x))
        (stdGaussian (HilbertVec d)) :=
      (integrable_const ‖g.1‖).mono' (hcont a).aestronglyMeasurable
        (ae_of_all _ fun _ => g.1.norm_coe_le_norm _)
    have hbInt : Integrable (b p) (stdGaussian (HilbertVec d)) :=
      (integrable_const (2 : ℝ)).mono' (hbmeas p).aestronglyMeasurable (ae_of_all _ (hb₂ p))
    rw [fitGaussian_integral, fitGaussian_integral, ← integral_sub (hInt p) (hInt q),
      ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hbInt
    obtain ⟨K, hK, hnorm, hLip⟩ := g.2
    have hK₁ : K ≤ 1 := (le_add_of_nonneg_left (norm_nonneg _)).trans hnorm
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    apply le_min
    · have hpt (a : FitParams d) : |g.1 (f a x)| ≤ 1 :=
        (g.1.norm_coe_le_norm _).trans (fit_BLTest_norm_le g)
      exact (abs_sub _ _).trans (by linarith only [hpt p, hpt q])
    · exact (hLip _ _).trans (mul_le_of_le_one_left (euclideanDist_nonneg _ _) hK₁)
  have hlim := hbc.continuousAt (x := q)
  rw [ContinuousAt, hbq] at hlim
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) hbound hlim)

private theorem fit_gaussianFitDistance_eq_sInf {d : ℕ} (μ : ProbabilityMeasure (Vec d)) :
    gaussianFitDistance μ = sInf (range (boundedLipschitzDist μ ∘ fitGaussian)) := by
  unfold gaussianFitDistance
  congr 1
  ext r
  constructor
  · rintro ⟨a, S, hS, rfl⟩
    obtain ⟨p, hp⟩ := fitGaussian_surjective a S hS
    exact ⟨p, congrArg (boundedLipschitzDist μ) hp⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, _, Matrix.posSemidef_self_mul_conjTranspose p.2.1, rfl⟩

private theorem fit_countable_infimum {d : ℕ} {Q : Set (FitParams d)} (hQ : Dense Q)
    (μ : ProbabilityMeasure (Vec d)) :
    gaussianFitDistance μ = sInf (boundedLipschitzDist μ ∘ fitGaussian '' Q) := by
  let f := boundedLipschitzDist μ ∘ fitGaussian
  have hf : Continuous f := fit_boundedLipschitzDist_continuous_gaussian μ
  have hlow : BddBelow (range f) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact fit_boundedLipschitzDist_nonneg _ _⟩
  have hpar : Nonempty (FitParams d) := ⟨(0, ⟨0, Matrix.PosSemidef.zero⟩)⟩
  have hQne : Q.Nonempty := Dense.nonempty hQ
  rw [fit_gaussianFitDistance_eq_sInf]
  apply le_antisymm
  · exact le_csInf (hQne.image f) (fun _ hr => csInf_le hlow (image_subset_range _ _ hr))
  · refine le_csInf (range_nonempty f) ?_
    rintro _ ⟨p, rfl⟩
    by_contra! h
    obtain ⟨q, hq, hq'⟩ := hQ.inter_open_nonempty (f ⁻¹' Iio (sInf (f '' Q)))
      (isOpen_Iio.preimage hf) ⟨p, h⟩
    exact (not_lt_of_ge (csInf_le (hlow.mono (image_subset_range _ _)) ⟨q, hq', rfl⟩)) hq

/-- The infimum over all Gaussian means and positive semidefinite covariances is
Borel measurable in the law being fitted. -/
theorem fit_measurable_gaussianFitDistance (d : ℕ) :
    @Measurable _ _ (borel (ProbabilityMeasure (Vec d))) inferInstance
      (gaussianFitDistance (d := d)) := by
  obtain ⟨Q, hQc, hQ⟩ := TopologicalSpace.exists_countable_dense (FitParams d)
  let : Countable Q := hQc.to_subtype
  have heq : gaussianFitDistance (d := d) =
      fun μ => ⨅ p : Q, boundedLipschitzDist μ (fitGaussian p.1) := by
    funext μ
    rw [fit_countable_infimum hQ μ, iInf, image_eq_range]
    rfl
  rw [heq]
  exact Measurable.iInf fun p => fit_measurable_boundedLipschitzDist (fitGaussian p.1)

private theorem fit_measurable_rescaledTimeLaw {d : ℕ} {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (t : ℝ≥0) (ht : 0 < t) :
    @Measurable _ _ (borel (PathLaw d)) (borel (ProbabilityMeasure (Vec d)))
      (rescaledTimeLaw hg hcstar t ht) := by
  let : MeasurableSpace (PathLaw d) := borel _
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  let : MeasurableSpace (ProbabilityMeasure (Vec d)) := borel _
  let : BorelSpace (ProbabilityMeasure (Vec d)) := ⟨rfl⟩
  have hf := (ContinuousPath.continuous_eval (alpha := Vec d) t).const_smul
    (inviscidSpreadingLength hg hcstar t)⁻¹
  exact (ProbabilityMeasure.continuous_map hf).measurable

end SpontaneousStochasticity.Fit
