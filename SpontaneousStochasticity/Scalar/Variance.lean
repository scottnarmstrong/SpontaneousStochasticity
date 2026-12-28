module

public import SpontaneousStochasticity.Interfaces.Scalar
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Function.L2Space

/-! # Conditional second moments and integrated variance of a scalar -/

public section

namespace SpontaneousStochasticity.Scalar

open Homogenization MarkovProcess MeasureTheory TopologicalSpace
open Interfaces.Invariance
open scoped ENNReal NNReal InnerProductSpace

/-- At each time the whole-space path expectation determines the orbit as an `L²` class. -/
theorem scalar_pathOrbit_unique {d : ℕ} {L : Vec d → PathLaw d}
    {f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))}
    {a b : ℝ≥0 → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))}
    (ha : IsL2PathOrbit L ⊤ f a) (hb : IsL2PathOrbit L ⊤ f b) : a = b := by
  funext t
  apply Lp.ext
  filter_upwards [ha t, hb t] with x hax hbx
  obtain ⟨_, hax⟩ := hax
  obtain ⟨_, hbx⟩ := hbx
  exact hax.trans hbx.symm

/-- The integral of the square of a representative is the squared `L²` norm. -/
theorem scalar_integral_sq_eq {d : ℕ}
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) :
    (∫ x, f x ^ 2) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, setIntegral_univ]
  simp only [RCLike.inner_apply, conj_trivial, pow_two]

/-- Lebesgue invariance gives the exact second moment, with finiteness at a.e. start. -/
theorem scalar_path_secondMoment {d : ℕ} {L : Vec d → PathLaw d}
    (hL : Measurable (fun x => (L x).toMeasure)) (hInv : hasDissipationLebesgueInvariance L)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (T : ℝ≥0)
    (g : Vec d → ℝ) (hg : Measurable g) (hgf : g =ᵐ[volume] f) :
    let q := fun x => ∫ w, g (w T) ^ 2 ∂(L x).toMeasure
    (∀ᵐ x ∂volume, Integrable (fun w : ContinuousPath (Vec d) => g (w T) ^ 2) (L x).toMeasure) ∧
      Integrable q volume ∧ (∫ x, q x) = ‖f‖ ^ 2 := by
  let square := fun x => g x ^ 2
  let mass := fun x => ∫⁻ w, ENNReal.ofReal (square (w T)) ∂(L x).toMeasure
  have hsq : Measurable square := hg.pow_const 2
  have hsample : Measurable (fun w : ContinuousPath (Vec d) => square (w T)) :=
    hsq.comp (ContinuousPath.continuous_eval T).measurable
  have hm : Measurable mass := (Measure.measurable_lintegral hsample.ennreal_ofReal).comp hL
  have hmass : (∫⁻ x, mass x) = ∫⁻ x, ENNReal.ofReal (square x) :=
    hInv T _ hsq.ennreal_ofReal
  have hsqEq : square =ᵐ[volume] fun x => f x ^ 2 := hgf.mono fun _ hx => congrArg (· ^ 2) hx
  have hsqInt : Integrable square volume := by
    have hfInt := (Lp.memLp f).integrable_sq
    apply Integrable.congr (f := fun x => f x ^ 2) (g := square) ?_ hsqEq.symm
    exact hfInt.mono_measure (le_of_eq Measure.restrict_univ.symm)
  have hnonneg : ∀ᵐ x ∂volume, 0 ≤ square x := .of_forall fun x => sq_nonneg (g x)
  have hfin : (∫⁻ x, mass x) ≠ ∞ := by
    rw [hmass]
    exact ((hasFiniteIntegral_iff_ofReal hnonneg).mp hsqInt.hasFiniteIntegral).ne
  have hin : ∀ᵐ x ∂volume, Integrable (fun w : ContinuousPath (Vec d) => g (w T) ^ 2)
      (L x).toMeasure := by
    filter_upwards [ae_lt_top hm hfin] with x hx
    refine ⟨hsample.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun w : ContinuousPath (Vec d) => sq_nonneg (g (w T)))]
    exact hx
  change _ ∧ Integrable (fun x => ∫ w, square (w T) ∂(L x).toMeasure) volume ∧ _
  refine ⟨hin, ?_, ?_⟩
  · have hq : (fun x => ∫ w, square (w T) ∂(L x).toMeasure) = fun x => (mass x).toReal := by
      funext x
      exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun w : ContinuousPath (Vec d) => sq_nonneg (g (w T)))
        hsample.aestronglyMeasurable
    rw [hq]
    exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  · calc
      (∫ x, ∫ w, square (w T) ∂(L x).toMeasure) = ∫ x, (mass x).toReal := by
        apply integral_congr_ae
        exact .of_forall fun x => integral_eq_lintegral_of_nonneg_ae
          (.of_forall fun w : ContinuousPath (Vec d) => sq_nonneg (g (w T))) hsample.aestronglyMeasurable
      _ = (∫⁻ x, mass x).toReal := integral_toReal hm.aemeasurable
        (ae_lt_top hm hfin)
      _ = ∫ x, square x := by rw [hmass, integral_eq_lintegral_of_nonneg_ae hnonneg hsq.aestronglyMeasurable]
      _ = ∫ x, f x ^ 2 := integral_congr_ae hsqEq
      _ = ‖f‖ ^ 2 := scalar_integral_sq_eq f

/-- The fixed-time energy gap is the integral of the conditional variance. -/
theorem scalar_variance {d : ℕ} {L : Vec d → PathLaw d}
    (hL : Measurable (fun x => (L x).toMeasure)) (hInv : hasDissipationLebesgueInvariance L)
    (S : MarkovProcess.Semigroup.StronglyContinuousContractionSemigroup
      (Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))))
    (hS : isWholeSpacePathSemigroup L S)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (T : ℝ≥0)
    (g : Vec d → ℝ) (hg : Measurable g) (hgf : g =ᵐ[volume] f) :
    let sample := fun w : ContinuousPath (Vec d) => g (w T)
    let variance := fun x : Vec d =>
      (∫ w, (sample w) ^ 2 ∂(L x).toMeasure) - (∫ w, sample w ∂(L x).toMeasure) ^ 2
    (∀ᵐ x ∂volume, Integrable (fun w => (sample w) ^ 2) (L x).toMeasure) ∧
      Integrable variance volume ∧ ‖f‖ ^ 2 - ‖S T f‖ ^ 2 = ∫ x, variance x := by
  obtain ⟨hSample, hSquare, hMass⟩ := scalar_path_secondMoment hL hInv f T g hg hgf
  have hMean : (fun x => (∫ w, g (w T) ∂(L x).toMeasure) ^ 2) =ᵐ[volume]
      (fun x => (S T f x) ^ 2) := ((hS f).2 g hg hgf T).mono fun x hx =>
        congrArg (· ^ 2) hx.2.symm
  have hNorm : Integrable (fun x => (S T f x) ^ 2) volume :=
    ((Lp.memLp (S T f)).integrable_sq).mono_measure (le_of_eq Measure.restrict_univ.symm)
  have hMeanInt := hNorm.congr hMean.symm
  refine ⟨hSample, hSquare.sub hMeanInt, ?_⟩
  dsimp only
  rw [integral_sub hSquare hMeanInt, hMass, integral_congr_ae hMean, scalar_integral_sq_eq]

end SpontaneousStochasticity.Scalar
