module

public import SpontaneousStochasticity.Interfaces.Killedgraph
public import SpontaneousStochasticity.Viscous.Exist.Occupation
import SpontaneousStochasticity.Occupation.Identification
import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod

/-! # The discounted occupation integral as a Laplace transform -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Homogenization MarkovProcess MeasureTheory Set TopologicalSpace
open Interfaces.Event Interfaces.Gridselect Interfaces.Killedgraph
open scoped BoundedContinuousFunction ENNReal NNReal

/-- Fubini for the discounted, survival-restricted expectation of a bounded Borel datum. -/
theorem killedgraph_integral_occupation_eq_laplace {d : ℕ} (Q : Opens (Vec d))
    {lam : ℝ} (hlam : 0 < lam) (P : PathLaw d) {f : Vec d → ℝ} (hf : Measurable f)
    {b : ℝ} (hb : ∀ x, ‖f x‖ ≤ b) :
    (∫ w, Viscous.occupationIntegral (Q : Set (Vec d)) lam f w ∂P.toMeasure) =
      ∫ t in Ici (0 : ℝ), Real.exp (-lam * t) *
        (∫ w in {w : ContinuousPath (Vec d) |
          ENNReal.ofReal t < ContinuousPath.exitTime (Q : Set (Vec d)) w},
          f (w t.toNNReal) ∂P.toMeasure) := by
  let B : Set (ContinuousPath (Vec d) × ℝ) :=
    {p | ENNReal.ofReal p.2 < ContinuousPath.exitTime (Q : Set (Vec d)) p.1}
  have hB : MeasurableSet B := measurableSet_lt
    (ENNReal.measurable_ofReal.comp measurable_snd)
    ((ContinuousPath.measurable_exitTime _ Q.isOpen).comp measurable_fst)
  let F : ContinuousPath (Vec d) × ℝ → ℝ := B.indicator
    (fun p => Real.exp (-lam * p.2) * f (p.1 p.2.toNNReal))
  have hF : Measurable F := ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).measurable.comp measurable_snd |>.mul
      (hf.comp (ContinuousEval.continuous_eval.measurable.comp
        (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))))).indicator hB
  have he : IntegrableOn (fun t : ℝ => Real.exp (-lam * t)) (Ici 0) := by
    unfold IntegrableOn
    rw [← restrict_Ioi_eq_restrict_Ici]
    exact exp_neg_integrableOn_Ioi 0 hlam
  have hI : Integrable F (P.toMeasure.prod (volume.restrict (Ici (0 : ℝ)))) := by
    apply ((he.mul_const b).comp_snd P.toMeasure).mono' hF.aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    have hb0 := (norm_nonneg (f (p.1 p.2.toNNReal))).trans (hb (p.1 p.2.toNNReal))
    by_cases hp : p ∈ B
    · simp only [F, indicator_of_mem hp, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le
    · rw [show F p = 0 from indicator_of_notMem hp _, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le hb0
  have hleft (w : ContinuousPath (Vec d)) :
      Viscous.occupationIntegral (Q : Set (Vec d)) lam f w =
        ∫ t in Ici 0, F (w, t) := by
    let W := {t : ℝ | ENNReal.ofReal t < ContinuousPath.exitTime (Q : Set (Vec d)) w}
    have hW : MeasurableSet W := measurableSet_lt ENNReal.measurable_ofReal measurable_const
    change (∫ t in {t : ℝ | 0 ≤ t ∧ t ∈ W}, _) = ∫ t in Ici 0,
      W.indicator (fun t => Real.exp (-lam * t) * f (w t.toNNReal)) t
    rw [integral_indicator hW, Measure.restrict_restrict hW, inter_comm]
    rfl
  have hright (t : ℝ) :
      (∫ w, F (w, t) ∂P.toMeasure) =
        Real.exp (-lam * t) * (∫ w in {w : ContinuousPath (Vec d) |
          ENNReal.ofReal t < ContinuousPath.exitTime (Q : Set (Vec d)) w},
          f (w t.toNNReal) ∂P.toMeasure) := by
    let W := {w : ContinuousPath (Vec d) |
      ENNReal.ofReal t < ContinuousPath.exitTime (Q : Set (Vec d)) w}
    have hW : MeasurableSet W := measurableSet_lt measurable_const
      (ContinuousPath.measurable_exitTime _ Q.isOpen)
    change (∫ w, W.indicator (fun w => Real.exp (-lam * t) * f (w t.toNNReal)) w
      ∂P.toMeasure) = _
    rw [integral_indicator hW, integral_const_mul]
  simp_rw [hleft, ← hright]
  exact integral_integral_swap hI

/-- All-start compact-test identification of the killed graph resolvent. -/
theorem killedgraph_resolvent_pointwise
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {A : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hL : selectedOnEvent hd hg hA L)
    (j : A) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    (f u : C(Vec d, ℝ)) (hf : HasCompactSupport f)
    (hSupp : tsupport (⇑f) ⊆ (triadicCube d M : Set (Vec d)))
    (hu : isZeroKilledResolvent hd hg ⟨j.1, hA j.2⟩ 0 (pow_pos zero_lt_three M.val)
      ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u)
    (x : Vec d) (hx : x ∈ (triadicCube d M : Set (Vec d))) :
    u x = ∫ t in Ici (0 : ℝ), Real.exp (-lam * t) *
      (∫ w in {w : ContinuousPath (Vec d) |
        ENNReal.ofReal t < ContinuousPath.exitTime (triadicCube d M : Set (Vec d)) w},
        f (w t.toNNReal) ∂(L j x).toMeasure) := by
  let F : Vec d →ᵇ ℝ :=
    (⟨f, hf⟩ : CompactlySupportedContinuousMap (Vec d) ℝ).toBoundedContinuousFunction
  have hf0 : ∀ y ∉ (triadicCube d M : Set (Vec d)), f y = 0 := by
    intro y hy
    exact image_eq_zero_of_notMem_tsupport (fun h => hy (hSupp h))
  have h := SpontaneousStochasticity.Occupation.killedIdentificationStmt_cond
    d hd gamma hg A hA L hL j x M hx lam hlam f hf0 u hu
  exact h.trans (killedgraph_integral_occupation_eq_laplace (triadicCube d M) hlam (L j x)
    f.continuous.measurable (b := ‖F‖) fun y => F.norm_coe_le_norm y)

end SpontaneousStochasticity.Killedgraph
