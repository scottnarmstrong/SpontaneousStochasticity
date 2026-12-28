module

public import SpontaneousStochasticity.Killedgraph.Generator
public import SpontaneousStochasticity.Interfaces.Invariance
import SpontaneousStochasticity.Killedgraph.Operator
import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # The L² Laplace integral paired with a test vector -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory ProbabilityTheory
  Set TopologicalSpace
open Interfaces.Invariance Interfaces.Killedgraph
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

/-- View the operator family with its path-semigroup laws as a MarkovProcess semigroup. -/
@[expose] def killedgraphSemigroupBundle {d : ℕ} {L : Vec d → PathLaw d} {Q : Opens (Vec d)}
    {S : ℝ≥0 → ScalarL2 (Q : Set (Vec d)) →L[ℝ] ScalarL2 (Q : Set (Vec d))}
    (hS : isKilledL2Semigroup L Q S) :
    StronglyContinuousContractionSemigroup (ScalarL2 (Q : Set (Vec d))) where
  operator := S
  operator_zero := hS.1
  operator_add := hS.2.1
  opNorm_le_one := hS.2.2.1
  continuous_orbit f := (hS.2.2.2 f).1

/-- The Laplace integral of the strongly continuous orbit, including time zero. -/
theorem killedgraph_laplace_integrable {d : ℕ} {Q : Opens (Vec d)}
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Q : Set (Vec d))))
    (lam : PositiveShift) (f : ScalarL2 (Q : Set (Vec d))) :
    IntegrableOn (S.laplaceIntegrand lam f) (Ici 0) := by
  unfold IntegrableOn
  rw [← restrict_Ioi_eq_restrict_Ici]
  exact S.integrableOn_laplaceIntegrand lam.2 f

theorem killedgraph_resolvent_eq_laplace {d : ℕ} {Q : Opens (Vec d)}
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Q : Set (Vec d))))
    (lam : PositiveShift) (f : ScalarL2 (Q : Set (Vec d))) :
    S.resolvent lam f = ∫ t in Ici 0, S.laplaceIntegrand lam f t := by
  rw [S.resolvent_apply, restrict_Ioi_eq_restrict_Ici]

private theorem measurable_killedgraph_time_integral {d : ℕ} (L : Vec d → PathLaw d)
    (hL : Measurable L) (Q : Opens (Vec d)) {f : Vec d → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × Vec d => ∫ w in {w : ContinuousPath (Vec d) |
      ENNReal.ofReal p.1 < ContinuousPath.exitTime (Q : Set (Vec d)) w},
      f (w p.1.toNNReal) ∂(L p.2).toMeasure) := by
  let K : ProbabilityTheory.Kernel (ℝ × Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun p => (L p.2).toMeasure, measurable_subtype_coe.comp (hL.comp measurable_snd)⟩
  let : IsMarkovKernel K := ⟨fun p => (L p.2).2⟩
  let B : Set ((ℝ × Vec d) × ContinuousPath (Vec d)) :=
    {p | ENNReal.ofReal p.1.1 < ContinuousPath.exitTime (Q : Set (Vec d)) p.2}
  have hB : MeasurableSet B := measurableSet_lt
    (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_fst))
    ((ContinuousPath.measurable_exitTime _ Q.isOpen).comp measurable_snd)
  let F (p : (ℝ × Vec d) × ContinuousPath (Vec d)) := f (p.2 p.1.1.toNNReal)
  have hF : Measurable F := hf.comp (ContinuousEval.continuous_eval.measurable.comp
    (measurable_snd.prodMk (measurable_real_toNNReal.comp (measurable_fst.comp measurable_fst))))
  have he : (fun p : ℝ × Vec d => ∫ w in {w : ContinuousPath (Vec d) |
      ENNReal.ofReal p.1 < ContinuousPath.exitTime (Q : Set (Vec d)) w},
      f (w p.1.toNNReal) ∂(L p.2).toMeasure) =
      fun p => ∫ w, B.indicator F (p, w) ∂K p := by
    funext p
    have hBp : MeasurableSet {w : ContinuousPath (Vec d) |
        ENNReal.ofReal p.1 < ContinuousPath.exitTime (Q : Set (Vec d)) w} :=
      measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime _ Q.isOpen)
    exact (integral_indicator hBp).symm
  rw [he]
  exact ((hF.indicator hB).stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable

private theorem norm_killedgraph_time_integral_le {d : ℕ} (L : Vec d → PathLaw d)
    (Q : Opens (Vec d)) (f : Vec d →ᵇ ℝ) (t : ℝ) (x : Vec d) :
    ‖∫ w in {w : ContinuousPath (Vec d) |
        ENNReal.ofReal t < ContinuousPath.exitTime (Q : Set (Vec d)) w},
      f (w t.toNNReal) ∂(L x).toMeasure‖ ≤ ‖f‖ := by
  let B := {w : ContinuousPath (Vec d) | ENNReal.ofReal t < ContinuousPath.exitTime (Q : Set _) w}
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (ContinuousPath.measurable_exitTime _ Q.isOpen)
  change ‖∫ w in B, f (w t.toNNReal) ∂(L x).toMeasure‖ ≤ _
  rw [← integral_indicator hB]
  have hBound : ∀ᵐ w ∂(L x).toMeasure, ‖B.indicator (fun w => f (w t.toNNReal)) w‖ ≤ ‖f‖ := by
    refine ae_of_all _ fun w => ?_
    by_cases hw : w ∈ B
    · rw [indicator_of_mem hw]
      exact f.norm_coe_le_norm _
    · rw [indicator_of_notMem hw, norm_zero]
      exact norm_nonneg _
  exact (norm_integral_le_of_norm_le_const hBound).trans (by simp)

/-- Pairing the Bochner Laplace integral with any L² vector yields the scalar
time integral of the path expectations, with Fubini justified by the exponential bound. -/
theorem killedgraph_laplace_pairing {d : ℕ} (L : Vec d → PathLaw d)
    (hL : Measurable L) (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d))
    [IsFiniteMeasure (volume.restrict (Q : Set (Vec d)))]
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Q : Set (Vec d))))
    (hS : ∀ g, IsL2PathOrbit L Q g (fun t => S t g))
    (lam : PositiveShift) (f : Vec d →ᵇ ℝ) (g v : ScalarL2 (Q : Set (Vec d)))
    (hfg : (⇑f : Vec d → ℝ) =ᵐ[volume.restrict (Q : Set (Vec d))] g) :
    inner ℝ v (S.resolvent lam g) =
      ∫ x in (Q : Set (Vec d)), v x * (∫ t in Ici (0 : ℝ), Real.exp (-(lam : ℝ) * t) *
        (∫ w in {w : ContinuousPath (Vec d) |
          ENNReal.ofReal t < ContinuousPath.exitTime (Q : Set (Vec d)) w},
          f (w t.toNNReal) ∂(L x).toMeasure)) := by
  let μ := volume.restrict (Q : Set (Vec d))
  let η := volume.restrict (Ici (0 : ℝ))
  let F (t : ℝ) (x : Vec d) := ∫ w in {w : ContinuousPath (Vec d) |
    ENNReal.ofReal t < ContinuousPath.exitTime (Q : Set (Vec d)) w},
    f (w t.toNNReal) ∂(L x).toMeasure
  let e (t : ℝ) := Real.exp (-(lam : ℝ) * t)
  have he : Integrable e η := by
    change Integrable e (volume.restrict (Ici 0))
    rw [← restrict_Ioi_eq_restrict_Ici]
    exact exp_neg_integrableOn_Ioi 0 lam.2
  have hv : Integrable (⇑v : Vec d → ℝ) μ := (Lp.memLp v).integrable (by norm_num)
  let G (t : ℝ) (x : Vec d) := v x * (e t * F t x)
  have hM : Measurable (Function.uncurry G) :=
    ((Lp.stronglyMeasurable v).measurable.comp measurable_snd).mul
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        measurable_fst).mul (measurable_killedgraph_time_integral L hL Q f.continuous.measurable))
  have hG : Integrable (Function.uncurry G) (η.prod μ) := by
    apply ((he.mul_const ‖f‖).mul_prod hv.norm).mono' hM.aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    change ‖v p.2 * (e p.1 * F p.1 p.2)‖ ≤ e p.1 * ‖f‖ * ‖v p.2‖
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm _ ‖v p.2‖]
    gcongr
    exact norm_killedgraph_time_integral_le L Q f p.1 p.2
  have hEq (t : ℝ) : inner ℝ v (S.laplaceIntegrand lam g t) = ∫ x, G t x ∂μ := by
    have ht := congrFun (killedgraph_orbit_unique (hS g)
      (killedgraphOperator_isL2PathOrbit L hL hInv Q g)) t.toNNReal
    have hrep := killedgraphOperator_ae_rep L hL hInv Q t.toNNReal g f.continuous.measurable hfg
    rw [L2.inner_def]
    apply integral_congr_ae
    rw [S.laplaceIntegrand_apply, ht]
    filter_upwards [Lp.coeFn_smul (e t) (killedgraphOperator L hL hInv Q t.toNNReal g),
      hrep] with x hx hval
    rw [Real.inner_apply, hx, Pi.smul_apply, smul_eq_mul, hval.2]
    rfl
  rw [killedgraph_resolvent_eq_laplace]
  change (innerSL ℝ v) (∫ t, S.laplaceIntegrand lam g t ∂η) =
    ∫ x, v x * (∫ t, e t * F t x ∂η) ∂μ
  rw [← (innerSL ℝ v).integral_comp_comm (killedgraph_laplace_integrable S lam g)]
  simp_rw [innerSL_apply_apply, hEq]
  rw [integral_integral_swap hG]
  apply integral_congr_ae
  exact ae_of_all _ fun x => integral_const_mul (v x) _

end SpontaneousStochasticity.Killedgraph
