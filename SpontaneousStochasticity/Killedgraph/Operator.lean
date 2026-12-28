module

public import SpontaneousStochasticity.Killedgraph.PathKernel
import MarkovProcess.Kernel.Lp
import MarkovProcess.Killed.Kernel
import Mathlib.MeasureTheory.Function.L2Space

/-! # The subinvariant killed kernels acting on restricted real L² -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open Interfaces.Event Interfaces.Invariance Interfaces.Pathmod
open scoped ENNReal NNReal ProbabilityTheory

variable {d : ℕ}

private local instance killedgraph_twoFact : Fact (1 ≤ (2 : ℝ≥0)) := ⟨by norm_num⟩

/-- The canonical contractive L² operator of the killed endpoint kernel. -/
noncomputable def killedgraphOperator (L : Vec d → PathLaw d) (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d)) (t : ℝ≥0) :
    ScalarL2 (Q : Set (Vec d)) →L[ℝ] ScalarL2 (Q : Set (Vec d)) :=
  kernelLpFinite (volume.restrict (Q : Set (Vec d))) (killedgraphEndpointKernel L hL Q t)
    (killedgraphEndpointKernel_isSubMarkov L hL Q t)
    (killedgraphEndpointKernel_subinvariant L hL hInv Q t) 2

theorem norm_killedgraphOperator_le (L : Vec d → PathLaw d) (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d)) (t : ℝ≥0) :
    ‖killedgraphOperator L hL hInv Q t‖ ≤ 1 :=
  norm_kernelLpFinite_le _ _ _ _ _

private theorem killedgraph_ae_integrable_kernel (L : Vec d → PathLaw d) (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d)) (t : ℝ≥0)
    {f : Vec d → ℝ} (hf : Measurable f) (hMem : MemLp f 2 (volume.restrict (Q : Set (Vec d)))) :
    ∀ᵐ x ∂volume.restrict (Q : Set (Vec d)),
      Integrable f (killedgraphEndpointKernel L hL Q t x) := by
  let : IsFiniteKernel (killedgraphEndpointKernel L hL Q t) :=
    (killedgraphEndpointKernel_isSubMarkov L hL Q t).isFiniteKernel
  have hL2 := hMem.mono_measure (killedgraphEndpointKernel_subinvariant L hL hInv Q t)
  filter_upwards [Measure.ae_integrable_of_integrable_comp
    (hL2.integrable_norm_rpow (by norm_num) (by norm_num))] with x hx
  exact ((integrable_norm_rpow_iff hf.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp hx).integrable (by norm_num)

/-- A measurable representative may be used in the killed path integral. -/
theorem killedgraphOperator_ae_rep (L : Vec d → PathLaw d) (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d)) (t : ℝ≥0)
    (u : ScalarL2 (Q : Set (Vec d))) {f : Vec d → ℝ} (hf : Measurable f)
    (hfu : f =ᵐ[volume.restrict (Q : Set (Vec d))] u) :
    ∀ᵐ x ∂volume.restrict (Q : Set (Vec d)),
      Integrable (fun w : ContinuousPath (Vec d) => f (w t))
        ((L x).toMeasure.restrict {w | (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}) ∧
      killedgraphOperator L hL hInv Q t u x =
        ∫ w in {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w},
          f (w t) ∂(L x).toMeasure := by
  have hrep : killedgraphOperator L hL hInv Q t u =ᵐ[volume.restrict (Q : Set (Vec d))]
      kernelIntegral (killedgraphEndpointKernel L hL Q t) u :=
    coeFn_kernelLpFinite _ _ _ _ 2 u
  have hEq := hrep.trans
    (kernelIntegral_congr_ae (killedgraphEndpointKernel_subinvariant L hL hInv Q t) hfu.symm)
  have he : Measurable (fun w : ContinuousPath (Vec d) => w t) :=
    ContinuousPath.measurable_coordinateProcess t
  filter_upwards [hEq, killedgraph_ae_integrable_kernel L hL hInv Q t hf
    ((Lp.memLp u).ae_eq hfu.symm)] with x heq hi
  rw [killedgraphEndpointKernel_eq_map] at hi
  refine ⟨hi.comp_measurable he, heq.trans ?_⟩
  rw [kernelIntegral, killedgraphEndpointKernel_eq_map, integral_map he.aemeasurable hf.aestronglyMeasurable]

theorem killedgraphOperator_isL2PathOrbit (L : Vec d → PathLaw d) (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d))
    (u : ScalarL2 (Q : Set (Vec d))) :
    IsL2PathOrbit L Q u (fun t => killedgraphOperator L hL hInv Q t u) := by
  intro t
  have hf : Measurable ((Q : Set (Vec d)).indicator (⇑u)) :=
    (Lp.stronglyMeasurable u).measurable.indicator Q.isOpen.measurableSet
  have hfu : (Q : Set (Vec d)).indicator (⇑u) =ᵐ[volume.restrict (Q : Set (Vec d))] ⇑u :=
    (ae_restrict_mem Q.isOpen.measurableSet).mono fun _ hx => indicator_of_mem hx _
  filter_upwards [killedgraphOperator_ae_rep L hL hInv Q t u hf hfu] with x hx
  exact ⟨hx.1, hx.2⟩

/-- Chapman–Kolmogorov on the killed L² carrier. -/
theorem killedgraphOperator_add_cond (h_future : limitMarkovFutureLawStmt)
    (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {A : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hsel : selectedOnEvent hd hg hA L)
    (hcompact : ∀ j : A, Interfaces.Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j))
    (j : A) (hL : Measurable (L j)) (hInv : hasDissipationLebesgueInvariance (L j))
    (Q : Opens (Vec d)) (s t : ℝ≥0) :
    killedgraphOperator (L j) hL hInv Q (s + t) =
      (killedgraphOperator (L j) hL hInv Q s).comp (killedgraphOperator (L j) hL hInv Q t) := by
  let K := killedgraphEndpointKernel (L j) hL Q
  let T := killedgraphOperator (L j) hL hInv Q
  have hK : K (s + t) = (K t).comp (K s) :=
    killedgraphEndpointKernel_add_cond h_future hd hg hA L hsel hcompact j hL Q s t
  ext u : 1
  apply Lp.ext
  have hrep (a : ℝ≥0) (v : ScalarL2 (Q : Set (Vec d))) :
      T a v =ᵐ[volume.restrict (Q : Set (Vec d))] kernelIntegral (K a) v :=
    coeFn_kernelLpFinite _ _ _ _ 2 v
  refine (hrep (s + t) u).trans ?_
  have hcomp : kernelIntegral (K (s + t)) u =ᵐ[volume.restrict (Q : Set (Vec d))]
      kernelIntegral (K s) (kernelIntegral (K t) u) := by
    filter_upwards [killedgraph_ae_integrable_kernel (L j) hL hInv Q (s + t)
      (Lp.stronglyMeasurable u).measurable (Lp.memLp u)] with x hx
    change Integrable (⇑u) (K (s + t) x) at hx
    rw [hK] at hx
    rw [kernelIntegral, hK]
    exact Kernel.integral_comp hx
  exact hcomp.trans ((kernelIntegral_congr_ae
    (killedgraphEndpointKernel_subinvariant (L j) hL hInv Q s) (hrep t u).symm).trans
    (hrep s (T t u)).symm)

end SpontaneousStochasticity.Killedgraph
