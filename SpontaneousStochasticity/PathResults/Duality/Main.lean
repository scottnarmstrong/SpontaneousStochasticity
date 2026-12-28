module

public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.PathResults.Duality.Exhaustion
import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Homogenization.Ambient.Euclidean
import SpontaneousStochasticity.Reversal.Evaluation
import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
import SpontaneousStochasticity.Shell.Actions
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Section5.Support.SolutionCoefficientContinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma
import SpontaneousStochasticity.Markov.LaplacePairing
import Mathlib.Geometry.Manifold.SmoothApprox

/-! # Duality from occupation functions

For smooth compact tests, exhaustion gives the integer Laplace pairings.
Their uniqueness gives equality at every time. Approximation with fixed
support extends this equality to continuous compact tests, after which
interchanging the endpoints yields invariance.
-/

public section

namespace SpontaneousStochasticity.PathResults.Duality

open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped BoundedContinuousFunction Distributions NNReal Topology

variable {d : ℕ} {L R : Family d}

private theorem smooth_pairing (hL : Measurable L) (hR : Measurable R)
    (hpair : ∀ M n : ℕ+, ∀ f g : 𝓓(triadicCube d M, ℝ),
      let Q := triadicCube d M
      (∫ x in (Q : Set (Vec d)), g x * occupation L Q n.val f x) =
        ∫ x in (Q : Set (Vec d)), f x * occupation R Q n.val g x)
    (t : ℝ≥0) (f g : Vec d →ᵇ ℝ) (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hf' : ContDiff ℝ (⊤ : ℕ∞) f) (hg' : ContDiff ℝ (⊤ : ℕ∞) g) :
    (∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure)) =
      ∫ x, f x * (∫ w, g (w t) ∂(R x).toMeasure) := by
  refine Markov.markov_compact_pairing_of_laplace L R hL hR f g hf hg ?_ t
  intro n
  have hn : 0 < (n.val : ℝ) := Nat.cast_pos.mpr n.pos
  have hl := tendsto_occupation_pairing hL hn f g hg
  have hr := tendsto_occupation_pairing hR hn g f hf
  refine tendsto_nhds_unique (hl.congr' ?_) hr
  filter_upwards [eventually_subset_cube hf, eventually_subset_cube hg] with i hi hj
  exact hpair i.succPNat n ⟨f, hf', hf, hi⟩ ⟨g, hg', hg, hj⟩

private theorem smooth_approx (f : Vec d →ᵇ ℝ) :
    ∃ F : ℕ → Vec d →ᵇ ℝ, (∀ i, ContDiff ℝ (⊤ : ℕ∞) (F i)) ∧
      (∀ i, Function.support (F i) ⊆ Function.support f) ∧
      (∀ i x, ‖F i x‖ ≤ ‖f‖ + 1) ∧ ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (f x)) := by
  let ε (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have he (i : ℕ) : 0 < ε i := by unfold ε; positivity
  choose u hu hdist hs using fun i => f.continuous.exists_contDiff_approx ⊤
    continuous_const (fun _ => he i)
  have hb (i : ℕ) (x : Vec d) : ‖u i x‖ ≤ ‖f‖ + 1 := by
    have hi : ε i ≤ 1 := div_le_self zero_le_one
      (le_add_of_nonneg_left (Nat.cast_nonneg i))
    exact (norm_le_norm_add_const_of_dist_le (hdist i x).le).trans
      (add_le_add (f.norm_coe_le_norm _) hi)
  refine ⟨fun i => BoundedContinuousFunction.ofNormedAddCommGroup (u i)
    (hu i).continuous (‖f‖ + 1) (hb i), hu, hs, hb, fun x => ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun i => (hdist i x).le)

private theorem compact_pairing (hL : Measurable L) (hR : Measurable R) (t : ℝ≥0)
    (hpair : ∀ f g : Vec d →ᵇ ℝ, HasCompactSupport f → HasCompactSupport g →
      ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      (∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure)) =
        ∫ x, f x * (∫ w, g (w t) ∂(R x).toMeasure))
    (f g : Vec d →ᵇ ℝ) (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    (∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure)) =
      ∫ x, f x * (∫ w, g (w t) ∂(R x).toMeasure) := by
  obtain ⟨F, hF, hsF, hbF, htF⟩ := smooth_approx f
  obtain ⟨G, hG, hsG, hbG, htG⟩ := smooth_approx g
  have hl := tendsto_pairing hL (G := fun i => ⇑(G i)) (g := ⇑g) hg.isCompact
    (fun i => (G i).continuous.measurable) (fun i => (hsG i).trans (subset_tsupport _))
    hbG htG (F := fun i w => F i (w t)) (f := fun w => f (w t))
    (fun i => ((F i).continuous.comp (ContinuousPath.continuous_eval t)).measurable)
    (fun i w => hbF i (w t)) (fun w => htF (w t))
  have hr := tendsto_pairing hR (G := fun i => ⇑(F i)) (g := ⇑f) hf.isCompact
    (fun i => (F i).continuous.measurable) (fun i => (hsF i).trans (subset_tsupport _))
    hbF htF (F := fun i w => G i (w t)) (f := fun w => g (w t))
    (fun i => ((G i).continuous.comp (ContinuousPath.continuous_eval t)).measurable)
    (fun i w => hbG i (w t)) (fun w => htG (w t))
  exact tendsto_nhds_unique (hl.congr fun i =>
    hpair (F i) (G i) (hf.mono (hsF i)) (hg.mono (hsG i)) (hF i) (hG i)) hr

end SpontaneousStochasticity.PathResults.Duality
