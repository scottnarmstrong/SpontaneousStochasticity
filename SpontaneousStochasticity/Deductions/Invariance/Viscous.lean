module

public import SpontaneousStochasticity.PathResults.Interfaces.Laws
public import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import SpontaneousStochasticity.Resolvent.Energy
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Viscous.Exist.Representative
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # Adjointness of viscous path transitions -/

public section

namespace SpontaneousStochasticity.Deductions.Invariance

open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory
open PathResults Resolvent Set Viscous ZeroTraceSobolev
open scoped BoundedContinuousFunction Distributions NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The fixed-time restart identity follows from strong Markov restart. -/
theorem markovFamily_of_strong {L : Family d} {K : SubMarkovKernelSemigroup (Vec d)}
    (h : IsStrongMarkovPathFamily L K) : markovFamily L :=
  ⟨h.1, h.2.2.1, Markov.deterministic_restart_of_isStrongMarkovPathFamily h⟩

private theorem occupation_weak {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (L : Family d)
    (hL : IsViscousPathFamily hg j ν L) (M : ℕ+) (a : ℝ) (ha : 0 ≤ a)
    (f : 𝓓(triadicCube d M, ℝ)) :
    let Q := triadicCube d M
    ∃ u : H10Function (Q : Set (Vec d)),
      u.toH1Function.toFun =ᵐ[volume.restrict (Q : Set (Vec d))] occupation L Q a f ∧
      IsScalarForcedWeakSolution (fun x => ν.1 • (1 : Mat d) + anchoredStream hg j x)
        (Q : Set (Vec d)) (fun x => f x - a * u.toH1Function.toFun x) u.toH1Function := by
  classical
  dsimp only
  let r := (3 : ℝ) ^ M.val
  let Q := openCube (0 : Vec d) r
  let F : Q →ᵇ ℝ := restrictCubeContinuous 0 r ⟨f, f.continuous⟩
  have he (x : Vec d) : (if hx : x ∈ Q then F ⟨x, hx⟩ else 0) = f x := by
    by_cases hx : x ∈ Q
    · simp only [dite_eq_left hx]
      rfl
    · rw [dite_eq_right hx]
      exact (image_eq_zero_of_notMem_tsupport (fun h => hx (f.tsupport_subset h))).symm
  obtain ⟨u, v, _, huv, hw, hocc⟩ :=
    (hL.2 0 r (by dsimp [r]; positivity)).2 a ha F
  refine ⟨u, ?_, IsScalarForcedWeakSolution.congr_datum hw ?_⟩
  · filter_upwards [huv, ae_restrict_mem (μ := volume) (triadicCube d M).isOpen.measurableSet]
      with x hx hxQ
    rw [hx (subset_closure hxQ), hocc x hxQ]
    unfold occupation occupationIntegral
    exact integral_congr_ae (ae_of_all _ fun w =>
      integral_congr_ae (ae_of_all _ fun t => congrArg (Real.exp (-a * t) * ·) (he _)))
  · exact ae_of_all _ fun x => congrArg (· - a * u.toH1Function.toFun x) (he x).symm

private theorem centered_occupation_adjoint (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ) (ν : Ioi (0 : ℝ))
    {L R : Family d} (hL : IsViscousPathFamily hg j ν L)
    (hR : IsViscousPathFamily hg (killedNegateSample j) ν R)
    (M : ℕ+) (a : ℝ) (ha : 0 ≤ a) (f g : 𝓓(triadicCube d M, ℝ)) :
    let Q := triadicCube d M
    (∫ x in (Q : Set (Vec d)), g x * occupation L Q a f x) =
      ∫ x in (Q : Set (Vec d)), f x * occupation R Q a g x := by
  dsimp only
  let Q := triadicCube d M
  let μ : Measure (Vec d) := volume.restrict (Q : Set (Vec d))
  let : NeZero d := ⟨by omega⟩
  have hf : MemLp (⇑f) 2 μ := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have hg' : MemLp (⇑g) 2 μ := g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
  obtain ⟨u, hu, huw⟩ := occupation_weak hg j ν L hL M a ha f
  obtain ⟨v, hv, hvw⟩ := occupation_weak hg (killedNegateSample j) ν R hR M a ha g
  simp only [killed_anchoredStream_negate, ← sub_eq_add_neg] at hvw
  have he := killedWeak_adjoint_pairing (ae_of_all _ (killed_anchoredStream_skew hg j))
    (hf.toLp f) (hg'.toLp g) u v
    (IsScalarForcedWeakSolution.congr_datum huw
      (hf.coeFn_toLp.mono fun x hx => congrArg (· - a * u.toH1Function.toFun x) hx))
    (IsScalarForcedWeakSolution.congr_datum hvw
      (hg'.coeFn_toLp.mono fun x hx => congrArg (· - a * v.toH1Function.toFun x) hx))
  rw [L2.inner_def, L2.inner_def] at he
  calc
    _ = ∫ x, inner ℝ (hg'.toLp g x) (u.toH1Function.toScalarL2 x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hg'.coeFn_toLp, u.toH1Function.coeFn_toScalarL2, hu] with x hx hy hz
      rw [Real.inner_apply, hx, hy, hz, mul_comm]
    _ = ∫ x, inner ℝ (hf.toLp f x) (v.toH1Function.toScalarL2 x) ∂μ := he.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, v.toH1Function.coeFn_toScalarL2, hv] with x hx hy hz
      rw [Real.inner_apply, hx, hy, hz, mul_comm]

/-- Lemma 8.4. The compact pairings and integral for the viscous laws follow
from the weak Dirichlet adjoint identity and Lemma 7.6. -/
theorem viscous_compact_duality (hV : viscousLawsStmt) (hD : dualityStmt)
    (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) :
    let L := livePathLawFor hd hg j ν
    let R := livePathLawFor hd hg (killedNegateSample j) ν
    ∀ (t : ℝ≥0) (f g : Vec d →ᵇ ℝ), HasCompactSupport f → HasCompactSupport g →
      let P := fun x => ∫ w, f (w t) ∂(L x).toMeasure
      let T := fun x => ∫ w, g (w t) ∂(R x).toMeasure
      Integrable P ∧ Integrable T ∧
      (∫ x, g x * P x) = (∫ x, f x * T x) ∧ (∫ x, P x) = ∫ x, f x := by
  dsimp only
  obtain ⟨hL, K, hK, _⟩ := (hV.2 d hd γ hg ν).2 j
  obtain ⟨hR, J, hJ, _⟩ := (hV.2 d hd γ hg ν).2 (killedNegateSample j)
  exact hD d hd _ _ (markovFamily_of_strong (K := K) hK) (markovFamily_of_strong (K := J) hJ)
    (fun M n f g => centered_occupation_adjoint hd hg j ν hL hR M n.val (by positivity) f g)

end SpontaneousStochasticity.Deductions.Invariance
