module

public import SpontaneousStochasticity.Interfaces.Occupation
public import SpontaneousStochasticity.Interfaces.Markov
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import SpontaneousStochasticity.Markov.DualityCube
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Lebesgue invariance from the opposite killed resolvents -/

public section

namespace SpontaneousStochasticity.Deductions.Polarity

open Homogenization MarkovProcess MeasureTheory Resolvent Set Viscous PathResults
open Interfaces.Gridselect Interfaces.Event Interfaces.Markov Interfaces.Occupation
open scoped BoundedContinuousFunction Distributions NNReal

/-- Killed occupation identification for the two signs transfers the
Dirichlet adjoint pairing to the selected laws and gives Lebesgue invariance. -/
theorem invariant_of_occupation {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {A B : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d γ) (hAB : A ⊆ B)
    (hB : Interfaces.Closed.isClosedCubeEvent hd hg P B)
    (L : A → Family d) (hs : selectedOnEvent hd hg hA L)
    (hOcc : occupationModulusIStmt) (j j' : A)
    (hj' : j'.1 = Algsuperdiff.Frozen.Assumptions.ShellField.negateSequence j.1)
    {K K' : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily (L j) K) (hM' : IsStrongMarkovPathFamily (L j') K')
    (hdual : dualityStmt) :
    selectedLebesgueDuality (L j) (L j') := by
  have hm : markovFamily (L j) :=
    ⟨hM.1, hM.2.2.1, Markov.deterministic_restart_of_isStrongMarkovPathFamily hM⟩
  have hm' : markovFamily (L j') :=
    ⟨hM'.1, hM'.2.2.1, Markov.deterministic_restart_of_isStrongMarkovPathFamily hM'⟩
  have hpair (M n : ℕ+) (f g : 𝓓(triadicCube d M, ℝ)) :
      let Q := triadicCube d M
      (∫ x in (Q : Set (Vec d)), g x * occupation (L j) Q n.val f x) =
        ∫ x in (Q : Set (Vec d)), f x * occupation (L j') Q n.val g x := by
    let Q := triadicCube d M
    let r : ℝ := (3 : ℝ) ^ M.val
    have hr : 0 < r := by dsimp [r]; positivity
    let J : OmegaReg d γ := ⟨j.1, hA j.2⟩
    let J' : OmegaReg d γ := ⟨j'.1, hA j'.2⟩
    have hJ' : J' = Gauge.negateOmegaReg J := Subtype.ext hj'
    let lam : Ioi (0 : ℝ) := ⟨n.val, Nat.cast_pos.mpr n.pos⟩
    let fc : C(Vec d, ℝ) := ⟨f, f.continuous⟩
    let gc : C(Vec d, ℝ) := ⟨g, g.continuous⟩
    have hf (x : Vec d) (hx : x ∉ Q) : fc x = 0 := f.zero_on_compl hx
    have hg' (x : Vec d) (hx : x ∉ Q) : gc x = 0 := g.zero_on_compl hx
    have h0 : (0 : Vec d) ∈ Q := by
      change 0 ∈ openCube 0 r
      rw [SpontaneousStochasticity.Classical.openCube_eq_supBall _ hr]
      exact Metric.mem_ball_self (by positivity)
    obtain ⟨u, hu, _⟩ := hOcc d hd γ hg P B A hA L hs hB hAB j 0 M h0 n.val lam.2 fc hf
    obtain ⟨v, hv, _⟩ := hOcc d hd γ hg P B A hA L hs hB hAB j' 0 M h0 n.val lam.2 gc hg'
    have huniq (s : OmegaReg d γ) (a : openCube (0 : Vec d) r →ᵇ ℝ)
        {w w' : C(Vec d, ℝ)} (hw : isZeroKilledResolvent hd hg s 0 hr lam a w)
        (hw' : isZeroKilledResolvent hd hg s 0 hr lam a w') : w = w' := by
      obtain ⟨hw0, F, hF, hwlim⟩ := hw
      obtain ⟨hw'0, G, hG, hw'lim⟩ := hw'
      have h := Markov.markov_cubeLimit_unique hd hg s 0 hr lam F G
        (hF.trans hG.symm) _ _ hwlim hw'lim
      ext x
      by_cases hx : x ∈ Q
      · exact DFunLike.congr_fun h ⟨x, subset_closure hx⟩
      · rw [hw0 x hx, hw'0 x hx]
    have hux (x : Vec d) (hx : x ∈ Q) : u x = occupation (L j) Q n.val f x := by
      obtain ⟨u', hu', _⟩ := hOcc d hd γ hg P B A hA L hs hB hAB j x M hx n.val lam.2 fc hf
      rw [huniq J _ hu.1 hu'.1]
      exact hu'.2
    have hvx (x : Vec d) (hx : x ∈ Q) : v x = occupation (L j') Q n.val g x := by
      obtain ⟨v', hv', _⟩ := hOcc d hd γ hg P B A hA L hs hB hAB j' x M hx n.val lam.2 gc hg'
      rw [huniq J' _ hv.1 hv'.1]
      exact hv'.2
    obtain ⟨_, F, hF, hFu⟩ := hu.1
    obtain ⟨_, G, hG, hGv⟩ := hv.1
    change Interfaces.Closed.isClosedCubeIterateLimit hd hg J false 0 hr lam F []
      (⟨fun x => u x.1, u.continuous.comp continuous_subtype_val⟩ : C(closure (Q : Set (Vec d)), ℝ))
      at hFu
    change Interfaces.Closed.isClosedCubeIterateLimit hd hg J' false 0 hr lam G []
      (⟨fun x => v x.1, v.continuous.comp continuous_subtype_val⟩ : C(closure (Q : Set (Vec d)), ℝ))
      at hGv
    rw [hJ'] at hGv
    have hAdj := Markov.markov_cubeLimit_pairing hd hg J 0 hr lam F G _ _ hFu hGv
    have hEq {a : C(Vec d, ℝ)} {b : KilledBoundedLoad (Q : Set (Vec d))}
        (hb : b.1 =ᵐ[volume.restrict (Q : Set (Vec d))]
          extendCubeDatum (openCube (0 : Vec d) r) (restrictCubeContinuous 0 r a))
        (w : C(Vec d, ℝ)) (P' : Vec d → ℝ) (hw : ∀ x ∈ Q, w x = P' x) :
        (∫ x in (Q : Set (Vec d)), b.1 x * Pairing.pairingClosedMapExtension
          (⟨fun x => w x.1, w.continuous.comp continuous_subtype_val⟩ :
            C(closure (Q : Set (Vec d)), ℝ)) x) =
          ∫ x in (Q : Set (Vec d)), a x * P' x := by
      apply integral_congr_ae
      filter_upwards [hb, ae_restrict_mem (μ := volume) Q.isOpen.measurableSet] with x hx hxQ
      have hxQ' : x ∈ openCube (0 : Vec d) r := hxQ
      rw [hx, extendCubeDatum_apply, dite_eq_left hxQ', Pairing.pairingClosedMapExtension,
        dite_eq_left (subset_closure hxQ)]
      exact congrArg (fun y : ℝ => a x * y) (hw x hxQ)
    exact (hEq hG u _ hux).symm.trans (hAdj.trans (hEq hF v _ hvx))
  intro t f g hf hg'
  obtain ⟨hI, _, hpair', hInv⟩ := hdual d hd (L j) (L j') hm hm' hpair
    t f g hf hg'
  exact ⟨hI, hpair', hInv⟩

end SpontaneousStochasticity.Deductions.Polarity
