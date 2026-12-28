module

public import SpontaneousStochasticity.Viscous.Tests.Basic
public import SpontaneousStochasticity.Viscous.Tests.Cube
public import SpontaneousStochasticity.Resolvent.Killed.Iterated
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # The path-test representation of the closed-cube viscous iterate -/

public section

namespace SpontaneousStochasticity.LimitSelection

open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory Resolvent Set Viscous
open MarkovProcess.Semigroup ZeroTraceSobolev
open scoped BoundedContinuousFunction

variable {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
  (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
  (nu : Ioi (0 : ℝ)) (z : Vec d) {r : ℝ} (hr : 0 < r)

/-- The two representatives of the positive-discount Dirichlet solution agree
when their load functions agree almost everywhere in the cube. -/
theorem selection_killedRep_eq_viscousCubeRep (lam : Ioi (0 : ℝ))
    (load : KilledBoundedLoad (openCube z r)) (f : openCube z r →ᵇ ℝ)
    (hf : load.1 =ᵐ[volume.restrict (openCube z r)] extendCubeDatum (openCube z r) f) :
    killedResolventRep hd hg j z hr nu.property lam.property.le load.1 load.2 =
      (viscousCubeRep hg j nu hd z hr lam lam.property.le
        (extendCubeDatum (openCube z r) f) (measurable_extendCubeDatum z r f)
        (abs_extendCubeDatum_le_norm z r f)).restrict (closure (openCube z r)) := by
  obtain ⟨hb, u, hu, hw⟩ := viscousCubeRep_spec hg j nu hd z hr lam lam.property.le
    (extendCubeDatum (openCube z r) f) (measurable_extendCubeDatum z r f)
    (abs_extendCubeDatum_le_norm z r f)
  rw [funext (viscousAnalyticData_a hg j nu hd)] at hw
  have he := killedResolvent_eq_of_weak_lift hg j z r nu.property lam.property.le load.1 u
    (IsScalarForcedWeakSolution.congr_datum hw
      (hf.mono fun _ hx => congrArg (fun t : ℝ => t - _) hx))
  symm
  apply (killedResolventRep_spec hd hg j z hr nu.property lam.property.le load.1 load.2 _).1
  refine ⟨fun x hx => hb x hx, ?_⟩
  rw [← he, toL2_ofH10Function]
  filter_upwards [hu, u.toH1Function.coeFn_toScalarL2] with x hx hclass _
  exact hclass.trans hx

/-- The nonempty iterate of bounded load classes agrees with the recursively
defined viscous iterate on cube data. -/
theorem selection_killedIterate_eq_viscousCubeIterate
    (lam : Ioi (0 : ℝ)) (load : KilledBoundedLoad (openCube z r))
    (f : openCube z r →ᵇ ℝ)
    (hf : load.1 =ᵐ[volume.restrict (openCube z r)] extendCubeDatum (openCube z r) f)
    (loads : List (Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)))
    (data : List (Ioi (0 : ℝ) × (openCube z r →ᵇ ℝ)))
    (hdata : List.Forall₂ (fun p q => p.1 = q.1 ∧
      p.2.1 =ᵐ[volume.restrict (openCube z r)] extendCubeDatum (openCube z r) q.2) loads data) :
    killedIteratedResolventRep hd hg j z hr nu lam load loads =
      (viscousCubeIterate hd hg j nu z hr ((lam, f) :: data)).restrict
        (closure (openCube z r)) := by
  induction hdata generalizing lam load f with
  | nil =>
    have hOne : restrictCubeContinuous z r (ContinuousMap.const (Vec d) (1 : ℝ)) = 1 := by
      ext x
      rfl
    simp only [killedIteratedResolventRep, killedIteratedLoad, viscousCubeIterate, hOne, mul_one]
    exact selection_killedRep_eq_viscousCubeRep hd hg j nu z hr lam load f hf
  | @cons p q ps qs hp htail ih =>
    obtain ⟨a, g⟩ := p
    obtain ⟨b, g'⟩ := q
    obtain ⟨hab, hg'⟩ := hp
    change a = b at hab
    subst b
    let V := viscousCubeIterate hd hg j nu z hr ((a, g') :: qs)
    let G := killedBoundedResolvent hg j z r nu a (killedIteratedLoad hg j z r nu g ps)
    have hV := ih a g g' hg'
    have hG := (killedIteratedResolventRep_spec hd hg j z hr nu a g ps).2
    rw [hV] at hG
    have hload : (killedLoadProduct load G).1 =ᵐ[volume.restrict (openCube z r)]
        extendCubeDatum (openCube z r) (f * restrictCubeContinuous z r V) := by
      filter_upwards [hf, hG, killedLoadMultiplier_ae load G.1,
        ae_restrict_mem (μ := volume) (killed_openCube_domain z r).isOpen.measurableSet]
        with x hx hGx hmul hxQ
      change killedLoadMultiplier load G.1 x = _
      have hGval : G.1 x = V x := hGx (subset_closure hxQ)
      rw [hmul, hx, hGval]
      simp only [extendCubeDatum_apply, dite_eq_left hxQ, BoundedContinuousFunction.mul_apply,
        restrictCubeContinuous, BoundedContinuousFunction.compContinuous_apply,
        ContinuousMap.coe_mk]
      rfl
    exact selection_killedRep_eq_viscousCubeRep hd hg j nu z hr lam _ _ hload

private theorem selection_forall₂_ofFn {α β : Type*} {R : α → β → Prop} {n : ℕ}
    (f : Fin n → α) (g : Fin n → β) (h : ∀ i, R (f i) (g i)) :
    List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.Forall₂.nil]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih _ _ (fun i => h i.succ))

end SpontaneousStochasticity.LimitSelection
