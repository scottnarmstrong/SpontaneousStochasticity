module

public import SpontaneousStochasticity.Interfaces.Markov
import SpontaneousStochasticity.Closed.BoundedIterate
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Twoform.Adjoint
import SpontaneousStochasticity.Pairing.ClosedMapL2

/-! # Adjoint pairing and uniform bounds for the one-step cube limits -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MeasureTheory Pairing Resolvent Set
open DivergenceFormProcess.Form.ZeroTraceSobolev
open Interfaces.Closed
open scoped BoundedContinuousFunction ENNReal RealInnerProductSpace Topology

private theorem markov_iterate_nil_l2_ae {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (lam nu : Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r)) :
    toL2 (killedResolvent hg j z r nu.2 lam.2.le f.1) =ᵐ[volume.restrict (openCube z r)]
      pairingClosedMapExtension (killedIteratedResolventRep hd hg j z hr nu lam f []) := by
  let Q := openCube z r
  have hQ := (killed_openCube_domain z r).isOpen
  have h := (killedIteratedResolventRep_spec hd hg j z hr nu lam f []).2
  filter_upwards [h, ae_restrict_mem (μ := volume) hQ.measurableSet] with x hx hxQ
  rw [pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
  exact hx (subset_closure hxQ)

private theorem markov_cubeLimit_l2 {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r)) (u : C(closure (openCube z r), ℝ))
    (hu : isClosedCubeIterateLimit hd hg j false z hr lam f [] u)
    [CompactSpace (closure (openCube z r))] [IsFiniteMeasure (volume.restrict (openCube z r))] :
    Tendsto (fun nu : Ioi (0 : ℝ) => toL2 (killedResolvent hg j z r nu.2 lam.2.le f.1))
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (pairingClosedMapToL2 (killed_openCube_domain z r).isOpen.measurableSet u)) := by
  let B := pairingClosedMapToL2 (E := ℝ) (killed_openCube_domain z r).isOpen.measurableSet
  refine ((B.continuous.tendsto u).comp hu.1).congr fun nu => ?_
  apply Lp.ext
  exact (coeFn_pairingClosedMapToL2 _ _).trans (markov_iterate_nil_l2_ae hd hg j z hr lam nu f).symm

/-- On a cube, the one-step limits for opposite signs retain the adjoint
pairing of the positive-viscosity Dirichlet resolvents. -/
theorem markov_cubeLimit_pairing {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : Ioi (0 : ℝ))
    (f g : KilledBoundedLoad (openCube z r))
    (u v : C(closure (openCube z r), ℝ))
    (hu : isClosedCubeIterateLimit hd hg j false z hr lam f [] u)
    (hv : isClosedCubeIterateLimit hd hg (Gauge.negateOmegaReg j) false z hr lam g [] v) :
    (∫ x in openCube z r, g.1 x * pairingClosedMapExtension u x) =
      ∫ x in openCube z r, f.1 x * pairingClosedMapExtension v x := by
  let Q := openCube z r
  let hQ := killed_openCube_domain z r
  let : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  let B := pairingClosedMapToL2 (E := ℝ) hQ.isOpen.measurableSet
  let : (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  have hU := markov_cubeLimit_l2 hd hg j z hr lam f u hu
  have hV := markov_cubeLimit_l2 hd hg (Gauge.negateOmegaReg j) z hr lam g v hv
  have hadj : inner ℝ g.1 (B u) = inner ℝ f.1 (B v) :=
    tendsto_nhds_unique
      ((tendsto_const_nhds.inner hU).congr fun nu =>
        (Twoform.twoform_viscous_adjoint_pairing hg j z r nu lam f.1 g.1).trans (real_inner_comm _ _))
      (tendsto_const_nhds.inner hV)
  have he (a : KilledBoundedLoad Q) (w : C(closure Q, ℝ)) :
      inner ℝ a.1 (B w) = ∫ x in Q, a.1 x * pairingClosedMapExtension w x := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coeFn_pairingClosedMapToL2 hQ.isOpen.measurableSet w] with x hx
    rw [Real.inner_apply, hx]
  exact (he g u).symm.trans (hadj.trans (he f v))

private theorem markov_abs_le_on_open {d : ℕ} {Q : Set (Vec d)} (hQ : IsOpen Q)
    (u : C(closure Q, ℝ)) {C : ℝ}
    (h : ∀ᵐ x ∂volume.restrict Q, |pairingClosedMapExtension u x| ≤ C) :
    ∀ x : Q, |u ⟨x.1, subset_closure x.2⟩| ≤ C := by
  intro x
  let f := pairingClosedMapExtension u
  have hf : ContinuousOn f Q := (continuousOn_pairingClosedMapExtension u).mono subset_closure
  have he : f x.1 = u ⟨x.1, subset_closure x.2⟩ := by
    simp only [f, pairingClosedMapExtension, dite_eq_left (subset_closure x.2)]
  rw [← he]
  by_contra! hbad
  let S := Q ∩ {y | C < |f y|}
  have hS : IsOpen S := by
    exact hf.isOpen_inter_preimage hQ (isOpen_lt continuous_const continuous_abs)
  have hzero : (volume : Measure (Vec d)) S = 0 := by
    have hn : (volume.restrict Q : Measure (Vec d)) S = 0 :=
      measure_mono_null (fun _ hy => not_le.mpr hy.2) (ae_iff.mp h)
    rwa [Measure.restrict_apply hS.measurableSet, inter_eq_left.mpr inter_subset_left] at hn
  exact (hS.measure_pos volume ⟨x.1, x.2, hbad⟩).ne' hzero

/-- The positive-discount supremum bound passes to the one-step closed-cube limit. -/
theorem markov_cubeLimit_bound {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r)) (u : C(closure (openCube z r), ℝ))
    (hu : isClosedCubeIterateLimit hd hg j false z hr lam f [] u)
    (D : ℝ) (hD : 0 ≤ D) (hf : ∀ᵐ x ∂volume.restrict (openCube z r), |f.1 x| ≤ D) :
    ∀ x, ‖pairingClosedMapExtension u x‖ ≤ (lam : ℝ)⁻¹ * D := by
  let : (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  let Q := openCube z r
  intro x
  by_cases hx : x ∈ closure Q
  · rw [pairingClosedMapExtension, dite_eq_left hx]
    by_cases hxQ : x ∈ Q
    · have hlim := ((continuous_eval_const ⟨x, hx⟩).tendsto u).comp hu.1
      refine le_of_tendsto hlim.norm (Eventually.of_forall fun nu => ?_)
      rw [Real.norm_eq_abs]
      apply markov_abs_le_on_open (killed_openCube_domain z r).isOpen _ _ ⟨x, hxQ⟩
      filter_upwards [Closed.closed_boundedResolvent_ae_abs_le hg j z r nu lam f hD hf,
        markov_iterate_nil_l2_ae hd hg j z hr lam nu f] with y hy hey
      change |pairingClosedMapExtension
        (killedIteratedResolventRep hd hg j z hr nu lam f []) y| ≤ _
      rwa [← hey]
    · rw [hu.2 ⟨x, hx⟩ hxQ, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr lam.2.le) hD
  · rw [pairingClosedMapExtension, dite_eq_right hx, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr lam.2.le) hD

/-- Two load representatives of the same datum give the same one-step limit. -/
theorem markov_cubeLimit_unique {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : Ioi (0 : ℝ))
    (f g : KilledBoundedLoad (openCube z r)) (hfg : f.1 =ᵐ[volume.restrict (openCube z r)] g.1)
    (u v : C(closure (openCube z r), ℝ))
    (hu : isClosedCubeIterateLimit hd hg j false z hr lam f [] u)
    (hv : isClosedCubeIterateLimit hd hg j false z hr lam g [] v) : u = v := by
  have hload : f = g := Subtype.ext (Lp.ext hfg)
  subst g
  let : (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  exact tendsto_nhds_unique hu.1 hv.1

end SpontaneousStochasticity.Markov
