module

public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Homogenization.Sobolev.H1.Algebra.H10Function
import SpontaneousStochasticity.Resolvent.Energy
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import Mathlib.Topology.Order.DenselyOrdered

/-! # Reversal of the killed resolvent and its strong limit -/

public section

namespace SpontaneousStochasticity.Twoform

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent Filter
open ZeroTraceSobolev Interfaces.Closed
open scoped Topology

/-- The positive-viscosity pairing for opposite signs of the same stream. -/
theorem twoform_viscous_adjoint_pairing {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ)) (f g : ScalarL2 (openCube z r)) :
    inner ℝ g (toL2 (killedResolvent hg j z r nu.property lam.property.le f)) =
      inner ℝ (toL2 (killedResolvent hg (killedNegateSample j)
        z r nu.property lam.property.le g)) f := by
  obtain ⟨u, hu, hwu⟩ := killedResolvent_exists_weak_lift hg j z r nu.property lam.property.le f
  obtain ⟨v, hv, hwv⟩ := killedResolvent_exists_weak_lift hg (killedNegateSample j)
    z r nu.property lam.property.le g
  have hwv' : IsScalarForcedWeakSolution
      (fun x => (nu : ℝ) • (1 : Mat d) - anchoredStream hg j x) (openCube z r)
      (fun x => g x - (lam : ℝ) * v.toH1Function.toFun x) v.toH1Function := by
    simpa only [killed_anchoredStream_negate, sub_eq_add_neg] using hwv
  rw [← hu, ← hv, toL2_ofH10Function, toL2_ofH10Function, real_inner_comm f v.toH1Function.toScalarL2]
  exact (killedWeak_adjoint_pairing (Eventually.of_forall (killed_anchoredStream_skew hg j))
    f g u v hwu hwv').symm

/-- The right-limit filter on the positive viscosities is nontrivial. -/
theorem twoform_viscosity_neBot :
    (comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))).NeBot := by
  apply comap_neBot
  intro t ht
  obtain ⟨x, hxt, hx⟩ := Filter.nonempty_of_mem (inter_mem ht self_mem_nhdsWithin)
  exact ⟨⟨x, hx⟩, hxt⟩

/-- Strong limits of the two opposite-sign resolvents are adjoints. -/
theorem twoform_adjoint_of_strong_limits {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (lam : Set.Ioi (0 : ℝ))
    (R S : ScalarL2 (openCube z r) →L[ℝ] ScalarL2 (openCube z r))
    (hR : isStrongKilledResolventLimit hg j z r lam R)
    (hS : isStrongKilledResolventLimit hg (killedNegateSample j) z r lam S) :
    R.adjoint = S := by
  let := twoform_viscosity_neBot
  ext g : 1
  apply ext_inner_right ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact tendsto_nhds_unique
    ((tendsto_const_nhds.inner (hR f)).congr (fun nu =>
      twoform_viscous_adjoint_pairing hg j z r nu lam f g))
    ((hS g).inner tendsto_const_nhds)

end SpontaneousStochasticity.Twoform
