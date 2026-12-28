module

public import SpontaneousStochasticity.Deductions.Current.Statements
import SpontaneousStochasticity.Killedgraph.Dirichlet
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Equality-case tests and their continuous killed-resolvent representatives -/

public section

namespace SpontaneousStochasticity.Deductions.Current

open Filter Homogenization MeasureTheory Resolvent Set TopologicalSpace
open Interfaces.Current Interfaces.Gridselect Interfaces.Oplimit
open scoped Distributions

/-- On the common current event, an equality-case test and its continuous
zero extension are exactly the killed resolvent of the smooth source. -/
theorem potential_tests
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    {Acc : Set (ShellSequence d)} (hcc : Interfaces.Closed.isClosedCubeEvent hd hg P Acc)
    (j : OmegaReg d gamma) (hjcc : j.1 ∈ Acc) (M : ℕ+)
    (hpotential : ∀ (lam : Yaglom.PosReal),
      let H := ScalarL2 (triadicCube d M : Set (Vec d))
      ∀ R : H →L[ℝ] H, Interfaces.Closed.isStrongKilledResolventLimit hg j 0
        ((3 : ℝ) ^ M.val) lam R →
        ∀ u w : H, IsEqualityCasePotential (Q := triadicCube d M) hg j u w ↔
          u = R (lam.1 • u + w))
    (lam : ℝ) (hlam : 0 < lam) (f : 𝓓(triadicCube d M, ℝ)) :
    let Q := triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    let fL2 : H := (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp (⇑f)
    let IsTest := fun u : H => IsEqualityCasePotential hg j u (fL2 - lam • u)
    let Represents := fun (u : H) (v : C(Vec d, ℝ)) =>
      (∀ x ∉ (Q : Set (Vec d)), v x = 0) ∧ ∀ᵐ x ∂volume.restrict (Q : Set (Vec d)), v x = u x
    (∃! u, IsTest u) ∧ (∀ u, IsTest u → ∃ v, Represents u v) ∧
    ∀ v : C(Vec d, ℝ),
      isZeroKilledResolvent hd hg j 0 (pow_pos zero_lt_three M.val) ⟨lam, hlam⟩
        (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) ⟨⇑f, f.continuous⟩) v ↔
      ∃ u, IsTest u ∧ Represents u v := by
  intro Q H fL2 IsTest Represents
  let r := (3 : ℝ) ^ M.val
  let F : C(Vec d, ℝ) := ⟨⇑f, f.continuous⟩
  let lamPos : Ioi (0 : ℝ) := ⟨lam, hlam⟩
  let Resolves (v : C(Vec d, ℝ)) :=
    isZeroKilledResolvent hd hg j 0 (pow_pos zero_lt_three M.val) lamPos
      (Viscous.restrictCubeContinuous 0 r F) v
  obtain ⟨R, _, hR, hrep⟩ :=
    Killedgraph.killedgraph_dirichlet_limit hd hg hcc j hjcc M lamPos
  have heq (u : H) : IsTest u ↔ u = R fL2 := by
    change IsEqualityCasePotential hg j u (fL2 - lam • u) ↔ _
    have h := hpotential lamPos R hR u (fL2 - lam • u)
    change IsEqualityCasePotential hg j u (fL2 - lam • u) ↔
      u = R (lam • u + (fL2 - lam • u)) at h
    simpa only [add_comm (lam • u) (fL2 - lam • u), sub_add_cancel] using h
  have hzero (v : C(Vec d, ℝ)) (hv : Resolves v) : Represents (R fL2) v := by
    refine ⟨hv.1, EventuallyEq.symm (hrep F v f.tsupport_subset hv fL2 ?_)⟩
    exact MemLp.coeFn_toLp _
  obtain ⟨v₀, hv₀⟩ := Killedgraph.killedgraph_dirichlet_test_exists hd hg hcc j hjcc M lamPos F
  refine ⟨⟨R fL2, (heq _).2 rfl, fun u hu => (heq u).1 hu⟩, ?_, ?_⟩
  · intro u hu
    exact ⟨v₀, (heq u).1 hu ▸ hzero v₀ hv₀⟩
  · intro v
    change Resolves v ↔ _
    refine ⟨fun hv => ⟨R fL2, (heq _).2 rfl, hzero v hv⟩, ?_⟩
    rintro ⟨u, hu, hv⟩
    have hu' := (heq u).1 hu
    rw [hu'] at hv
    have hv₀' := hzero v₀ hv₀
    have hAE : (⇑v : Vec d → ℝ) =ᵐ[volume.restrict (Q : Set (Vec d))] ⇑v₀ :=
      Filter.EventuallyEq.trans hv.2 (Filter.EventuallyEq.symm hv₀'.2)
    have hOn : EqOn v v₀ (Q : Set (Vec d)) :=
      Measure.eqOn_open_of_ae_eq hAE Q.isOpen v.continuous.continuousOn v₀.continuous.continuousOn
    have hEq : v = v₀ := by
      ext x
      by_cases hx : x ∈ (Q : Set (Vec d))
      · exact hOn hx
      · exact (hv.1 x hx).trans (hv₀'.1 x hx).symm
    exact hEq.symm ▸ hv₀

end SpontaneousStochasticity.Deductions.Current
