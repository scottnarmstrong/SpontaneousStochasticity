module

public import SpontaneousStochasticity.Interfaces.Killedgraph
import SpontaneousStochasticity.Closed.StrongL2
import SpontaneousStochasticity.SelectionGrid.CubeLimits
import SpontaneousStochasticity.Twoform.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-! # The Dirichlet limit and its continuous representatives -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MeasureTheory Resolvent Set TopologicalSpace
open Interfaces.Closed Interfaces.Gridselect
open scoped BoundedContinuousFunction Topology

variable {d : ℕ} [NeZero d] {gamma : ℝ}

private theorem killedgraph_closed_one_step (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {Acc : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc)
    (j : OmegaReg d gamma) (hj : j.1 ∈ Acc) (M : ℕ+) (lam : Ioi (0 : ℝ))
    (f : KilledBoundedLoad (triadicCube d M : Set (Vec d)))
    (v : C(closure (triadicCube d M : Set (Vec d)), ℝ))
    (hf : f.1 =ᵐ[volume.restrict (triadicCube d M : Set (Vec d))]
      Pairing.pairingClosedMapExtension v) :
    ∃ u, isClosedCubeIterateLimit hd hg j false 0 (pow_pos zero_lt_three M.val) lam f [] u := by
  have he := hAcc.2.2.2 j hj (M.val : ℤ) (fun _ => 0) 0
  have hz : (fun _ : Fin d => (3 : ℝ) ^ ((M.val : ℤ) - 2) * ((0 : ℤ) : ℝ)) = (0 : Vec d) := by
    funext i
    simp only [Int.cast_zero, mul_zero]
    rfl
  dsimp only at he
  rw [hz] at he
  simp only [zpow_natCast] at he
  obtain ⟨u, hu⟩ := (he lam Fin.elim0 f Fin.elim0 ⟨v, hf⟩ (fun i => nomatch i) false).exists
  rw [List.ofFn_zero] at hu
  exact ⟨u, hu⟩

/-- The closed-cube event supplies the strong Dirichlet limit, its norm bound, and
its continuous representatives for test data supported inside the cube. -/
theorem killedgraph_dirichlet_limit (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {Acc : Set (ShellSequence d)}
    (hAcc : isClosedCubeEvent hd hg P Acc)
    (j : OmegaReg d gamma) (hj : j.1 ∈ Acc) (M : ℕ+) (lam : Ioi (0 : ℝ)) :
    let Q := triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    ∃ R : H →L[ℝ] H, ‖R‖ ≤ (lam : ℝ)⁻¹ ∧
      isStrongKilledResolventLimit hg j 0 ((3 : ℝ) ^ M.val) lam R ∧
      ∀ (f u : C(Vec d, ℝ)), tsupport (⇑f) ⊆ (Q : Set (Vec d)) →
        isZeroKilledResolvent hd hg j 0 (pow_pos zero_lt_three M.val) lam
          (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u →
        ∀ g : H, g =ᵐ[volume.restrict (Q : Set (Vec d))] f →
          R g =ᵐ[volume.restrict (Q : Set (Vec d))] u := by
  intro Q H
  obtain ⟨R, ⟨hnorm, hlim, hrep⟩, _⟩ := SpontaneousStochasticity.Closed.closedCubeStrongL2Stmt_cond
    d hd gamma hg j false M lam (fun f v _ hf => killedgraph_closed_one_step hd hg hAcc j hj M lam f v hf)
  refine ⟨R, hnorm, hlim, ?_⟩
  intro f u hf hu g hg'
  obtain ⟨_, load, hload, hu⟩ := hu
  let v : C(closure (Q : Set (Vec d)), ℝ) := ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩
  have hv (x : closure (Q : Set (Vec d))) (hx : (x : Vec d) ∉ (Q : Set (Vec d))) : v x = 0 :=
    show f x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hf h))
  have hload' : (⇑load.1 : Vec d → ℝ) =ᵐ[volume.restrict (Q : Set (Vec d))] f := by
    refine hload.trans ((ae_restrict_mem Q.isOpen.measurableSet).mono ?_)
    intro x hx
    have hx' : x ∈ openCube 0 ((3 : ℝ) ^ M.val) := hx
    rw [Viscous.extendCubeDatum_apply, dite_eq_left hx']
    rfl
  have hExt (w : C(Vec d, ℝ)) :
      Pairing.pairingClosedMapExtension (⟨fun x => w x,
        w.continuous.comp continuous_subtype_val⟩ : C(closure (Q : Set (Vec d)), ℝ))
        =ᵐ[volume.restrict (Q : Set (Vec d))] w := by
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
    rw [Pairing.pairingClosedMapExtension, dite_eq_left (subset_closure hx)]
    rfl
  have he : load.1 = g := Lp.ext (hload'.trans hg'.symm)
  have heq := (hrep load v _ hv (hload'.trans (hExt f).symm) hu).trans (hExt u)
  rw [he] at heq
  exact heq

/-- The limiting operator is unique in the strong operator topology. -/
theorem killedgraph_dirichlet_unique (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (M : ℕ+) (lam : Ioi (0 : ℝ))
    {R S : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ] ScalarL2 (triadicCube d M : Set (Vec d))}
    (hR : isStrongKilledResolventLimit hg j 0 ((3 : ℝ) ^ M.val) lam R)
    (hS : isStrongKilledResolventLimit hg j 0 ((3 : ℝ) ^ M.val) lam S) : R = S := by
  let := Twoform.twoform_viscosity_neBot
  ext f : 1
  exact tendsto_nhds_unique (X := Lp ℝ 2 (volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ M.val))))
    (hR f) (hS f)

/-- A continuous killed resolvent representative exists for every ambient continuous test. -/
theorem killedgraph_dirichlet_test_exists (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {Acc : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc)
    (j : OmegaReg d gamma) (hj : j.1 ∈ Acc) (M : ℕ+) (lam : Ioi (0 : ℝ))
    (f : C(Vec d, ℝ)) :
    ∃ u, isZeroKilledResolvent hd hg j 0 (pow_pos zero_lt_three M.val) lam
      (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u := by
  let m : ℤ := M.val
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
  have hz : (0 : Vec d) ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) := by
    intro i
    exact ⟨0, by simp⟩
  let v : C(closure Q, ℝ) := ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩
  obtain ⟨u, hu, _⟩ := SelectionGrid.zeroKilledResolventExistsUnique hd hg P Acc hAcc j hj m 0 hz lam v
  refine ⟨u, ?_⟩
  have hr : 0 < (3 : ℝ) ^ m := zpow_pos zero_lt_three _
  have hu' : isZeroKilledResolvent hd hg j 0 hr lam
      (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ m) f) u := by
    convert hu using 2
    ext x
    rfl
  have hside : (3 : ℝ) ^ m = (3 : ℝ) ^ M.val := zpow_natCast _ _
  have htransport (r : ℝ) (hr : 0 < r) (he : r = (3 : ℝ) ^ M.val)
      (h : isZeroKilledResolvent hd hg j 0 hr lam (Viscous.restrictCubeContinuous 0 r f) u) :
      isZeroKilledResolvent hd hg j 0 (pow_pos zero_lt_three M.val) lam
        (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u := by
    subst r
    exact h
  exact htransport _ hr hside hu'

end SpontaneousStochasticity.Killedgraph
