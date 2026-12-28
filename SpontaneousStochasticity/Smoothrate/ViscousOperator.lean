module

public import SpontaneousStochasticity.Interfaces.Smoothrate
import SpontaneousStochasticity.Resolvent.Killed.Operator
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # The positive-viscosity operator on the scalar Hilbert space -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Homogenization MeasureTheory Resolvent Set Filter DivergenceFormProcess.Form
open ZeroTraceSobolev
open scoped Topology

variable {d : ℕ} [NeZero d] {gamma : ℝ}
variable (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
variable (j : OmegaReg d gamma) (z : Vec d) (r : ℝ)
variable (nu lam : Ioi (0 : ℝ))

private theorem existsUnique_smoothrate_viscousOperator :
    ∃! T : ScalarL2 (openCube z r) →L[ℝ] ScalarL2 (openCube z r),
      (∀ f, T f = toL2 (killedResolvent hg j z r nu.property lam.property.le f)) ∧
        ‖T‖ ≤ (lam : ℝ)⁻¹ := by
  let hQ := killed_openCube_domain z r
  have hk := killed_anchoredStream_skew hg j
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hQ nu.property hk
    (killed_anchoredStream_continuous hg j).continuousOn
  let T := killedResolventL2 hQ nu.property lam.property.le hEll
  have hT (f : ScalarL2 (openCube z r)) :
      T f = toL2 (killedResolvent hg j z r nu.property lam.property.le f) := by
    change toL2 (killedResolventLinear hQ nu.property lam.property.le hEll f) = _
    congr 1
    exact (killedResolvent_weak_iff hg j z r nu.property lam.property.le f _).1
      ((killedResolventLinear_weak_iff hQ nu.property lam.property.le hEll f _).2 rfl)
  refine ⟨T, ⟨hT, killedResolventL2_opNorm hQ nu.property lam.property
    (Eventually.of_forall hk) hEll⟩, ?_⟩
  intro S hS
  ext f : 1
  exact (hS.1 f).trans (hT f).symm

/-- The continuous linear map determined by its agreement with the
killed Sobolev-class solution on each load. -/
noncomputable def smoothrateViscousOperator :
    ScalarL2 (openCube z r) →L[ℝ] ScalarL2 (openCube z r) :=
  Classical.choose (existsUnique_smoothrate_viscousOperator hg j z r nu lam)

theorem smoothrateViscousOperator_apply (f : ScalarL2 (openCube z r)) :
    smoothrateViscousOperator hg j z r nu lam f =
      toL2 (killedResolvent hg j z r nu.property lam.property.le f) :=
  (Classical.choose_spec (existsUnique_smoothrate_viscousOperator hg j z r nu lam)).1.1 f

theorem norm_smoothrateViscousOperator_le :
    ‖smoothrateViscousOperator hg j z r nu lam‖ ≤ (lam : ℝ)⁻¹ :=
  (Classical.choose_spec (existsUnique_smoothrate_viscousOperator hg j z r nu lam)).1.2

/-- The positive-viscosity identity from changing the discount in the weak equation. -/
theorem smoothrateViscousOperator_discount (mu : Ioi (0 : ℝ)) :
    let T := smoothrateViscousOperator hg j z r nu lam
    let S := smoothrateViscousOperator hg j z r nu mu
    S = T + ((lam : ℝ) - (mu : ℝ)) • (T * S) := by
  intro T S
  ext f : 1
  let c := (lam : ℝ) - (mu : ℝ)
  let u := killedResolvent hg j z r nu.property mu.property.le f
  have hs : S f = toL2 u := smoothrateViscousOperator_apply hg j z r nu mu f
  have hWeak := (killedResolvent_weak_iff hg j z r nu.property mu.property.le f u).2 rfl
  have hShift := (killedResolvent_weak_iff hg j z r nu.property lam.property.le
    (f + c • S f) u).1 (by
      intro v
      rw [inner_add_left, real_inner_smul_left, hs]
      dsimp only [c]
      linarith only [hWeak v])
  change S f = T f + c • T (S f)
  rw [← map_smul, ← map_add]
  calc
    S f = toL2 u := hs
    _ = toL2 (killedResolvent hg j z r nu.property lam.property.le (f + c • S f)) :=
      congrArg toL2 hShift
    _ = T (f + c • S f) := (smoothrateViscousOperator_apply hg j z r nu lam _).symm

end SpontaneousStochasticity.Smoothrate
