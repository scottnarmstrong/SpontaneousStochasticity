module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Operators
import SpontaneousStochasticity.CurrentResults.Residuals.Coordinates
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Twoform.Coupled

/-! # Solving for the potential and reconstructing the current -/

public section

namespace SpontaneousStochasticity.CurrentResults.Residuals

open DivergenceFormProcess.Form Homogenization TopologicalSpace
open ZeroTraceSobolev Resolvent Twoform Yaglom Smoothrate

variable {d : ℕ} [NeZero d] {γ : ℝ} {Q : Opens (Vec d)}
variable (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
variable (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (lam ν : PosReal)

local notation "U" => (Q : Set (Vec d))
local notation "H" => ScalarL2 U
local notation "V" => HilbertVectorL2 U
local notation "W" => ZeroTraceSobolev U

/-- The solution with a scalar load and an unscaled divergence load. -/
noncomputable def solve : (H × V) →L[ℝ] W :=
  let hc := killed_exists_viscous_ellipticity hQ ν.2 (killed_anchoredStream_skew hg k)
    (killed_anchoredStream_continuous hg k).continuousOn
  killedLoadSolution hQ ν.2 lam.2.le hc.choose_spec

/-- The weak equation characterizes the solution even for nonsmooth vector data. -/
theorem solve_iff (p : H) (g : V) (v : W) :
    v = solve hg k hQ lam ν (p, g) ↔
      ∀ φ : W, lam.1 * inner ℝ (toL2 v) (toL2 φ) +
        coefficientPairing (fun x => ν.1 • (1 : Mat d) + anchoredStream hg k x)
          U (gradient v) (gradient φ) = inner ℝ p (toL2 φ) - inner ℝ g (gradient φ) := by
  let hc := killed_exists_viscous_ellipticity hQ ν.2 (killed_anchoredStream_skew hg k)
    (killed_anchoredStream_continuous hg k).continuousOn
  exact (killedLoadSolution_spec hQ ν.2 lam.2.le hc.choose_spec p g v).symm

/-- The operator taking a residual to the potential of the zero-load trial. -/
noncomputable def residualOperator : V →L[ℝ] H :=
  (toL2.comp (solve hg k hQ lam ν)).comp
    (Real.sqrt ν.1 • ContinuousLinearMap.inr ℝ H V)

theorem residualOperator_apply (b : V) :
    residualOperator hg k hQ lam ν b =
      toL2 (solve hg k hQ lam ν (0, Real.sqrt ν.1 • b)) := by
  simp only [residualOperator, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.inr_apply, Prod.smul_mk, smul_zero]

/-- The divergence-load equation in Lemma 10.4. -/
theorem residualOperator_weak (b : V) :
    ∃ z : W, toL2 z = residualOperator hg k hQ lam ν b ∧
      ∀ φ : W, lam.1 * inner ℝ (toL2 z) (toL2 φ) +
        coefficientPairing (fun x => ν.1 • (1 : Mat d) + anchoredStream hg k x)
          U (gradient z) (gradient φ) = -Real.sqrt ν.1 * inner ℝ b (gradient φ) := by
  refine ⟨_, (residualOperator_apply hg k hQ lam ν b).symm, fun φ => ?_⟩
  rw [(solve_iff hg k hQ lam ν 0 (Real.sqrt ν.1 • b) _).mp rfl φ,
    inner_zero_left, zero_sub, real_inner_smul_left, neg_mul]

/-- The weak equation is precisely the source identity for the reconstructed
current. This equivalence works in both directions. -/
private theorem solve_iff_source (p : H) (b : V) (v : W) :
    v = solve hg k hQ lam ν (p, Real.sqrt ν.1 • b) ↔
      ∀ φ : W, inner ℝ (ν.1 • gradient v +
        twoform_streamMultiplier hg k hQ (gradient v) + Real.sqrt ν.1 • b) (gradient φ) =
          inner ℝ (p - lam.1 • toL2 v) (toL2 φ) := by
  rw [solve_iff]
  apply forall_congr'
  intro φ
  have hc := twoform_coefficient_pairing hg k hQ ν.1 1 (gradient v) (gradient φ)
  simp only [one_smul, one_mul] at hc
  simp only [hc, inner_add_left, inner_sub_left, real_inner_smul_left]
  constructor <;> intro h <;> linarith only [h]

/-- Every trial solves the equation determined by its coordinates. -/
theorem trial_solves (t : DirichletTrial Q) (b : V) (hb : HasResidual hg k ν t b) :
    ofH10Function t.1 = solve hg k hQ lam ν (load lam t, Real.sqrt ν.1 • b) := by
  apply (solve_iff_source hg k hQ lam ν _ _ _).mpr
  intro φ
  obtain ⟨w, rfl⟩ := killed_exists_h10_lift hQ φ
  rw [← (hasResidual_iff hg k hQ ν t b).mp hb, twoform_current_pairing,
    toL2_ofH10Function t.1, load, potential, add_sub_cancel_left]

include hQ in
/-- Arbitrary coordinates give a trial whose current has square-integrable
divergence, with source equal to the load minus the discounted potential. -/
theorem exists_trial (p : H) (b : V) :
    ∃ t : DirichletTrial Q, load lam t = p ∧ HasResidual hg k ν t b := by
  obtain ⟨v, hv⟩ := killed_exists_h10_lift hQ (solve hg k hQ lam ν (p, Real.sqrt ν.1 • b))
  have hs := (solve_iff_source hg k hQ lam ν p b _).mp hv
  let j := twoform_mkCurrent (Q := Q) _ _ hs
  refine ⟨(v, j), ?_, ?_⟩
  · change lam.1 • v.toH1Function.toScalarL2 + (p - lam.1 • toL2 (ofH10Function v)) = p
    rw [toL2_ofH10Function, add_sub_cancel]
  · exact (hasResidual_iff hg k hQ ν (v, j) b).mpr rfl

/-- Superposition on the cube identifies the scalar summand with the
viscous killed resolvent. -/
theorem potential_eq (M : ℕ+) (t : DirichletTrial (triadicCube d M))
    (b : HilbertVectorL2 (triadicCube d M : Set (Vec d))) (hb : HasResidual hg k ν t b) :
    let R : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ] ScalarL2 (triadicCube d M : Set (Vec d)) :=
      smoothrateViscousOperator hg k 0 ((3 : ℝ) ^ M.val) ν lam
    potential t = R (load lam t) +
      residualOperator (Q := triadicCube d M) hg k
        (killed_openCube_domain 0 ((3 : ℝ) ^ M.val)) lam ν b := by
  dsimp only
  let A := triadicCube d M
  let hA : IsOpenBoundedConvexDomain (A : Set (Vec d)) :=
    killed_openCube_domain 0 ((3 : ℝ) ^ M.val)
  let L := solve hg k hA lam ν
  let p := load lam t
  have hscalar : L (p, 0) = killedResolvent hg k 0 ((3 : ℝ) ^ M.val) ν.2 lam.2.le p := by
    apply (killedResolvent_weak_iff hg k 0 ((3 : ℝ) ^ M.val) ν.2 lam.2.le p _).mp
    intro φ
    have hw := (solve_iff hg k hA lam ν p 0 _).mp rfl φ
    rw [inner_zero_left, sub_zero] at hw
    exact hw
  have hv : ofH10Function t.1 = L (p, 0) + L (0, Real.sqrt ν.1 • b) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact trial_solves hg k hA lam ν t b hb
  rw [potential, ← toL2_ofH10Function, hv, map_add, hscalar]
  exact congrArg₂ (· + ·)
    (smoothrateViscousOperator_apply hg k 0 ((3 : ℝ) ^ M.val) ν lam p).symm
    (residualOperator_apply hg k hA lam ν b).symm

end SpontaneousStochasticity.CurrentResults.Residuals
