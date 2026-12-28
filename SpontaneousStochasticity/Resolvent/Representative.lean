module

public import SpontaneousStochasticity.Resolvent.Boundary
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Homogenization.Sobolev.Foundations.AxisCube

/-!
# Boundary representatives for discounted scalar data

The discount can be absorbed into the bounded scalar residual on any cube.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The Dirichlet representative of a scalar-loaded weak solution, including
at zero discount, lies in the same closed-cube carrier as in the path-law
characterization. -/
theorem killedWeak_discounted_boundary_rep [NeZero d] (hd : 2 ≤ d) (z : Vec d)
    {r : ℝ} (hr : 0 < r) {nu lam : ℝ} (hnu : 0 < nu) (hlam : 0 ≤ lam)
    {k : CoeffField d} (ha : Measurable (fun x => nu • (1 : Mat d) + k x))
    (hskew : ∀ x, matTranspose (k x) = -k x)
    (hc : ContinuousOn k (closure (openCube z r)))
    {f : Vec d → ℝ} (hf : MemLp f ∞ (volume.restrict (openCube z r)))
    {u : H10Function (openCube z r)}
    (hu : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + k x) (openCube z r)
      (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function) :
    ∃ v : C(closure (openCube z r), ℝ),
      (∀ x : closure (openCube z r), (x : Vec d) ∉ openCube z r → v x = 0) ∧
      (∀ᵐ x ∂volume.restrict (openCube z r),
        ∀ hx : x ∈ closure (openCube z r), u.toH1Function.toFun x = v ⟨x, hx⟩) := by
  have hQ : IsOpenBoundedConvexDomain (openCube z r) := by
    have heq : openCube z r = axisCube (fun i => z i - r / 2) r := by
      unfold openCube axisCube
      congr 1
      funext i
      congr 1
      ring
    rw [heq]
    exact isOpenBoundedConvexDomain_axisCube _ _
  have hg : MemLp (fun x => f x - lam * u.toH1Function.toFun x) ∞
      (volume.restrict (openCube z r)) := by
    rcases hlam.eq_or_lt with hzero | hpos
    · simpa only [← hzero, zero_mul, sub_zero] using hf
    · have h := (killedWeak_linf_norm hQ hnu hpos
        (Filter.Eventually.of_forall hskew) u hu hf).1
      change MemLp (f - lam • u.toH1Function.toFun) ∞ (volume.restrict (openCube z r))
      exact hf.sub (h.const_smul lam)
  have hs : ∀ x, symmPart (nu • (1 : Mat d) + k x) = nu • (1 : Mat d) := by
    intro x
    rw [symmPart_eq_smul_add_transpose]
    change (1 / 2 : ℝ) • (nu • (1 : Mat d) + k x + Matrix.transpose (nu • (1 : Mat d) + k x)) =
      nu • (1 : Mat d)
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, ← matTranspose, hskew]
    have hsum : nu • (1 : Mat d) + k x + (nu • (1 : Mat d) + -k x) =
        nu • (1 : Mat d) + nu • (1 : Mat d) := by abel
    rw [hsum, ← add_smul, smul_smul]
    congr 1
    ring
  have hcont : ContinuousOn (fun x => nu • (1 : Mat d) + k x - nu • (1 : Mat d))
      (closure (openCube z r)) := by
    simpa only [add_comm (nu • (1 : Mat d)), add_sub_cancel_right] using hc
  exact killedWeak_boundary_rep hd z hr hnu ha hs hcont hg hu

end SpontaneousStochasticity.Resolvent
