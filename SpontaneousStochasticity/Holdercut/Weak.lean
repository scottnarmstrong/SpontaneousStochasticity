module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.Ambient.Euclidean
import Algsuperdiff.Section5.Provider.HomogenizationObservable
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Resolvent.Energy

/-! # The affine weak problem on an open cube -/

public section

namespace SpontaneousStochasticity.Holdercut

open Homogenization MeasureTheory Set
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing

variable {d : ℕ} {Q : Set (Vec d)}

/-- Constant skew matrices have no effect on the divergence-load weak equation. -/
theorem holdercut_weak_sub_skew {a : CoeffField d} {c : Mat d}
    (hc : matTranspose c = -c) {u : H1Function Q} {g : Vec d → Vec d} :
    IsDivFormWeakSolutionOn (fun x => a x - c) Q u g ↔ IsDivFormWeakSolutionOn a Q u g := by
  constructor <;> intro hu v
  · rw [← Algsuperdiff.Section4.Provider.ExcessDecay.integral_vecDot_matVecMul_sub_const_eq_of_skew
      a hc u v]
    exact hu v
  · rw [Algsuperdiff.Section4.Provider.ExcessDecay.integral_vecDot_matVecMul_sub_const_eq_of_skew
      a hc u v]
    exact hu v

/-- Bounded measurable skew data with positive viscosity are elliptic in the
coefficient carrier of the library Dirichlet theorem. -/
theorem holdercut_elliptic (hQ : MeasurableSet Q) {nu B : ℝ} (hnu : 0 < nu)
    {b : CoeffField d} (hb : ∀ i j, Measurable (Q.indicator (fun x => b x i j)))
    (hskew : ∀ x ∈ Q, matTranspose (b x) = -b x)
    (hB : ∀ x ∈ Q, ‖HilbertVec.applyMat (b x)‖ ≤ B) :
    IsEllipticFieldOn nu ((nu ^ 2 + B ^ 2) / nu) Q (fun x => nu • (1 : Mat d) + b x) := by
  classical
  refine ⟨?_, fun x hx => ?_⟩
  · refine (measurable_pi_iff).2 fun i => (measurable_pi_iff).2 fun j => ?_
    have hconst : Measurable (Q.indicator (fun _ : Vec d => (nu • (1 : Mat d)) i j)) :=
      measurable_const.indicator hQ
    have he : (fun x : Vec d => if x ∈ Q then (nu • (1 : Mat d) + b x) i j else 0) =
        Q.indicator (fun _ : Vec d => (nu • (1 : Mat d)) i j) +
          Q.indicator (fun x => b x i j) := by
      funext x
      by_cases hx : x ∈ Q <;> simp [hx]
    rw [he]
    exact hconst.add (hb i j)
  · refine isEllipticMatrix_of_symmPart_eq_of_opNorm_le hnu
      (DivergenceFormProcess.Decay.symmPart_scalar_add_skew rfl (hskew x hx)) ?_
    simpa only [add_sub_cancel_left] using hB x hx

/-- The diagonal of the bilinear form is the viscosity times the squared
Euclidean gradient norm. -/
theorem holdercut_affine_coercivity {b : CoeffField d} (nu : ℝ)
    (hskew : ∀ᵐ x ∂volume.restrict Q, matTranspose (b x) = -b x) (w : H10Function Q) :
    (∫ x in Q, vecDot (matVecMul (nu • (1 : Mat d) + b x) (w.toH1Function.grad x))
      (w.toH1Function.grad x)) = nu * ‖w.toH1Function.gradToHilbertVectorL2‖ ^ 2 :=
  Resolvent.killedWeak_gradient_energy hskew _

private theorem affine_shift {a : CoeffField d} {lam Lam : ℝ}
    (ha : IsEllipticFieldOn lam Lam Q a) {h u : H1Function Q} {w : H10Function Q}
    {g : Vec d → Vec d} (hg : MemVectorL2 Q g) (hu : IsDivFormWeakSolutionOn a Q u g)
    (hw : ∀ x, u.grad x = h.grad x + w.toH1Function.grad x) :
    IsZeroTraceDirichletRhsWeakSolution a Q w (fun x => -g x - matVecMul (a x) (h.grad x)) := by
  intro v
  have hflux (b : H1Function Q) :
      MemVectorL2 Q (fun x => matVecMul (a x) (b.grad x)) :=
    memVectorL2_matVecMul_of_isEllipticFieldOn ha b.grad_memVectorL2
  have hsplit : ∀ x, matVecMul (a x) (w.toH1Function.grad x) =
      matVecMul (a x) (u.grad x) - matVecMul (a x) (h.grad x) := by
    intro x
    rw [hw x, matVecMul_add, add_sub_cancel_left]
  rw [integral_vecDot_sub_split (hflux u) (hflux h) hsplit v, hu v]
  have hneg : MemVectorL2 Q (fun x => -g x) := hg.neg
  have he := integral_vecDot_sub_split hneg (hflux h)
    (H := fun x => -g x - matVecMul (a x) (h.grad x)) (fun _ => rfl) v
  rw [integral_vecDot_neg_split g v] at he
  exact he.symm

/-- Lax–Milgram on the cube, with uniqueness in the Sobolev equivalence
class of both the function and its gradient. -/
theorem holdercut_weak_exists_unique [NeZero d] {y : Vec d} {r : ℝ} (hr : 0 < r)
    {a : CoeffField d} {lam Lam : ℝ} (ha : IsEllipticFieldOn lam Lam (openCube y r) a)
    (h : H1Function (openCube y r)) {g : Vec d → Vec d}
    (hg : MemVectorL2 (openCube y r) g) :
    ∃ u : H1Function (openCube y r), HasZeroTraceDifferenceOn (openCube y r) u h ∧
      IsDivFormWeakSolutionOn a (openCube y r) u g ∧
      ∀ v : H1Function (openCube y r), HasZeroTraceDifferenceOn (openCube y r) v h →
        IsDivFormWeakSolutionOn a (openCube y r) v g →
        u.toFun =ᵐ[volume.restrict (openCube y r)] v.toFun ∧
        u.grad =ᵐ[volume.restrict (openCube y r)] v.grad := by
  let Q := openCube y r
  have hQ := Trace.trace_openCube_domain y r
  have hy : y ∈ Q := by
    intro i _
    exact ⟨by linarith only [hr], by linarith only [hr]⟩
  have hne : Q.Nonempty := ⟨y, hy⟩
  obtain ⟨w, hw⟩ := Algsuperdiff.Section5.Provider.exists_h10_isDivFormWeakSolutionOn_add hQ
    hne ha h hg
  refine ⟨h + w.toH1Function, ⟨w, fun _ => rfl, fun _ => rfl⟩, hw, ?_⟩
  rintro v ⟨z, hzv, hzg⟩ hv
  have hw' := affine_shift ha hg hw (w := w) (h := h) (fun _ => rfl)
  have hz' := affine_shift ha hg hv hzg
  have hval := IsZeroTraceDirichletRhsWeakSolution.toScalarL2_eq_of_isOpenBoundedConvexDomain
    hQ hne hw' hz' ha
  have hgrad := IsZeroTraceDirichletRhsWeakSolution.gradToVectorL2_eq_of_isEllipticFieldOn
    hne hw' hz' ha
  constructor
  · filter_upwards [w.toH1Function.coeFn_toScalarL2, z.toH1Function.coeFn_toScalarL2]
      with x hwx hzx
    rw [hval, hzx] at hwx
    change h.toFun x + w.toH1Function.toFun x = v.toFun x
    rw [hzv x, hwx]
  · filter_upwards [w.toH1Function.coeFn_gradToVectorL2, z.toH1Function.coeFn_gradToVectorL2]
      with x hwx hzx
    rw [hgrad, hzx] at hwx
    change h.grad x + w.toH1Function.grad x = v.grad x
    rw [hzg x, hwx]

end SpontaneousStochasticity.Holdercut
