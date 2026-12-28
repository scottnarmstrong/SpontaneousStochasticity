module

public import SpontaneousStochasticity.Cellpair.Cost
public import Homogenization.Book.Ch02.DoubledResponse
import SpontaneousStochasticity.Cellpair.DoubledDensity
import SpontaneousStochasticity.Cellpair.IntegratedEnergy
import Homogenization.CoarseGraining.SharpBlockBounds.DiagonalSandwich
import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.Sobolev.PotentialSolenoidalL2
import Homogenization.Book.Ch02.Theorems.MatrixPositivity

/-! # The cell-average estimate for a divergence-free current -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory

private theorem cellpair_average_swap_le {d : ℕ} (U : Domain d) (a : CoeffOn U)
    (X Y : DoubledField d)
    (hXp : MemVectorL2 (U : Set (Vec d)) X.potential)
    (hXq : MemVectorL2 (U : Set (Vec d)) X.flux)
    (hYp : MemVectorL2 (U : Set (Vec d)) Y.potential)
    (hYq : MemVectorL2 (U : Set (Vec d)) Y.flux) :
    |Book.Ch02.average U (fun x => blockVecDot (X.eval x) (Y.eval x).swap)| ≤
      Real.sqrt (Book.Ch02.average U (doubledBlockPairingIntegrand U a X X)) *
      Real.sqrt (Book.Ch02.average U (doubledBlockPairingIntegrand U a Y Y)) := by
  let c := (volume (U : Set (Vec d))).toReal⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr ENNReal.toReal_nonneg
  have h := abs_integral_cellpair_swap_le U a X Y hXp hXq hYp hYq
  unfold Book.Ch02.average
  rw [abs_mul, abs_of_nonneg hc, Real.sqrt_mul hc, Real.sqrt_mul hc]
  calc
    _ ≤ c * (Real.sqrt (∫ x in (U : Set (Vec d)), doubledBlockPairingIntegrand U a X X x) *
        Real.sqrt (∫ x in (U : Set (Vec d)), doubledBlockPairingIntegrand U a Y Y x)) :=
      mul_le_mul_of_nonneg_left h hc
    _ = _ := by ring_nf; rw [Real.sq_sqrt hc]; ring

private theorem cellpair_average_vecDot_const {d : ℕ} (U : Domain d)
    {F : Vec d → Vec d} (hF : MemVectorL2 (U : Set (Vec d)) F) (b : Vec d) :
    Book.Ch02.average U (fun x => vecDot (F x) b) = vecDot (averageVec U F) b := by
  unfold Book.Ch02.average averageVec vecDot
  rw [integral_finsetSum Finset.univ (f := fun i x => F x i * b i)
    (fun i _ => ((hF.eval i).integrable (by norm_num)).mul_const (b i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ((volume (U : Set (Vec d))).toReal⁻¹ *
    (∫ x in (U : Set (Vec d)), F x i)) * b i
  rw [integral_mul_const, mul_assoc]

private theorem cellpair_average_swap_pure_current {d : ℕ} (U : Domain d)
    (v : H1Function (U : Set (Vec d))) {j : Vec d → Vec d}
    (hj : MemVectorL2 (U : Set (Vec d)) j) (hj0 : IsSolenoidalOn (U : Set (Vec d)) j)
    (b : Vec d) {Y : DoubledField d} (hY : IsDoubledMuAdmissible U (0, b) Y) :
    Book.Ch02.average U (fun x => blockVecDot (v.grad x, j x) (Y.eval x).swap) =
      vecDot (averageVec U v.grad) b := by
  let D := (U : Set (Vec d))
  let ξ := fun x => Y.flux x - b
  have hξ : MemVectorL2 D ξ := hY.2.1
  obtain ⟨w, hw⟩ := hY.1.2
  have hw' : Y.potential =ᵐ[volumeMeasureOn D] w.toH1Function.grad := by
    simpa only [Prod.fst_zero, sub_zero] using hw
  have hvec (x : Vec d) : Y.flux x = b + ξ x := by dsimp [ξ]; abel
  have hv := v.grad_memVectorL2
  have hb : MemVectorL2 D (fun _ => b) := memLp_const _
  have hdecomp :
      (fun x => blockVecDot (v.grad x, j x) (Y.eval x).swap) =ᵐ[volumeMeasureOn D]
        fun x => (vecDot (v.grad x) b + vecDot (v.grad x) (ξ x)) +
          vecDot (j x) (w.toH1Function.grad x) := by
    filter_upwards [hw'] with x hx
    change vecDot (v.grad x) (Y.flux x) + vecDot (j x) (Y.potential x) = _
    rw [hvec, hx, vecDot_add_right]
  have hξ0 : (∫ x in D, vecDot (v.grad x) (ξ x)) = 0 := by
    simpa only [vecDot_comm (v.grad _) (ξ _)] using hY.2.2 v
  rw [← cellpair_average_vecDot_const U hv b]
  unfold Book.Ch02.average
  rw [integral_congr_ae hdecomp,
    integral_add (f := fun x => vecDot (v.grad x) b + vecDot (v.grad x) (ξ x))
      (g := fun x => vecDot (j x) (w.toH1Function.grad x))
      ((integrableOn_vecDot_of_memVectorL2 hv hb).add (integrableOn_vecDot_of_memVectorL2 hv hξ))
      (integrableOn_vecDot_of_memVectorL2 hj w.toH1Function.grad_memVectorL2),
    integral_add (f := fun x => vecDot (v.grad x) b) (g := fun x => vecDot (v.grad x) (ξ x))
      (integrableOn_vecDot_of_memVectorL2 hv hb) (integrableOn_vecDot_of_memVectorL2 hv hξ),
    hξ0, hj0 w, add_zero, add_zero]

/-- Pure-current minimizers bound each directional mean of the gradient,
without a divergence error when the supplied current is divergence-free. -/
theorem abs_cellpair_gradient_average_le_of_solenoidal {d : ℕ} [NeZero d]
    (U : Domain d) (a : CoeffOn U) (v : H1Function (U : Set (Vec d)))
    {j : Vec d → Vec d} (hj : MemVectorL2 (U : Set (Vec d)) j)
    (hj0 : IsSolenoidalOn (U : Set (Vec d)) j)
    (b : HilbertVec d) (hb : ‖b‖ = 1) :
    let X : DoubledField d := ⟨v.grad, j⟩
    |vecDot (averageVec U v.grad) b.toVec| ≤
      Real.sqrt (matrixNorm (Book.Ch02.sigmaStarInvCoarse U a)) *
        Real.sqrt (Book.Ch02.average U (doubledBlockPairingIntegrand U a X X)) := by
  let X : DoubledField d := ⟨v.grad, j⟩
  let P : BlockVec d := (0, b.toVec)
  obtain ⟨Y, hY, hE, _⟩ := exists_cellpair_minimum_quadratic U a P
  have hp : MemVectorL2 (U : Set (Vec d)) Y.potential := by
    simpa only [P, sub_zero] using hY.1.1
  have hq : MemVectorL2 (U : Set (Vec d)) Y.flux := by
    have hh := hY.2.1.add (memLp_const b.toVec)
    have he : (fun x => Y.flux x - b.toVec) + (fun _ => b.toVec) = Y.flux := by
      funext x
      exact sub_add_cancel _ _
    change MemVectorL2 (U : Set (Vec d))
      ((fun x => Y.flux x - b.toVec) + (fun _ => b.toVec)) at hh
    rwa [he] at hh
  have h := cellpair_average_swap_le U a X Y v.grad_memVectorL2 hj hp hq
  change _ ≤ Real.sqrt _ * Real.sqrt (Book.Ch02.average U (doubledBlockPairingIntegrand U a X X))
  change |Book.Ch02.average U (fun x => blockVecDot (v.grad x, j x) (Y.eval x).swap)| ≤ _ at h
  rw [cellpair_average_swap_pure_current U v hj hj0 b.toVec hY] at h
  change blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U a) P) =
    Book.Ch02.average U (doubledBlockPairingIntegrand U a Y Y) at hE
  rw [← hE, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt ((isGreatest_cellpair_pure_current U a).2 ⟨b, hb, rfl⟩))
    (Real.sqrt_nonneg _))

/-- The squared mean of the gradient is bounded by the cost times the
average unhalved energy when the current is divergence-free. -/
theorem sq_cellpair_gradient_average_le_of_solenoidal {d : ℕ} [NeZero d]
    (U : Domain d) (a : CoeffOn U) (v : H1Function (U : Set (Vec d)))
    {j : Vec d → Vec d} (hj : MemVectorL2 (U : Set (Vec d)) j)
    (hj0 : IsSolenoidalOn (U : Set (Vec d)) j) :
    let X : DoubledField d := ⟨v.grad, j⟩
    ‖HilbertVec.ofVec (averageVec U v.grad)‖ ^ 2 ≤
      matrixNorm (Book.Ch02.sigmaStarInvCoarse U a) *
        Book.Ch02.average U (doubledBlockPairingIntegrand U a X X) := by
  let X : DoubledField d := ⟨v.grad, j⟩
  let z := HilbertVec.ofVec (averageVec U v.grad)
  let c := matrixNorm (Book.Ch02.sigmaStarInvCoarse U a)
  let E := Book.Ch02.average U (doubledBlockPairingIntegrand U a X X)
  change ‖z‖ ^ 2 ≤ c * E
  have hc : 0 ≤ c := norm_nonneg _
  have hE : 0 ≤ E := by
    refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg_of_ae ?_)
    exact a.aeElliptic.mono fun x hx => blockMatrixOfCoeff_quadratic_nonneg hx (X.eval x)
  by_cases hz : z = 0
  · simpa only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using mul_nonneg hc hE
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let b := ‖z‖⁻¹ • z
  have hb : ‖b‖ = 1 := by
    rw [show ‖b‖ = ‖‖z‖⁻¹‖ * ‖z‖ from norm_smul _ _, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have h := abs_cellpair_gradient_average_le_of_solenoidal U a v hj hj0 b hb
  change |vecDot z.toVec (‖z‖⁻¹ • z.toVec)| ≤ Real.sqrt c * Real.sqrt E at h
  rw [vecDot_smul_right, ← HilbertVec.norm_sq_eq_vecDot, pow_two,
    ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul, abs_of_nonneg hn.le] at h
  have hs := pow_le_pow_left₀ (norm_nonneg z) h 2
  rwa [mul_pow, Real.sq_sqrt hc, Real.sq_sqrt hE] at hs

end SpontaneousStochasticity.Cellpair
