module

public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.Sobolev.H1.Algebra.H10Function
import SpontaneousStochasticity.Cellpair.ProjectionPairing
import SpontaneousStochasticity.Resolvent.Energy

/-! # Stability of the affine-trace gradients under coefficient changes -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support

/-- Two Dirichlet potentials with a common trace have gradient difference
controlled by the flux of the coefficient difference applied to the
reference potential. Only the viscosity enters the coercivity bound. -/
theorem localBlock_dirichletGradient_stability {d : ℕ} {Q : Set (Vec d)}
    {ν B₀ B₁ : ℝ} (hν : 0 < ν)
    (κ : CoeffField d) (hκ : ∀ᵐ x ∂volume.restrict Q, matTranspose (κ x) = -κ x)
    (A₁ : CoeffField d)
    (u₀ u₁ h : H1Function Q)
    (hu₀ : HasZeroTraceDifferenceOn Q u₀ h) (hu₁ : HasZeroTraceDifferenceOn Q u₁ h)
    (ha₀ : IsEllipticFieldOn ν B₀ Q (fun x => ν • (1 : Mat d) + κ x))
    (ha₁ : IsEllipticFieldOn ν B₁ Q A₁)
    (he₀ : IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + κ x) Q u₀ 0)
    (he₁ : IsDivFormWeakSolutionOn A₁ Q u₁ 0) :
    let A₀ : CoeffField d := fun x => ν • (1 : Mat d) + κ x
    let F₀ := fun x => matVecMul (A₀ x) (u₁.grad x)
    let F₁ := fun x => matVecMul (A₁ x) (u₁.grad x)
    let hF₀ := memVectorL2_matVecMul_of_isEllipticFieldOn ha₀ u₁.grad_memVectorL2
    let hF₁ := memVectorL2_matVecMul_of_isEllipticFieldOn ha₁ u₁.grad_memVectorL2
    ν * ‖u₀.gradToHilbertVectorL2 - u₁.gradToHilbertVectorL2‖ ≤
      ‖toHilbertVectorL2OfVecField (f := F₁ - F₀) (hF₁.sub hF₀)‖ := by
  intro A₀ F₀ F₁ hF₀ hF₁
  obtain ⟨w₀, hwv₀, hwg₀⟩ := hu₀
  obtain ⟨w₁, hwv₁, hwg₁⟩ := hu₁
  let w := w₀ - w₁
  have hw : w.toH1Function = u₀ - u₁ := by
    have hu₀ : u₀ = h + w₀.toH1Function := H1Function.ext (funext hwv₀) (funext hwg₀)
    have hu₁ : u₁ = h + w₁.toH1Function := H1Function.ext (funext hwv₁) (funext hwg₁)
    rw [hu₀, hu₁]
    change w₀.toH1Function + (-1 : ℝ) • w₁.toH1Function = _
    rw [neg_one_smul]
    abel
  have hnorm : w.toH1Function.gradToHilbertVectorL2 =
      u₀.gradToHilbertVectorL2 - u₁.gradToHilbertVectorL2 := by
    rw [hw, sub_eq_add_neg, H1Function.gradToHilbertVectorL2_add, ← neg_one_smul ℝ u₁,
      H1Function.gradToHilbertVectorL2_smul, neg_one_smul, ← sub_eq_add_neg]
  have h₀ := he₀ w
  have h₁ := he₁ w
  simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at h₀ h₁
  let F := fun x => matVecMul (A₀ x) (u₀.grad x)
  let J := w.toH1Function.grad
  have hF : MemVectorL2 Q F :=
    memVectorL2_matVecMul_of_isEllipticFieldOn ha₀ u₀.grad_memVectorL2
  have hJ : MemVectorL2 Q J := w.toH1Function.grad_memVectorL2
  have hEq : ν * ‖w.toH1Function.gradToHilbertVectorL2‖ ^ 2 =
      ∫ x in Q, vecDot ((F₁ - F₀) x) (J x) := by
    rw [← Resolvent.killedWeak_gradient_energy hκ w.toH1Function]
    have hi (x : Vec d) : vecDot (matVecMul (A₀ x) (w.toH1Function.grad x)) (J x) =
        vecDot (F x) (J x) - vecDot (F₀ x) (J x) := by
      conv_lhs => arg 1; arg 2; rw [hw, H1Function.sub_grad]
      simp only [sub_eq_add_neg, matVecMul_add, matVecMul_neg, vecDot_add_left, vecDot_neg_left]
      rfl
    change (∫ x in Q, vecDot (matVecMul (A₀ x) (w.toH1Function.grad x)) (J x)) = _
    have hdiff (x : Vec d) : vecDot ((F₁ - F₀) x) (J x) =
        vecDot (F₁ x) (J x) - vecDot (F₀ x) (J x) := by
      simp only [Pi.sub_apply, sub_eq_add_neg, vecDot_add_left, vecDot_neg_left]
    simp_rw [hi, hdiff]
    rw [integral_sub (integrableOn_vecDot_of_memVectorL2 hF hJ)
        (integrableOn_vecDot_of_memVectorL2 hF₀ hJ),
      integral_sub (integrableOn_vecDot_of_memVectorL2 hF₁ hJ)
        (integrableOn_vecDot_of_memVectorL2 hF₀ hJ)]
    change (∫ x in Q, vecDot (F x) (J x)) = 0 at h₀
    change (∫ x in Q, vecDot (F₁ x) (J x)) = 0 at h₁
    rw [h₀, h₁]
  rw [← hnorm]
  let S := ‖w.toH1Function.gradToHilbertVectorL2‖
  by_cases hS : S = 0
  · rw [show ‖w.toH1Function.gradToHilbertVectorL2‖ = 0 from hS, mul_zero]
    exact norm_nonneg _
  have hs : 0 < S := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hS)
  have hc := Cellpair.abs_integral_cellpair_vecDot_le (hF₁.sub hF₀) hJ
  change |∫ x in Q, vecDot ((F₁ - F₀) x) (J x)| ≤ _ * S at hc
  rw [← hEq, abs_of_nonneg (by positivity)] at hc
  refine le_of_mul_le_mul_right ?_ hs
  calc
    _ = ν * S ^ 2 := by change (ν * S) * S = ν * S ^ 2; ring
    _ ≤ _ := hc

end SpontaneousStochasticity.LocalBlock
