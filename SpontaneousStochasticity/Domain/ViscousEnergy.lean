module

public import SpontaneousStochasticity.Domain.ViscousCurrent
public import SpontaneousStochasticity.Cellpair.AnchoredCoefficient
import Homogenization.Ambient.CoefficientFieldHilbert
import Mathlib.MeasureTheory.Function.L2Space

/-! # The cell energy budget of a physical viscous current -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Homogenization Homogenization.Book.Ch02 MeasureTheory Set TopologicalSpace

private theorem domain_integrable_vecNormSq {d : ℕ} {G : Set (Vec d)} (w : H1Function G) :
    IntegrableOn (fun x => vecNormSq (w.grad x)) G volume := by
  let F := w.gradToHilbertVectorL2
  have he : (fun x => ‖F x‖ ^ 2) =ᵐ[volume.restrict G] fun x => vecNormSq (w.grad x) := by
    filter_upwards [w.coeFn_gradToHilbertVectorL2] with x hx
    change F x = HilbertVec.ofVec (w.grad x) at hx
    rw [hx, HilbertVec.norm_sq_ofVec]
    rfl
  exact ((Lp.memLp F).norm.integrable_sq).congr he

private theorem domain_integral_grad_sq {d : ℕ} {G : Set (Vec d)} (w : H1Function G) :
    (∫ x in G, vecNormSq (w.grad x)) = ‖w.gradToHilbertVectorL2‖ ^ 2 := by
  let F := w.gradToHilbertVectorL2
  calc
    _ = ∫ x in G, inner ℝ (F x) (F x) := by
      apply integral_congr_ae
      filter_upwards [w.coeFn_gradToHilbertVectorL2] with x hx
      change F x = HilbertVec.ofVec (w.grad x) at hx
      rw [hx, real_inner_self_eq_norm_sq, HilbertVec.norm_sq_ofVec]
      rfl
    _ = inner ℝ F F := (L2.inner_def F F).symm
    _ = _ := real_inner_self_eq_norm_sq _

/-- On any measurable subset of the bounded subdomain, the physical current
has integrable doubled energy, given by twice the restricted viscous
gradient energy. The parent gradient norm bounds it. -/
theorem domain_physical_current_energy {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
    (ν : {v : ℝ // 0 < v}) {G : Set (Vec d)} (W : Domain d)
    (hW : (W : Set (Vec d)) ⊆ G) (w : H1Function G)
    (J : CurrentWithDivergence (⟨W, W.isOpen⟩ : Opens (Vec d)))
    (hJ : ∀ᵐ x ∂volume.restrict (W : Set (Vec d)), J.1.1 x =
      HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg s x) (w.grad x)))
    (N : Set (Vec d)) (hN : N ⊆ (W : Set (Vec d))) :
    let Z : DoubledField d := ⟨w.grad, fun x i => J.1.1 x i⟩
    let E := doubledBlockPairingIntegrand W (Cellpair.anchoredCellCoeff hg s W ν false) Z Z
    IntegrableOn E N volume ∧
    (∫ x in N, E x) = 2 * ν.1 * (∫ x in N, vecNormSq (w.grad x)) ∧
    (∫ x in N, E x) ≤ 2 * ν.1 * ‖w.gradToHilbertVectorL2‖ ^ 2 := by
  intro Z E
  let V := w.restrict W.isOpen hW
  have hμ : volume.restrict N ≤ volume.restrict (W : Set (Vec d)) :=
    Measure.restrict_mono hN le_rfl
  have hν : volume.restrict N ≤ volume.restrict G := Measure.restrict_mono (hN.trans hW) le_rfl
  have h := (domain_physical_current_density hg s ν W V J hJ).filter_mono (ae_mono hμ)
  change E =ᵐ[volume.restrict N] (fun x => 2 * ν.1 * vecNormSq (w.grad x)) at h
  have hgrad : Integrable (fun x => vecNormSq (w.grad x)) (volume.restrict G) :=
    domain_integrable_vecNormSq w
  have hInt : IntegrableOn E N volume :=
    ((Integrable.mono_measure hgrad hν).const_mul _).congr h.symm
  have hEq : (∫ x in N, E x) = 2 * ν.1 * (∫ x in N, vecNormSq (w.grad x)) := by
    rw [integral_congr_ae h, integral_const_mul]
  refine ⟨hInt, hEq, ?_⟩
  rw [hEq, ← domain_integral_grad_sq]
  exact mul_le_mul_of_nonneg_left (integral_mono_measure hν
    (.of_forall fun x => vecNormSq_nonneg (w.grad x)) hgrad) (mul_nonneg (by norm_num) ν.2.le)

end SpontaneousStochasticity.Domain
