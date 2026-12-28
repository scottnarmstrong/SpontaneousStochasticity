module

public import SpontaneousStochasticity.Pairing.TraceEnergy
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderExistence

/-! # The divergence equations under coefficient and solution limits -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder
open Homogenization MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {d : ℕ} {U : Set (Vec d)}

private theorem pairing_weak_test_limit
    {g : ℕ → Vec d → Vec d} {G : Vec d → Vec d}
    (hg : ∀ n, MemVectorL2 U (g n)) (hG : MemVectorL2 U G)
    (ht : Tendsto (fun n => toHilbertVectorL2OfVecField (hg n)) atTop
      (𝓝 (toHilbertVectorL2OfVecField hG))) (w : H10Function U) :
    Tendsto (fun n => ∫ x in U, vecDot (g n x) (w.toH1Function.grad x)) atTop
      (𝓝 (∫ x in U, vecDot (G x) (w.toH1Function.grad x))) := by
  let W := w.toH1Function.gradToHilbertVectorL2
  have ht' := ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := W))
  change Tendsto (fun n => inner ℝ (toHilbertVectorL2OfVecField (hg n)) W) atTop
    (𝓝 (inner ℝ (toHilbertVectorL2OfVecField hG) W)) at ht'
  simpa only [W, H1Function.gradToHilbertVectorL2,
    inner_toHilbertVectorL2OfVecField_eq_integral] using ht'

/-- The limit satisfies the same weak equation when coefficients converge in
operator supremum norm, loads converge in L², and gradients converge weakly. -/
theorem isDivFormWeakSolutionOn_pairing_weakLimit
    {a : ℕ → CoeffField d} {A : CoeffField d} {u : ℕ → H1Function U} {v : H1Function U}
    {g : ℕ → Vec d → Vec d} {G : Vec d → Vec d}
    (hg : ∀ n, MemVectorL2 U (g n)) (hG : MemVectorL2 U G)
    (ht : Tendsto (fun n => toHilbertVectorL2OfVecField (hg n)) atTop
      (𝓝 (toHilbertVectorL2OfVecField hG)))
    {B : ℝ} (ha : ∀ n, AEStronglyMeasurable (a n) (volume.restrict U))
    (hA : AEStronglyMeasurable A (volume.restrict U))
    (hAB : ∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (A x)‖ ≤ B)
    (hAT : ∀ w : H10Function U, MemVectorL2 U (fun x =>
      matVecMul (matTranspose (A x)) (w.toH1Function.grad x)))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ n, 0 ≤ δ n)
    (haA : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (a n x - A x)‖ ≤ δ n)
    (M : ℝ) (hM : ∀ n, ‖(u n).gradToHilbertVectorL2‖ ≤ M)
    (hw : ∀ L : HilbertVectorL2 U →L[ℝ] ℝ,
      Tendsto (fun n => L (u n).gradToHilbertVectorL2) atTop (𝓝 (L v.gradToHilbertVectorL2)))
    (hu : ∀ n, IsDivFormWeakSolutionOn (a n) U (u n) (g n)) :
    IsDivFormWeakSolutionOn A U v G := by
  intro w
  let W := w.toH1Function
  let T := toHilbertVectorL2OfVecField (hAT w)
  let L : HilbertVectorL2 U →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ _ T)
  have he (f : H1Function U) :
      L f.gradToHilbertVectorL2 = ∫ x in U, vecDot (matVecMul (A x) (f.grad x)) (W.grad x) := by
    change inner ℝ T (toHilbertVectorL2OfVecField f.grad_memVectorL2) = _
    rw [real_inner_comm, inner_toHilbertVectorL2OfVecField_eq_integral]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => vecDot_matVecMul_transpose _ _ _
  have hweak := hw L
  simp_rw [he] at hweak
  let E := fun n x => matVecMul (a n x - A x) ((u n).grad x)
  have hE (n : ℕ) : MemVectorL2 U (E n) :=
    memVectorL2_pairing_flux ((ha n).sub hA) (haA n) (u n).grad_memVectorL2
  have herror (n : ℕ) :
      |∫ x in U, vecDot (E n x) (W.grad x)| ≤ δ n * M * ‖W.gradToHilbertVectorL2‖ := by
    have hc := abs_real_inner_le_norm (toHilbertVectorL2OfVecField (hE n))
      (toHilbertVectorL2OfVecField W.grad_memVectorL2)
    rw [inner_toHilbertVectorL2OfVecField_eq_integral] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right
      ((norm_pairing_flux_le (haA n) (u n).grad_memVectorL2 (hE n)).trans
        (mul_le_mul_of_nonneg_left (hM n) (hδ₀ n))) (norm_nonneg _))
  have herror₀ : Tendsto (fun n => ∫ x in U, vecDot (E n x) (W.grad x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun n => δ n * M * ‖W.gradToHilbertVectorL2‖)
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · simpa only [Real.norm_eq_abs] using herror n
    · simpa only [zero_mul] using (hδ.mul tendsto_const_nhds).mul
        (tendsto_const_nhds (x := ‖W.gradToHilbertVectorL2‖))
  have hsplit (n : ℕ) :
      (∫ x in U, vecDot (matVecMul (a n x) ((u n).grad x)) (W.grad x)) =
        (∫ x in U, vecDot (matVecMul (A x) ((u n).grad x)) (W.grad x)) +
          ∫ x in U, vecDot (E n x) (W.grad x) := by
    have h₀ := memVectorL2_pairing_flux hA hAB (u n).grad_memVectorL2
    exact integral_vecDot_add_split h₀ (hE n) (fun x => by
      change matVecMul (a n x) _ = matVecMul (A x) _ + matVecMul (a n x - A x) _
      rw [sub_matVecMul]
      abel) w
  have hl := hweak.add herror₀
  change Tendsto (fun n => (∫ x in U, vecDot (matVecMul (A x) ((u n).grad x)) (W.grad x)) +
    ∫ x in U, vecDot (E n x) (W.grad x)) atTop
    (𝓝 ((∫ x in U, vecDot (matVecMul (A x) (v.grad x)) (W.grad x)) + 0)) at hl
  simp_rw [add_zero, ← hsplit] at hl
  have hr := (pairing_weak_test_limit hg hG ht w).neg
  exact tendsto_nhds_unique hl (hr.congr fun n => (hu n w).symm)

/-- Subtracting solutions at different coefficients has the exact divergence
load consisting of the load difference plus the coefficient difference applied
to the limit gradient. -/
theorem pairing_difference_equation
    {a A : CoeffField d} {u v : H1Function U} {F G : Vec d → Vec d}
    (hu : IsDivFormWeakSolutionOn a U u F) (hv : IsDivFormWeakSolutionOn A U v G)
    (hF : MemVectorL2 U F) (hG : MemVectorL2 U G)
    (hau : MemVectorL2 U (fun x => matVecMul (a x) (u.grad x)))
    (hav : MemVectorL2 U (fun x => matVecMul (a x) (v.grad x)))
    (hAv : MemVectorL2 U (fun x => matVecMul (A x) (v.grad x))) :
    IsDivFormWeakSolutionOn a U (u - v)
      (fun x => F x - G x + matVecMul (a x - A x) (v.grad x)) := by
  intro w
  have h₁ : ∀ x, matVecMul (a x) ((u - v).grad x) =
      matVecMul (a x) (u.grad x) - matVecMul (a x) (v.grad x) := by
    intro x
    rw [H1Function.sub_grad]
    change matVecMul (a x) (u.grad x - v.grad x) = _
    rw [sub_eq_add_neg, matVecMul_add, matVecMul_neg, ← sub_eq_add_neg]
  have h₂ : ∀ x, matVecMul (a x - A x) (v.grad x) =
      matVecMul (a x) (v.grad x) - matVecMul (A x) (v.grad x) :=
    fun x => sub_matVecMul _ _ _
  have hD : MemVectorL2 U (fun x => matVecMul (a x - A x) (v.grad x)) :=
    (hav.sub hAv).ae_eq (Eventually.of_forall fun x => (h₂ x).symm)
  change (∫ x in U, vecDot (matVecMul (a x) ((u - v).grad x)) (w.toH1Function.grad x)) =
    -(∫ x in U, vecDot (F x - G x + matVecMul (a x - A x) (v.grad x)) (w.toH1Function.grad x))
  have hFG : MemVectorL2 U (fun x => F x - G x) := hF.sub hG
  rw [integral_vecDot_sub_split hau hav h₁ w,
    integral_vecDot_add_split hFG hD (fun _ => rfl) w,
    integral_vecDot_sub_split hF hG (fun _ => rfl) w,
    integral_vecDot_sub_split hav hAv h₂ w, hu w, hv w]
  ring

end SpontaneousStochasticity.Pairing
