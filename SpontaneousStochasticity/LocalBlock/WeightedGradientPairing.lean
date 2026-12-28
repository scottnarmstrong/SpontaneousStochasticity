module

public import Homogenization.Sobolev.Foundations.CoerciveH1
import Mathlib.MeasureTheory.Function.L2Space

/-! # The cell pairing on Hilbert-vector gradient classes -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open scoped ENNReal InnerProductSpace

private noncomputable def localBlock_weightedClass {d : ℕ} {Q : Set (Vec d)}
    {ψ : Vec d → ℝ} (hψ : MemLp ψ ∞ (volume.restrict Q))
    (f : HilbertVectorL2 Q) : HilbertVectorL2 Q :=
  (hψ.smul (r := 2) (Lp.memLp f)).toLp (fun x => ψ x • f x)

private theorem localBlock_weightedClass_ae {d : ℕ} {Q : Set (Vec d)}
    {ψ : Vec d → ℝ} (hψ : MemLp ψ ∞ (volume.restrict Q)) (f : HilbertVectorL2 Q) :
    localBlock_weightedClass hψ f =ᵐ[volume.restrict Q] fun x => ψ x • f x :=
  MemLp.coeFn_toLp _

/-- Bounded measurable weights act continuously on the Hilbert-vector
gradient classes. -/
noncomputable def localBlock_weightedGradient {d : ℕ} {Q : Set (Vec d)}
    (ψ : Vec d → ℝ) (K : ℝ) (hψ : AEStronglyMeasurable ψ (volume.restrict Q))
    (hK : ∀ᵐ x ∂volume.restrict Q, ‖ψ x‖ ≤ K) :
    HilbertVectorL2 Q →L[ℝ] HilbertVectorL2 Q := by
  let hLp := memLp_top_of_bound hψ K hK
  let S : HilbertVectorL2 Q →ₗ[ℝ] HilbertVectorL2 Q :=
    { toFun := localBlock_weightedClass hLp
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [localBlock_weightedClass_ae hLp (f + g), Lp.coeFn_add f g,
          localBlock_weightedClass_ae hLp f, localBlock_weightedClass_ae hLp g,
          Lp.coeFn_add (localBlock_weightedClass hLp f) (localBlock_weightedClass hLp g)]
          with x h₀ h₁ h₂ h₃ h₄
        rw [h₀, h₁, h₄]
        simp only [Pi.add_apply, h₂, h₃, smul_add]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [localBlock_weightedClass_ae hLp (a • f), Lp.coeFn_smul a f,
          localBlock_weightedClass_ae hLp f, Lp.coeFn_smul a (localBlock_weightedClass hLp f)]
          with x h₀ h₁ h₂ h₃
        rw [RingHom.id_apply, h₀, h₁, h₃]
        simp only [Pi.smul_apply, h₂, smul_comm (ψ x) a] }
  refine S.mkContinuous K fun f => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [localBlock_weightedClass_ae hLp f, hK] with x hx hKx
  change ‖localBlock_weightedClass hLp f x‖ ≤ K * ‖f x‖
  rw [hx, norm_smul]
  exact mul_le_mul_of_nonneg_right hKx (norm_nonneg _)

/-- Pairing the weighted gradient class against a second gradient agrees
with the integral of the pointwise weighted gradient pairing. -/
theorem localBlock_inner_weightedGradient {d : ℕ} {Q : Set (Vec d)}
    (ψ : Vec d → ℝ) (K : ℝ) (hψ : AEStronglyMeasurable ψ (volume.restrict Q))
    (hK : ∀ᵐ x ∂volume.restrict Q, ‖ψ x‖ ≤ K) (u v : H1Function Q) :
    ⟪localBlock_weightedGradient ψ K hψ hK u.gradToHilbertVectorL2,
        v.gradToHilbertVectorL2⟫_ℝ =
      ∫ x in Q, ψ x * vecDot (u.grad x) (v.grad x) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [localBlock_weightedClass_ae (memLp_top_of_bound hψ K hK) u.gradToHilbertVectorL2,
    u.coeFn_gradToHilbertVectorL2, v.coeFn_gradToHilbertVectorL2] with x hx hu hv
  change ⟪localBlock_weightedClass (memLp_top_of_bound hψ K hK) u.gradToHilbertVectorL2 x,
    v.gradToHilbertVectorL2 x⟫_ℝ = _
  rw [hx, hu, hv, real_inner_smul_left, HilbertVec.inner_def]
  rfl

end SpontaneousStochasticity.LocalBlock
