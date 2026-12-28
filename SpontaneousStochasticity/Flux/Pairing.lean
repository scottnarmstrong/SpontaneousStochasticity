module

public import SpontaneousStochasticity.Flux.SobolevTest
public import Homogenization.Ambient.Euclidean
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The cutoff flux pairing

The zero-trace test moves the gradient from the potential to the cutoff.
Hölder's inequality bounds the resulting pairing at conjugate exponents.
-/

public section

namespace SpontaneousStochasticity.Flux

open Filter Homogenization MeasureTheory

variable {d : ℕ}

local notation "Q₀" => openCube (0 : Vec d) 1

/-- The signed integration-by-parts identity for a compactly supported cutoff
and a locally square-integrable solenoidal flux. -/
theorem flux_integral_gradient_eq_neg {F : Vec d → Vec d}
    (hF : MemVectorL2 Q₀ F) (hdiv : IsSolenoidalOn Q₀ F)
    (u : H1Function Q₀) {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) (hsub : tsupport χ ⊆ Q₀) :
    (∫ x in Q₀, χ x * vecDot (F x) (u.grad x)) =
      -(∫ x in Q₀, u x * vecDot (F x) (fun i => fderiv ℝ χ x (basisVec i))) := by
  let A (x : Vec d) := χ x * vecDot (F x) (u.grad x)
  let B (x : Vec d) := u x * vecDot (F x) (fun i => fderiv ℝ χ x (basisVec i))
  obtain ⟨v, _, hgrad, hzero⟩ := exists_flux_sobolev_test hF
    (fun ψ hψ hψc hψs => hdiv.test_of_contDiff
      (Trace.trace_openCube_domain (0 : Vec d) 1).isOpen hψ hψc hψs)
    u hχ hc hsub
  have heq : (fun x => vecDot (F x) (v.toH1Function.grad x)) =ᵐ[volumeMeasureOn Q₀] A + B := by
    filter_upwards [hgrad] with x hx
    rw [hx]
    change vecDot (F x) (χ x • u.grad x + u x • (fun i => fderiv ℝ χ x (basisVec i))) = _
    rw [vecDot_add_right, vecDot_smul_right, vecDot_smul_right]
    rfl
  have ha : Integrable A (volumeMeasureOn Q₀) :=
    (integrableOn_vecDot_of_memVectorL2 hF u.grad_memVectorL2).mul_of_top_right
      (hχ.continuous.memLp_top_of_hasCompactSupport hc _)
  have hv := (integrableOn_vecDot_of_memVectorL2 hF v.toH1Function.grad_memVectorL2).congr heq
  have hb : Integrable B (volumeMeasureOn Q₀) := by
    convert hv.sub ha using 1
    ext x
    exact (add_sub_cancel_left (A x) (B x)).symm
  have h : (∫ x, A x ∂volumeMeasureOn Q₀) + (∫ x, B x ∂volumeMeasureOn Q₀) = 0 := by
    rw [← integral_add ha hb]
    change (∫ x, (A + B) x ∂volumeMeasureOn Q₀) = 0
    rw [← integral_congr_ae heq]
    exact hzero
  exact eq_neg_of_add_eq_zero_left h

/-- Hölder's bound on the term in which the derivative falls on the cutoff. -/
theorem abs_flux_cutoff_pairing_le {F : Vec d → Vec d} {u χ : Vec d → ℝ}
    {q p C : ℝ} (hqp : q.HolderConjugate p) (hC : 0 ≤ C)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hgrad : ∀ x, euclideanNorm (fun i => fderiv ℝ χ x (basisVec i)) ≤ C)
    (hF : MemVectorL2 Q₀ F)
    (hFq : MemLp (fun x => euclideanNorm (F x)) (ENNReal.ofReal q) (volumeMeasureOn Q₀))
    (hu : MemLp u (ENNReal.ofReal p) (volumeMeasureOn Q₀)) :
    |∫ x in Q₀, u x * vecDot (F x) (fun i => fderiv ℝ χ x (basisVec i))| ≤
      C * ((∫ x in Q₀, (euclideanNorm (F x)) ^ q) ^ (1 / q) *
        (∫ x in Q₀, |u x| ^ p) ^ (1 / p)) := by
  let B (x : Vec d) := |u x * vecDot (F x) (fun i => fderiv ℝ χ x (basisVec i))|
  let N (x : Vec d) := euclideanNorm (F x) * |u x|
  have hN : Integrable N (volumeMeasureOn Q₀) := by
    let : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
      hqp.ennrealOfReal
    exact hFq.integrable_mul hu.norm
  have hB (x : Vec d) : B x ≤ C * N x := by
    have hcauchy := abs_real_inner_le_norm (HilbertVec.ofVec (F x))
      (HilbertVec.ofVec (fun i => fderiv ℝ χ x (basisVec i)))
    rw [HilbertVec.inner_def, HilbertVec.toVec_ofVec, HilbertVec.toVec_ofVec,
      ← euclideanNorm_eq_norm_ofVec, ← euclideanNorm_eq_norm_ofVec] at hcauchy
    dsimp [B, N]
    rw [abs_mul]
    calc
      |u x| * |vecDot (F x) _| ≤ |u x| * (euclideanNorm (F x) * C) :=
        mul_le_mul_of_nonneg_left (hcauchy.trans
          (mul_le_mul_of_nonneg_left (hgrad x) (euclideanNorm_nonneg _))) (abs_nonneg _)
      _ = _ := by ring
  have hm : AEStronglyMeasurable B (volumeMeasureOn Q₀) := by
    have hm' : AEStronglyMeasurable
        (fun x => vecDot (F x) (fun i => fderiv ℝ χ x (basisVec i))) (volumeMeasureOn Q₀) := by
      unfold vecDot
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
      have hD : Continuous (fun x => fderiv ℝ χ x (basisVec i)) :=
        (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).continuous.comp
          (hχ.continuous_fderiv (by simp))
      exact (memScalarL2_coord_of_memVectorL2 hF i).aestronglyMeasurable.mul
        hD.aestronglyMeasurable
    exact (hu.aestronglyMeasurable.mul hm').norm
  have hBi : Integrable B (volumeMeasureOn Q₀) :=
    (hN.const_mul C).mono' hm (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hB x)
  calc
    _ ≤ ∫ x in Q₀, B x := abs_integral_le_integral_abs
    _ ≤ ∫ x in Q₀, C * N x := integral_mono hBi (hN.const_mul C) hB
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_mul_le_Lp_mul_Lq_of_nonneg hqp
          (Eventually.of_forall fun x => euclideanNorm_nonneg (F x))
          (Eventually.of_forall fun x => abs_nonneg (u x)) hFq hu.norm) hC

end SpontaneousStochasticity.Flux
