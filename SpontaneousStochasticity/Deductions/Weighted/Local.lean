module

public import SpontaneousStochasticity.PathResults.Interfaces.Elliptic
import SpontaneousStochasticity.Deductions.Weighted.Boundary
import SpontaneousStochasticity.PathResults.Weighted.Products
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import SpontaneousStochasticity.Resolvent.Killed.Resolvent

/-! # The weighted energy calculation for bounded weak solutions -/

public section

namespace SpontaneousStochasticity.Deductions.Weighted

open Homogenization MeasureTheory Filter Set DivergenceFormProcess.Form Resolvent
open PathResults PathResults.Weighted
open scoped ENNReal

variable {d : ℕ} {Q : Set (Vec d)} {ν lam : ℝ} {k : CoeffField d} {f η : Vec d → ℝ}

theorem transpose_neg_stream (hk : ∀ x, matTranspose (k x) = -k x) (x : Vec d) :
    matTranspose ((-k) x) = -(-k) x := by
  change Matrix.transpose (-k x) = - -k x
  rw [Matrix.transpose_neg, ← matTranspose, hk]

theorem weight_memLp [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hν : 0 < ν) (hlam : 0 < lam) (hk : ∀ x, matTranspose (k x) = -k x)
    (hη : MemLp η ∞ (volume.restrict Q)) {W : Vec d → ℝ}
    (hW : represents Q ν (2 * lam) (-k) η W) :
    MemLp W ∞ (volume.restrict Q) := by
  obtain ⟨_, _, w, hwW, he⟩ := hW
  exact (killedWeak_linf_norm hQ hν (by positivity)
    (Eventually.of_forall (transpose_neg_stream hk)) w he hη).1.ae_eq hwW

private theorem terms_integrable (ν : ℝ) (u : H1Function Q)
    {w : Vec d → ℝ} (hw : MemLp w ∞ (volume.restrict Q))
    (hf : MemScalarL2 Q f) (hη : MemLp η ∞ (volume.restrict Q)) :
    IntegrableOn (fun x => w x * ν * vecNormSq (u.grad x)) Q ∧
    IntegrableOn (fun x => f x * u x * w x) Q ∧ IntegrableOn (fun x => η x * u x ^ 2) Q := by
  have iD := integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 u.grad_memVectorL2
  have iM : IntegrableOn (fun x => η x * (u x * u x)) Q :=
    (u.memL2.integrable_mul u.memL2).mul_of_top_right hη
  refine ⟨iD.mul_of_top_right (hw.mul_const ν), (hf.integrable_mul u.memL2).mul_of_top_left hw, ?_⟩
  simpa only [pow_two] using iM

/-- Lemma 8.6 for a bounded solution. Test the forward equation with the
weighted solution and the adjoint equation with its square. -/
theorem bounded_formula [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hν : 0 < ν) (hlam : 0 < lam) (hk : ∀ x, matTranspose (k x) = -k x)
    (hkc : Continuous k) (hη : MemLp η ∞ (volume.restrict Q))
    (hpos : ∀ᵐ x ∂volume.restrict Q, 0 ≤ η x)
    {W : Vec d → ℝ} (hW : represents Q ν (2 * lam) (-k) η W)
    (hf : MemScalarL2 Q f) (u : H1Function Q)
    (hu : IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) + k x) Q
      (fun x => f x - lam * u x) u)
    (huTop : MemLp (⇑u) ∞ (volume.restrict Q))
    (killed : Bool) (htrace : killed = true → MemH10 Q u.toFun) :
    weightedFormula Q ν W η f u.toFun u.grad killed := by
  obtain ⟨_, _, w, hwW, he⟩ := hW
  have hneg := transpose_neg_stream hk
  have hnegAE := Eventually.of_forall (f := ae (volume.restrict Q)) hneg
  have hc : 0 < 2 * lam := by positivity
  have hw := killedWeak_nonneg hQ hν hc.le hnegAE w he hpos
  have hwTop := (killedWeak_linf_norm hQ hν hc hnegAE w he hη).1
  obtain ⟨t, htv, htg, _⟩ := bounded_h10_mul_h1 hQ w u hwTop huTop
  obtain ⟨s, hsv, hsg⟩ := h1_square hQ u huTop
  have hsTop : MemLp (⇑s) ∞ (volume.restrict Q) := by
    rw [show (⇑s) = s.toFun from rfl, hsv]
    simpa only [pow_two] using (huTop.fun_mul huTop : MemLp (fun x => u x * u x) ∞ _)
  obtain ⟨_, hA⟩ := killed_exists_viscous_ellipticity hQ hν hk hkc.continuousOn
  obtain ⟨_, hB⟩ := killed_exists_viscous_ellipticity hQ hν hneg hkc.neg.continuousOn
  have hFu := memVectorL2_matVecMul_of_isEllipticFieldOn hA u.grad_memVectorL2
  have hFw := memVectorL2_matVecMul_of_isEllipticFieldOn hB w.toH1Function.grad_memVectorL2
  let F := PathResults.Weighted.residual (fun x => ν • (1 : Mat d) + k x) (fun x => f x - lam * u x) u t.toH1Function
  let G := PathResults.Weighted.residual (fun x => ν • (1 : Mat d) + (-k) x) (fun x => η x - (2 * lam) * w x)
    w.toH1Function s
  have iF : IntegrableOn F Q := residual_integrable hu hFu _
  have iG : IntegrableOn G Q := residual_integrable he hFw _
  have hF : (∫ x in Q, F x) = 0 := residual_zero hQ hu hFu _ ⟨t, rfl⟩
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  have hG : (∫ x in Q, G x) ≤ 0 := by
    apply adjoint_nonpos hQ w hw (hη.mono_exponent le_top) hpos he hFw _ s _ hsTop
    · intro x p
      rw [viscous_diag (hneg x)]
      exact mul_nonneg hν.le (vecNormSq_nonneg _)
    · exact Eventually.of_forall fun x => by rw [show s x = s.toFun x from rfl, hsv]; positivity
  obtain ⟨iE, iS, iM⟩ := terms_integrable ν u (hwTop.ae_eq hwW) hf hη
  have heq : (fun x => 2 * F x - G x) =ᵐ[volume.restrict Q]
      (fun x => 2 * (W x * ν * vecNormSq (u.grad x)) - 2 * (f x * u x * W x) +
        η x * u x ^ 2) := by
    filter_upwards [htv, htg, hwW] with x hv hg hWval
    dsimp only [F, G, PathResults.Weighted.residual, Pi.neg_apply]
    rw [hv, hg, hsv, hsg, vecDot_add_right, vecDot_smul_right,
      vecDot_smul_right, vecDot_smul_right, viscous_diag (hk x),
      ← sub_eq_add_neg, ← killedWeak_flux_transpose (hk x)]
    change w x = W x at hWval
    rw [hWval]
    ring
  have hbalance : 2 * (∫ x in Q, W x * ν * vecNormSq (u.grad x)) -
      2 * (∫ x in Q, f x * u x * W x) + (∫ x in Q, η x * u x ^ 2) =
      -(∫ x in Q, G x) := by
    calc
      _ = ∫ x in Q, 2 * (W x * ν * vecNormSq (u.grad x)) - 2 * (f x * u x * W x) +
          η x * u x ^ 2 := by
        have iDiff : IntegrableOn (fun x => 2 * (W x * ν * vecNormSq (u.grad x)) -
            2 * (f x * u x * W x)) Q := (iE.const_mul 2).sub (iS.const_mul 2)
        rw [integral_add iDiff iM, integral_sub (iE.const_mul 2) (iS.const_mul 2),
          integral_const_mul, integral_const_mul]
      _ = ∫ x in Q, 2 * F x - G x := integral_congr_ae heq.symm
      _ = _ := by rw [integral_sub (iF.const_mul 2) iG, integral_const_mul, hF, mul_zero, zero_sub]
  refine ⟨iE, iS, iM, ?_⟩
  cases killed with
  | false =>
    change 2 * (∫ x in Q, f x * u x * W x) - (∫ x in Q, η x * u x ^ 2) ≤
      2 * (∫ x in Q, W x * ν * vecNormSq (u.grad x))
    linarith only [hbalance, hG]
  | true =>
    obtain ⟨v, hv⟩ := htrace rfl
    let C := (eLpNorm (⇑u) ∞ (volume.restrict Q)).toReal
    have hsTrace := memH10_of_growth hQ s v C (by
      filter_upwards [ae_le_eLpNormEssSup (f := ⇑u) (μ := volume.restrict Q)] with x hx
      have hb : |u x| ≤ C := by
        rw [← Real.norm_eq_abs, ← toReal_enorm]
        exact ENNReal.toReal_mono huTop.eLpNorm_ne_top
          (by rwa [eLpNorm_exponent_top huTop.aestronglyMeasurable])
      rw [show s x = s.toFun x from rfl, hsv, abs_of_nonneg (sq_nonneg _),
        show v x = u x from congrFun hv x]
      change u x ^ 2 ≤ _
      rw [← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    have hz : (∫ x in Q, G x) = 0 := residual_zero hQ he hFw s hsTrace
    change 2 * (∫ x in Q, W x * ν * vecNormSq (u.grad x)) =
      2 * (∫ x in Q, f x * u x * W x) - (∫ x in Q, η x * u x ^ 2)
    linarith only [hbalance, hz]

end SpontaneousStochasticity.Deductions.Weighted
