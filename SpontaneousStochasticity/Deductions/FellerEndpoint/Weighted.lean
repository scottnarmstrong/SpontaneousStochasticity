module

public import SpontaneousStochasticity.PathResults.Interfaces.Elliptic
import SpontaneousStochasticity.Deductions.Weighted.Local
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import SpontaneousStochasticity.Resolvent.Energy
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # The energy bound from the reversed resolvent at twice the discount -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open Filter Homogenization MeasureTheory Set PathResults Resolvent DivergenceFormProcess.Form
open scoped ENNReal

variable {d : ℕ} {Q V : Set (Vec d)} {ν : ℝ} {k : CoeffField d}
  {f η W : Vec d → ℝ}

/-- The weighted identity bounds the molecular energy on any interior region where
the nonnegative weight has a positive lower bound. -/
theorem weighted_energy_bound [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hν : 0 < ν) (hk : ∀ x, matTranspose (k x) = -k x)
    (hkc : Continuous k) (hVQ : V ⊆ Q)
    (hη : MemLp η ∞ (volume.restrict Q)) (hηpos : ∀ x, 0 ≤ η x)
    (hW : represents Q ν (2 * 1) (-k) η W)
    (hWpos : ∀ᵐ x ∂volume.restrict Q, 0 ≤ W x)
    (hf : MemScalarL2 Q f) (u : H10Function Q)
    (hu : IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) + k x) Q
      (fun x => f x - 1 * u.toH1Function.toFun x) u.toH1Function)
    (F b : ℝ) (hF : 0 ≤ F)
    (hfF : ∀ᵐ x ∂volume.restrict Q, |f x| ≤ F)
    (huF : ∀ᵐ x ∂volume.restrict Q, |u.toH1Function.toFun x| ≤ F)
    (hWlower : ∀ᵐ x ∂volume.restrict V, b ≤ W x)
    (hWmass : 2 * (∫ x in Q, W x) ≤ ∫ x in Q, η x) :
    2 * b * (∫ x in V, ν * vecNormSq (u.toH1Function.grad x)) ≤
      (∫ x in Q, η x) * F ^ 2 := by
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  have huTop : MemLp (⇑u.toH1Function) ∞ (volume.restrict Q) :=
    memLp_top_of_bound u.toH1Function.memL2.aestronglyMeasurable F huF
  have H := Deductions.Weighted.bounded_formula hQ hν (show (0 : ℝ) < 1 by norm_num) hk hkc hη
    (.of_forall hηpos) hW hf u.toH1Function hu huTop true (fun _ => ⟨u, rfl⟩)
  obtain ⟨iE, iF, iM, hbalance⟩ := H
  simp only [ite_true] at hbalance
  have iW : IntegrableOn W Q := by
    obtain ⟨_, _, w, hwW, hw⟩ := hW
    have hh := w.toH1Function.memL2.integrable (by norm_num)
    exact hh.congr hwW
  have hsource : (∫ x in Q, f x * u.toH1Function.toFun x * W x) ≤
      F ^ 2 * ∫ x in Q, W x := by
    rw [← integral_const_mul]
    apply integral_mono_ae iF (iW.const_mul _)
    filter_upwards [hfF, huF, hWpos] with x hx hy hz
    refine mul_le_mul_of_nonneg_right ?_ hz
    calc
      f x * u.toH1Function.toFun x ≤ |f x * u.toH1Function.toFun x| := le_abs_self _
      _ ≤ F ^ 2 := by rw [abs_mul, pow_two]; exact mul_le_mul hx hy (abs_nonneg _) hF
  have hmass : 0 ≤ ∫ x in Q, η x * u.toH1Function.toFun x ^ 2 :=
    integral_nonneg fun x => mul_nonneg (hηpos x) (sq_nonneg _)
  have he : 2 * (∫ x in Q, W x * ν * vecNormSq (u.toH1Function.grad x)) ≤
      (∫ x in Q, η x) * F ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hWmass (sq_nonneg F)
    nlinarith only [hbalance, hsource, hmass, hh]
  have iV : IntegrableOn (fun x => ν * vecNormSq (u.toH1Function.grad x)) V :=
    ((integrableOn_vecDot_of_memVectorL2 u.toH1Function.grad_memVectorL2
      u.toH1Function.grad_memVectorL2).const_mul ν).mono_measure (Measure.restrict_mono hVQ le_rfl)
  have hl : b * (∫ x in V, ν * vecNormSq (u.toH1Function.grad x)) ≤
      ∫ x in Q, W x * ν * vecNormSq (u.toH1Function.grad x) := by
    rw [← integral_const_mul]
    refine (integral_mono_ae (iV.const_mul b) (iE.mono_set hVQ) ?_).trans ?_
    · filter_upwards [hWlower] with x hx
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hx (mul_nonneg hν.le (vecNormSq_nonneg _))
    · exact setIntegral_mono_set iE (hWpos.mono fun x hx =>
        mul_nonneg (mul_nonneg hx hν.le) (vecNormSq_nonneg _))
        (ae_of_all _ fun x hx => hVQ hx)
  linarith only [he, hl]

/-- Adjointness at discount two bounds the integral of the reversed weight. -/
theorem reversed_weight_mass (hQ : IsOpenBoundedConvexDomain Q)
    (hk : ∀ x, matTranspose (k x) = -k x)
    (η : Vec d → ℝ) (hη : MemLp η 2 (volume.restrict Q)) (hηpos : ∀ x, 0 ≤ η x)
    (p w : H10Function Q)
    (hp : IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) + k x) Q
      (fun x => 1 - 2 * p.toH1Function.toFun x) p.toH1Function)
    (hw : IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) - k x) Q
      (fun x => η x - 2 * w.toH1Function.toFun x) w.toH1Function)
    (hpbound : ∀ᵐ x ∂volume.restrict Q, p.toH1Function.toFun x ≤ 1 / 2)
    (W : Vec d → ℝ) (hW : w.toH1Function.toFun =ᵐ[volume.restrict Q] W) :
    2 * (∫ x in Q, W x) ≤ ∫ x in Q, η x := by
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  have hOne : MemLp (fun _ : Vec d => (1 : ℝ)) 2 (volume.restrict Q) := memLp_const _
  let f := hOne.toLp _
  let g := hη.toLp _
  have hp' : IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) + k x) Q
      (fun x => f x - 2 * p.toH1Function.toFun x) p.toH1Function :=
    hp.congr_datum (hOne.coeFn_toLp.mono fun x hx => congrArg (· - 2 * p.toH1Function.toFun x) hx)
  have hw' : IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) - k x) Q
      (fun x => g x - 2 * w.toH1Function.toFun x) w.toH1Function :=
    hw.congr_datum (hη.coeFn_toLp.mono fun x hx => congrArg (· - 2 * w.toH1Function.toFun x) hx)
  have h := killedWeak_adjoint_pairing (Eventually.of_forall hk) f g p w hp' hw'
  rw [scalarInner_eq_integral, scalarInner_eq_integral] at h
  have hleft : (∫ x in Q, f x * w.toH1Function.toScalarL2 x) = ∫ x in Q, W x := by
    apply integral_congr_ae
    filter_upwards [hOne.coeFn_toLp, w.toH1Function.coeFn_toScalarL2, hW] with x hx hy hz
    change f x = 1 at hx
    rw [hx, hy, hz, one_mul]
  have hright : (∫ x in Q, g x * p.toH1Function.toScalarL2 x) =
      ∫ x in Q, η x * p.toH1Function.toFun x := by
    apply integral_congr_ae
    filter_upwards [hη.coeFn_toLp, p.toH1Function.coeFn_toScalarL2] with x hx hy
    rw [show g x = η x from hx, hy]
  rw [hleft, hright] at h
  have hbound : (∫ x in Q, η x * p.toH1Function.toFun x) ≤ ∫ x in Q, η x * (1/2) := by
    apply integral_mono_ae (hη.integrable_mul p.toH1Function.memL2)
      ((hη.integrable (by norm_num)).mul_const _)
    filter_upwards [hpbound] with x hx
    exact mul_le_mul_of_nonneg_left hx (hηpos x)
  rw [integral_mul_const] at hbound
  linarith only [h, hbound]

end SpontaneousStochasticity.Deductions.FellerEndpoint
