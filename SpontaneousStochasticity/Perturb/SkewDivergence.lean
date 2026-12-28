module

public import Homogenization.Sobolev.W1p.Definitions
public import Algsuperdiff.Section4.Support.Dirichlet
import SpontaneousStochasticity.Perturb.SkewTest
import Homogenization.Sobolev.Foundations.MeanZero
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.VectorFieldAndApex.WeakEquationHelpers
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderExistence
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra

/-! # Moving a skew matrix field into the divergence load -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Filter Set
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder
open DivergenceFormProcess.Decay
open scoped ENNReal

variable {d : ℕ} {U : Set (Vec d)}

private theorem perturb_matrix_flux_memL2 {a : CoeffField d}
    (ha : ∀ i j, MemLpOn U ∞ (fun x => a x i j)) (w : H1Function U) :
    MemVectorL2 U (fun x => matVecMul (a x) (w.grad x)) := by
  apply MemLp.of_eval
  intro i
  exact memLp_finsetSum Finset.univ fun j _ => (ha i j).fun_mul (w.gradMemL2 j)

private theorem perturb_centered_div_memL2 (H : Fin d → Fin d → W1pFunction U ∞)
    (w : H1Function U) :
    MemVectorL2 U (fun x => w x • (fun j => ∑ i, (H i j).grad x i)) := by
  apply MemLp.of_eval
  intro j
  change MemLp (fun x => w x * ∑ i, (H i j).grad x i) 2 (volume.restrict U)
  rw [show (fun x => w x * ∑ i, (H i j).grad x i) =
    fun x => ∑ i, w x * (H i j).grad x i from funext fun _ => Finset.mul_sum _ _ _]
  exact memLp_finsetSum Finset.univ fun i _ => w.memL2.fun_mul ((H i j).gradMemLp i)

private theorem perturb_skew_divergence_smooth (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    [IsFiniteMeasure (volume.restrict U)] (H : Fin d → Fin d → W1pFunction U ∞)
    (hskew : ∀ᵐ x ∂volume.restrict U, matTranspose (fun i j => H i j x) =
      -(show Mat d from fun i j => H i j x))
    (w : H1Function U) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x in U, vecDot (matVecMul (fun i j => H i j x) (w.grad x)) (euclideanGradient ψ x)) =
      ∫ x in U, vecDot (w x • (fun j => ∑ i, (H i j).grad x i)) (euclideanGradient ψ x) := by
  let e (i j : Fin d) : H1Function U :=
    ⟨(H i j).toFun, (H i j).grad, (H i j).memLp.mono_exponent le_top,
      fun k => ((H i j).gradMemLp k).mono_exponent le_top, (H i j).hasWeakGradient⟩
  let A (i j : Fin d) (x : Vec d) := H i j x * w.grad x i * euclideanCoordDeriv j ψ x
  let B (i j : Fin d) (x : Vec d) :=
    w x * (euclideanCoordDeriv j ψ x * (H i j).grad x i +
      H i j x * euclideanCoordSecondDeriv j i ψ x)
  have hD (j : Fin d) : MemScalarL2 U (euclideanCoordDeriv j ψ) :=
    memScalarL2_coord_of_memVectorL2
      (memVectorL2_euclideanGradient_of_contDiff_hasCompactSupport hψ hc) j
  have hDD (j i : Fin d) : MemScalarL2 U (euclideanCoordSecondDeriv j i ψ) :=
    memScalarL2_coord_of_memVectorL2
      (memVectorL2_euclideanGradient_of_contDiff_hasCompactSupport
        (contDiff_euclideanCoordDeriv hψ j) (hasCompactSupport_euclideanCoordDeriv hc j)) i
  have hA (i j : Fin d) : IntegrableOn (A i j) U := by
    have hW : MemScalarL2 U (fun x => H i j x * w.grad x i) :=
      (H i j).memLp.fun_mul (w.gradMemL2 i)
    exact hW.integrable_mul (hD j)
  have hB (i j : Fin d) : IntegrableOn (B i j) U := by
    have h₁ : MemScalarL2 U (fun x => euclideanCoordDeriv j ψ x * (H i j).grad x i) :=
      (hD j).fun_mul ((H i j).gradMemLp i)
    have h₂ : MemScalarL2 U (fun x => H i j x * euclideanCoordSecondDeriv j i ψ x) :=
      (H i j).memLp.fun_mul (hDD j i)
    exact w.memL2.integrable_mul (h₁.add h₂)
  have hpart (i j : Fin d) : (∫ x in U, A i j x) = -∫ x in U, B i j x :=
    perturb_integral_mul_partial hU hUb w (e i j) i
      (contDiff_euclideanCoordDeriv hψ j) (hasCompactSupport_euclideanCoordDeriv hc j)
      ((tsupport_euclideanCoordDeriv_subset_tsupport j ψ).trans hs)
  have hsum : (∫ x in U, ∑ i, ∑ j, A i j x) = -∫ x in U, ∑ i, ∑ j, B i j x := by
    rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun j _ => hA i j),
      integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun j _ => hB i j),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ (fun j _ => hA i j),
      integral_finsetSum Finset.univ (fun j _ => hB i j), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => hpart i j
  have hleft : (fun x => vecDot (matVecMul (fun i j => H i j x) (w.grad x))
      (euclideanGradient ψ x)) =ᵐ[volume.restrict U] fun x => -(∑ i, ∑ j, A i j x) := by
    filter_upwards [hskew] with x hx
    rw [vecDot_matVecMul_eq_neg_of_skew hx]
    congr 1
    simp only [vecDot, matVecMul, euclideanGradient, Finset.sum_mul, A]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hright : (fun x => ∑ i, ∑ j, B i j x) =ᵐ[volume.restrict U] fun x =>
      vecDot (w x • (fun j => ∑ i, (H i j).grad x i)) (euclideanGradient ψ x) := by
    filter_upwards [hskew] with x hx
    have hz : (∑ i : Fin d, ∑ j : Fin d, H i j x * euclideanCoordSecondDeriv j i ψ x) = 0 :=
      sum_sum_mul_eq_zero_of_skew_of_symm (K := fun i j => H i j x)
        (fun i j => congrFun (congrFun hx i) j)
        (fun i j => congrFun (euclideanCoordSecondDeriv_comm_fun hψ j i) x)
    change (∑ i, ∑ j, w x * (euclideanCoordDeriv j ψ x * (H i j).grad x i +
      H i j x * euclideanCoordSecondDeriv j i ψ x)) = _
    simp_rw [← Finset.mul_sum]
    rw [vecDot_smul_left]
    congr 1
    simp only [Finset.sum_add_distrib, hz, add_zero, vecDot, euclideanGradient, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [integral_congr_ae hleft, integral_neg, hsum, neg_neg, integral_congr_ae hright]

/-- The skew flux and the centered column-divergence load have the same
pairing against every zero-trace test on a bounded open set. -/
theorem perturb_skew_divergence_integral (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (H : Fin d → Fin d → W1pFunction U ∞)
    (hskew : ∀ᵐ x ∂volume.restrict U, matTranspose (fun i j => H i j x) =
      -(show Mat d from fun i j => H i j x))
    (c : ℝ) (w : H1Function U) (φ : H10Function U) :
    (∫ x in U, vecDot (matVecMul (fun i j => H i j x) (w.grad x)) (φ.toH1Function.grad x)) =
      ∫ x in U, (w x - c) * vecDot (fun j => ∑ i, (H i j).grad x i) (φ.toH1Function.grad x) := by
  let : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  let w₀ := w - H1Function.const c
  have he (x : Vec d) : w₀.grad x = w.grad x := by
    change (w - H1Function.const c).grad x = _
    rw [H1Function.sub_grad]
    change w.grad x - (H1Function.const (U := U) c).grad x = _
    rw [H1Function.grad_const, sub_zero]
  have hval (x : Vec d) : w₀ x = w x - c := by
    change (w - H1Function.const c).toFun x = _
    rw [H1Function.sub_toFun]
    rfl
  let F (x : Vec d) := matVecMul (fun i j => H i j x) (w₀.grad x)
  let G (x : Vec d) := w₀ x • (fun j => ∑ i, (H i j).grad x i)
  have hF := perturb_matrix_flux_memL2 (fun i j => (H i j).memLp) w₀
  have hG := perturb_centered_div_memL2 H w₀
  have hw := h10WeakEquationOn_of_contDiff_tests (G := fun x => F x - G x)
    (f := fun _ => 0) hU (hF.sub hG) MemLp.zero' (fun ψ hψ hc hs => by
      have h := perturb_skew_divergence_smooth hU hUb H hskew w₀ hψ hc hs
      have hD := memVectorL2_euclideanGradient_of_contDiff_hasCompactSupport (U := U) hψ hc
      have hsplit (x : Vec d) : vecDot (F x - G x) (euclideanGradient ψ x) =
          vecDot (F x) (euclideanGradient ψ x) - vecDot (G x) (euclideanGradient ψ x) := by
        rw [sub_eq_add_neg, vecDot_add_left, vecDot_neg_left, sub_eq_add_neg]
      simp only [hsplit, zero_mul, integral_zero]
      rw [integral_sub (integrableOn_vecDot_of_memVectorL2 hF hD)
        (integrableOn_vecDot_of_memVectorL2 hG hD), h, sub_self]) φ
  rw [integral_vecDot_sub_split hF hG (fun _ => rfl)] at hw
  simp only [zero_mul, integral_zero, sub_eq_zero] at hw
  simpa only [F, G, he, vecDot_smul_left, hval] using hw

/-- After removing the skew perturbation from the coefficient, the weak
equation has the original load plus the centered column-divergence load. -/
theorem perturb_skew_divergence (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (H : Fin d → Fin d → W1pFunction U ∞)
    (hskew : ∀ᵐ x ∂volume.restrict U, matTranspose (fun i j => H i j x) =
      -(show Mat d from fun i j => H i j x))
    (c : ℝ) (w : H1Function U) (A : CoeffField d) (F : Vec d → Vec d)
    (hA : ∀ i j, MemLpOn U ∞ (fun x => A x i j)) (hF : MemVectorL2 U F) :
    IsDivFormWeakSolutionOn (fun x => A x + (show Mat d from fun i j => H i j x)) U w F ↔
      IsDivFormWeakSolutionOn A U w (fun x => F x + (w x - c) • (fun j => ∑ i, (H i j).grad x i)) := by
  let : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  have hG : MemVectorL2 U (fun x => (w x - c) • (fun j => ∑ i, (H i j).grad x i)) :=
    by
      have he (x : Vec d) : (w - H1Function.const c).toFun x = w x - c := by
        rw [H1Function.sub_toFun]
        rfl
      refine MemLp.ae_eq ?_ (perturb_centered_div_memL2 H (w - H1Function.const c))
      exact Eventually.of_forall fun x => by
        change (w - H1Function.const c).toFun x • (fun j => ∑ i, (H i j).grad x i) = _
        rw [he]
  have hcoef (φ : H10Function U) := integral_vecDot_add_split
    (perturb_matrix_flux_memL2 hA w)
    (perturb_matrix_flux_memL2 (fun i j => (H i j).memLp) w)
    (fun x => add_matVecMul (A x) (fun i j => H i j x) (w.grad x)) φ
  have hload (φ : H10Function U) := integral_vecDot_add_split hF hG (fun _ => rfl) φ
  have hmove (φ : H10Function U) := perturb_skew_divergence_integral hU hUb H hskew c w φ
  constructor <;> intro hw φ
  · have hh := hw φ
    rw [hcoef, hmove φ] at hh
    rw [hload]
    simp only [vecDot_smul_left]
    linarith only [hh]
  · have hh := hw φ
    rw [hload] at hh
    simp only [vecDot_smul_left] at hh
    rw [hcoef, hmove φ]
    linarith only [hh]

end SpontaneousStochasticity.Perturb
