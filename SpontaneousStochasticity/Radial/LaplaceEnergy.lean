module

public import Algsuperdiff.Section4.Support.Dirichlet
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Ambient.ScalarMatrix
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderPoincare
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.FiniteLpBelowTwo
import Homogenization.PDE.DirichletRHS

/-! # Energy and Poincaré bounds for the forced zero-trace Laplace part -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.CubeCalderonZygmund MeasureTheory
open Algsuperdiff.Section4.Support
open scoped ENNReal BigOperators

/-- The zero-trace constant-coefficient energy estimate uses the load after
subtracting any constant vector, in particular its cube average. -/
theorem radial_laplace_zero_trace_gradient_le {d : ℕ} {Q : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn Q)] {σ : ℝ} (hσ : 0 < σ)
    (u : H10Function Q) {g : Vec d → Vec d} (hg : MemVectorL2 Q g)
    (hu : IsDivFormWeakSolutionOn (fun _ => scalarMatrix σ) Q u.toH1Function g) (c : Vec d) :
    eLpNorm (fun x => HilbertVec.ofVec (u.toH1Function.grad x)) 2 (volumeMeasureOn Q) ≤
      (ENNReal.ofReal σ)⁻¹ * eLpNorm (fun x => HilbertVec.ofVec (g x - c)) 2 (volumeMeasureOn Q) := by
  let F := u.toH1Function.grad
  let G := fun x => g x - c
  have hF := memHilbertVectorL2_hilbertifyVecField u.toH1Function.grad_memVectorL2
  have hG := memHilbertVectorL2_hilbertifyVecField (hg.sub (memLp_const c))
  change MemLp (fun x => HilbertVec.ofVec (F x)) 2 (volumeMeasureOn Q) at hF
  change MemLp (fun x => HilbertVec.ofVec (G x)) 2 (volumeMeasureOn Q) at hG
  let L := eLpNorm (fun x => HilbertVec.ofVec (F x)) 2 (volumeMeasureOn Q)
  let M := eLpNorm (fun x => HilbertVec.ofVec (G x)) 2 (volumeMeasureOn Q)
  have he : σ * (∫ x in Q, vecDot (F x) (F x)) = -(∫ x in Q, vecDot (G x) (F x)) := by
    have h := hu u
    change (∫ x in Q, vecDot (matVecMul (scalarMatrix σ) (F x)) (F x)) =
      -(∫ x in Q, vecDot (g x) (F x)) at h
    simp_rw [matVecMul_scalarMatrix, vecDot_smul_left] at h
    rw [integral_const_mul, ← integral_vecDot_sub_const_zeroTraceGrad_eq hg u c] at h
    exact h
  have hs : L.toReal ^ 2 = ∫ x in Q, vecDot (F x) (F x) := by
    have h := toReal_eLpNorm_two_sq_eq_integral_sq hF.norm
    rw [eLpNorm_norm _ hF.aestronglyMeasurable] at h
    simpa only [L, volumeMeasureOn, ← euclideanNorm_eq_norm_ofVec, euclideanNorm_sq, vecNormSq] using h
  have hh : |∫ x in Q, vecDot (G x) (F x)| ≤ M.toReal * L.toReal :=
    CubeCalderonZygmund.INTERNAL.abs_integral_vecDot_le_eLpNorm_toReal_mul hG hF
  have hreal : L.toReal ≤ σ⁻¹ * M.toReal := by
    by_cases hz : L.toReal = 0
    · rw [hz]; positivity
    have hp : 0 < L.toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (fun h => hz h.symm)
    have hle : σ * L.toReal ^ 2 ≤ M.toReal * L.toReal := by
      rw [hs, he]
      exact (neg_le_abs _).trans hh
    have hcancel := le_of_mul_le_mul_right (show (σ * L.toReal) * L.toReal ≤ M.toReal * L.toReal by
      simpa only [pow_two, mul_assoc] using hle) hp
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hσ).2 (by simpa only [mul_comm] using hcancel)
  apply (ENNReal.toReal_le_toReal hF.eLpNorm_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hσ)) hG.eLpNorm_ne_top)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hσ.le]
  exact hreal

/-- The dimension-only zero-trace Poincaré bound on physical cubes, with
restricted L² norms and the Euclidean gradient norm. -/
theorem exists_radial_zero_trace_poincare (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (z : Vec d) (k : ℤ) (u : H10Function (openCube z ((3 : ℝ) ^ k))),
      eLpNorm u.toH1Function.toFun 2 (volumeMeasureOn (openCube z ((3 : ℝ) ^ k))) ≤
        C * ENNReal.ofReal ((3 : ℝ) ^ k) *
          eLpNorm (fun x => HilbertVec.ofVec (u.toH1Function.grad x)) 2
            (volumeMeasureOn (openCube z ((3 : ℝ) ^ k))) := by
  open Algsuperdiff.Section4.Provider.Schauder in
  let C := ENNReal.ofReal (schauderDirichletPoincareConst d * (d : ℝ))
  refine ⟨C, ENNReal.ofReal_lt_top, ?_⟩
  intro z k u
  let Q := openCube z ((3 : ℝ) ^ k)
  let F := fun x => HilbertVec.ofVec (u.toH1Function.grad x)
  have hF : MemLp F 2 (volumeMeasureOn Q) :=
    memHilbertVectorL2_hilbertifyVecField u.toH1Function.grad_memVectorL2
  have hQ : MeasurableSet Q :=
    (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measurableSet
  have hsub (x : Vec d) (hx : x ∈ Q) (j : Fin d) :
      z j - (1 / 2 : ℝ) * (3 : ℝ) ^ k < x j ∧ x j < z j + (1 / 2 : ℝ) * (3 : ℝ) ^ k := by
    rw [show (1 / 2 : ℝ) * (3 : ℝ) ^ k = (3 : ℝ) ^ k / 2 by ring]
    exact hx j (Set.mem_univ _)
  open Algsuperdiff.Section4.Provider.Schauder in
  have hP := eLpNorm_le_schauderDirichletPoincare hQ z k hsub u
  have hcoord (i : Fin d) : (eLpNorm (fun y => u.toH1Function.grad y i) 2 (volumeMeasureOn Q)).toReal ≤
      (eLpNorm F 2 (volumeMeasureOn Q)).toReal := by
    refine (ENNReal.toReal_le_toReal (u.toH1Function.grad_memL2 i).eLpNorm_ne_top hF.eLpNorm_ne_top).mpr ?_
    apply eLpNorm_mono (u.toH1Function.grad_memL2 i).aestronglyMeasurable
    intro x
    exact (norm_le_pi_norm _ i).trans (HilbertVec.norm_le_norm_ofVec _)
  have hsum : (∑ i : Fin d, (eLpNorm (fun y => u.toH1Function.grad y i) 2 (volumeMeasureOn Q)).toReal) ≤
      (d : ℝ) * (eLpNorm F 2 (volumeMeasureOn Q)).toReal := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcoord i))
  apply (ENNReal.toReal_le_toReal u.toH1Function.memL2.eLpNorm_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      hF.eLpNorm_ne_top)).mp
  open Algsuperdiff.Section4.Provider.Schauder in
  calc
    _ ≤ schauderDirichletPoincareConst d * (3 : ℝ) ^ k *
        ((d : ℝ) * (eLpNorm F 2 (volumeMeasureOn Q)).toReal) :=
      hP.trans (mul_le_mul_of_nonneg_left hsum
        (mul_nonneg (schauderDirichletPoincareConst_nonneg d) (by positivity)))
    _ = _ := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (3 : ℝ) ^ k)]
      rw [ENNReal.toReal_ofReal (mul_nonneg (schauderDirichletPoincareConst_nonneg d) (Nat.cast_nonneg _))]
      ac_rfl

end SpontaneousStochasticity.Radial
