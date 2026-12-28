module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.H1.Definitions
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.Basic
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.SmoothLimit

/-! # The identity-field test for Dirichlet potentials -/

public section

namespace SpontaneousStochasticity.Deductions.Rigidity

open Homogenization MeasureTheory Filter
open scoped ENNReal Topology

private theorem fderiv_coord {d : ℕ} (i j : Fin d) (x : Vec d) :
    fderiv ℝ (fun y : Vec d => y i) x (basisVec j) = basisVec j i := by
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)
    x (basisVec j) = _
  rw [ContinuousLinearMap.fderiv]
  rfl

/-- Extending the test to the identity vector field detects the constant
in the limit of Dirichlet potentials. -/
theorem dirichlet_limit_zero_of_identity {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r)
    (v : ℕ → H10Function (openCube (0 : Vec d) r)) (u : Vec d → ℝ)
    (hu : MemL2On (openCube (0 : Vec d) r) u)
    (hconv : Tendsto (fun n => eLpNorm (fun x => (v n).toH1Function.toFun x - u x) 2
      (volume.restrict (openCube (0 : Vec d) r))) atTop (𝓝 0))
    (htest : Tendsto (fun n => ∫ x in openCube (0 : Vec d) r,
      vecDot ((v n).toH1Function.grad x) x) atTop (𝓝 0))
    (hconst : ∃ c : ℝ, u =ᵐ[volume.restrict (openCube (0 : Vec d) r)] fun _ => c) :
    u =ᵐ[volume.restrict (openCube (0 : Vec d) r)] 0 := by
  let U := openCube (0 : Vec d) r
  let : IsFiniteMeasure (volume.restrict U) :=
    (Trace.trace_openCube_domain 0 r).isFiniteMeasure_restrict_volume
  let V (i : Fin d) : H1Function U :=
    H1Function.ofContDiffOnIsOpenBoundedConvexDomain (Trace.trace_openCube_domain 0 r)
      (f := fun x : Vec d => x i) (by fun_prop)
  have hcoord (i : Fin d) (x : Vec d) : (V i).grad x i = 1 := by
    change fderiv ℝ (fun y : Vec d => y i) x (basisVec i) = 1
    rw [fderiv_coord]
    simp only [basisVec_apply, ite_true]
  have hidentity (n : ℕ) :
      (∫ x in U, vecDot ((v n).toH1Function.grad x) x) =
        -(d : ℝ) * (∫ x in U, (v n).toH1Function.toFun x) := by
    change (∫ x in U, ∑ i, (v n).toH1Function.grad x i * x i) = _
    rw [integral_finsetSum]
    · calc
        _ = ∑ _i : Fin d, -(∫ x in U, (v n).toH1Function.toFun x) := by
          apply Finset.sum_congr rfl
          intro i _
          have h := H1Function.integral_mul_zeroTrace_gradCoord_eq_neg_integral_gradCoord_mul
            (V i) (v n) i
          change (∫ x in U, x i * (v n).toH1Function.grad x i) =
            -(∫ x in U, (V i).grad x i * (v n).toH1Function.toFun x) at h
          simp only [hcoord, one_mul] at h
          simpa only [mul_comm] using h
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_neg, neg_mul]
    · intro i _
      exact ((v n).toH1Function.gradMemL2 i).integrable_mul (V i).memL2
  change Tendsto (fun n => ∫ x in U, vecDot ((v n).toH1Function.grad x) x) atTop (𝓝 0) at htest
  simp only [hidentity] at htest
  have hlimit := tendsto_integral_mul_of_tendsto_toScalarL2
    (memLp_const (μ := volume.restrict U) (p := 2) (1 : ℝ))
    (fun n => (v n).toH1Function.memL2) hu
    (tendsto_toScalarL2_of_tendsto_eLpNorm (fun n => (v n).toH1Function.memL2) hu hconv)
  simp only [one_mul] at hlimit
  have hz := tendsto_nhds_unique (hlimit.const_mul (-(d : ℝ))) htest
  have hd : (-(d : ℝ)) ≠ 0 := by
    exact neg_ne_zero.mpr (by exact_mod_cast NeZero.ne d)
  have hu0 : ∫ x in U, u x = 0 := (mul_eq_zero.mp hz).resolve_left hd
  obtain ⟨c, hc⟩ := hconst
  have hc0 : (volume U).toReal * c = 0 := by
    rw [integral_congr_ae hc, integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at hu0
    exact hu0
  have hvol : (volume U).toReal ≠ 0 := by
    rw [Classical.volume_openCube_side 0 hr, ENNReal.toReal_ofReal (by positivity)]
    exact pow_ne_zero _ hr.ne'
  rw [(mul_eq_zero.mp hc0).resolve_left hvol] at hc
  exact hc

end SpontaneousStochasticity.Deductions.Rigidity
