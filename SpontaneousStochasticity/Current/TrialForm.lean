module

public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Homogenization.Sobolev.H1.Algebra.H10Function
import Homogenization.Ambient.CoefficientFieldHilbert
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Trial energies and attainment of the minimized form -/

public section

namespace SpontaneousStochasticity.Current

open Filter Homogenization Interfaces MeasureTheory TopologicalSpace
open scoped ENNReal Topology

variable {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}

/-- The product lower bound for the energy at a positive viscosity. -/
theorem current_trial_product_le_energy
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) (v : H1Function (Q : Set (Vec d))) (J : CurrentWithDivergence Q) :
    let mu := volume.restrict (Q : Set (Vec d))
    let a := eLpNorm (fun x => WithLp.toLp 2 (v.grad x)) 2 mu
    let b := eLpNorm (currentResidual hg j v J) 2 mu
    2 * (a * b) ≤ currentEnergy hg j nu v J := by
  intro mu a b
  let c := ENNReal.ofReal nu.1
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr nu.2).ne'
  have hcT : c ≠ ⊤ := ENNReal.ofReal_ne_top
  change 2 * (a * b) ≤ c * a ^ 2 + c⁻¹ * b ^ 2
  by_cases ha : a = ⊤
  · rw [ha]
    simp [hc]
  by_cases hb : b = ⊤
  · rw [hb]
    simp [ENNReal.inv_ne_zero.mpr hcT]
  have hi : c⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ha hb))
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hcT (ENNReal.pow_ne_top ha),
      ENNReal.mul_ne_top hi (ENNReal.pow_ne_top hb)⟩)).mp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top hcT (ENNReal.pow_ne_top ha))
    (ENNReal.mul_ne_top hi (ENNReal.pow_ne_top hb)), ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal nu.2.le, ENNReal.toReal_ofNat, c]
  apply (mul_le_mul_iff_right₀ nu.2).mp
  have hcInv : nu.1 * (nu.1⁻¹ * b.toReal ^ 2) = b.toReal ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ nu.2.ne', one_mul]
  rw [mul_add, hcInv]
  nlinarith only [sq_nonneg (nu.1 * a.toReal - b.toReal)]

/-- The residual norm squared is controlled by viscosity times the energy
of the given current. -/
theorem current_trial_residual_sq_le
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) (v : H1Function (Q : Set (Vec d))) (J : CurrentWithDivergence Q) :
    eLpNorm (currentResidual hg j v J) 2 (volume.restrict (Q : Set (Vec d))) ^ 2 ≤
      ENNReal.ofReal nu.1 * currentEnergy hg j nu v J := by
  let c := ENNReal.ofReal nu.1
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr nu.2).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let b := eLpNorm (currentResidual hg j v J) 2 (volume.restrict (Q : Set (Vec d)))
  have hb : c⁻¹ * b ^ 2 ≤ currentEnergy hg j nu v J := le_add_left le_rfl
  calc
    b ^ 2 = c * (c⁻¹ * b ^ 2) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc hct, one_mul]
    _ ≤ _ := mul_le_mul_right hb c

/-- The potential error is the extended distance in scalar L². -/
theorem current_potential_edist (v : H1Function (Q : Set (Vec d)))
    (u : ScalarL2 (Q : Set (Vec d))) :
    edist v.toScalarL2 u =
      eLpNorm (fun x => v.toFun x - u x) 2 (volume.restrict (Q : Set (Vec d))) := by
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae (v.coeFn_toScalarL2.sub ae_eq_rfl)

end SpontaneousStochasticity.Current
