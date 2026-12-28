module

public import SpontaneousStochasticity.Perturb.SkewTest
public import Homogenization.Geometry.ConvexDomain
public import Homogenization.Ambient.HilbertFinite
public import Mathlib.Analysis.Matrix.Normed
import Homogenization.Sobolev.Foundations.MeanZero
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Integration by parts in the coefficient-variation residual -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

/-- Move the gradient in the variable-coefficient part of the residual
onto the compactly supported weight. The resulting bound is the
integration-by-parts step. -/
theorem block_commutator_integral_le {d : ℕ} {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) (w : H1Function Q) (c : ℝ)
    {k : Vec d → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k)
    (hs : tsupport k ⊆ Q) {B : Vec d → Mat d} (hB : ContDiff ℝ 1 B)
    {M : ℝ} (hM : 0 ≤ M)
    (hder : ∀ i j x, x ∈ Q →
      |k x * (fderiv ℝ (fun y => B y i j) x) (basisVec j) +
        (B x i j - B 0 i j) * (fderiv ℝ k x) (basisVec j)| ≤ M) :
    ‖∫ x in Q, k x • HilbertVec.ofVec (matVecMul (B x - B 0) (w.grad x))‖ ≤
      (d : ℝ) ^ 2 * M * (∫ x in Q, |w x - c|) := by
  let μ := volume.restrict Q
  let : IsFiniteMeasure μ := hQ.isFiniteMeasure_restrict_volume
  let u := w.addConst (-c)
  have hBij (i j : Fin d) : ContDiff ℝ 1 (fun x => B x i j) :=
    contDiff_pi.mp (contDiff_pi.mp hB i) j
  let v (i j : Fin d) : H1Function Q :=
    H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ
      ((hBij i j).sub (contDiff_const (c := B 0 i j)))
  let D (i j : Fin d) (x : Vec d) := k x * (v i j).grad x j +
    v i j x * (fderiv ℝ k x) (basisVec j)
  let A (i j : Fin d) (x : Vec d) := v i j x * u.grad x j * k x
  have hkBound : MemLp k ∞ μ := hk.continuous.memLp_top_of_hasCompactSupport hkc _
  have hA (i j : Fin d) : Integrable (A i j) μ :=
    (show Integrable (fun x => k x * ((v i j) x * u.grad x j)) μ from
      ((v i j).memL2.integrable_mul (u.gradMemL2 j)).mul_of_top_right hkBound).congr
        (ae_of_all _ fun x => mul_comm _ _)
  have hD (i j : Fin d) : ∀ᵐ x ∂μ, |D i j x| ≤ M := by
    refine ae_restrict_of_forall_mem hQ.isOpen.measurableSet fun x hx => ?_
    change |k x * (fderiv ℝ (fun y => B y i j - B 0 i j) x) (basisVec j) +
      (B x i j - B 0 i j) * (fderiv ℝ k x) (basisVec j)| ≤ M
    have he : fderiv ℝ (fun y => B y i j - B 0 i j) x =
        fderiv ℝ (fun y => B y i j) x := fderiv_sub_const (B 0 i j)
    exact he.symm ▸ hder i j x hx
  have hu : Integrable (fun x => |u x|) μ := (u.memL2.integrable (by norm_num)).abs
  let Y := fun x => k x • HilbertVec.ofVec (matVecMul (B x - B 0) (w.grad x))
  have hYeq (i : Fin d) (x : Vec d) : Y x i = ∑ j : Fin d, A i j x := by
    change k x * (∑ j : Fin d, (B x i j - B 0 i j) * w.grad x j) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [A]
    rw [H1Function.grad_addConst]
    change _ = (B x i j - B 0 i j) * w.grad x j * k x
    ring
  have hY : Integrable Y μ := by
    apply memLp_one_iff_integrable.mp
    rw [memLp_piLp_iff]
    intro i
    exact memLp_one_iff_integrable.mpr (by
      simp only [hYeq]
      exact integrable_finsetSum Finset.univ fun j _ => hA i j)
  let V := ∫ x, Y x ∂μ
  have hcoord (i : Fin d) : |V i| ≤ (d : ℝ) * (M * ∫ x, |u x| ∂μ) := by
    let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i
    have he : V i = ∑ j : Fin d, ∫ x, A i j x ∂μ := by
      change L (∫ x, Y x ∂μ) = _
      rw [← L.integral_comp_comm hY]
      change (∫ x, Y x i ∂μ) = _
      simp_rw [hYeq]
      rw [integral_finsetSum Finset.univ (fun j _ => hA i j)]
    have hb (j : Fin d) : |∫ x, A i j x ∂μ| ≤ M * ∫ x, |u x| ∂μ := by
      have hh := Perturb.perturb_integral_mul_partial hQ.isOpen hQ.isBoundedDomain.isBounded
        u (v i j) j hk hkc hs
      change (∫ x, A i j x ∂μ) = -∫ x, u x * D i j x ∂μ at hh
      rw [hh, abs_neg]
      calc
        _ ≤ ∫ x, ‖u x * D i j x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, M * |u x| ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hu.const_mul M) ?_
          filter_upwards [hD i j] with x hx
          rw [Real.norm_eq_abs, abs_mul, mul_comm |u x|]
          exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
        _ = _ := integral_const_mul _ _
    rw [he]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hb j))
  have hnon : 0 ≤ (d : ℝ) * (M * ∫ x, |u x| ∂μ) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hM (integral_nonneg fun _ => abs_nonneg _))
  have hV : ‖V.toVec‖ ≤ (d : ℝ) * (M * ∫ x, |u x| ∂μ) :=
    (pi_norm_le_iff_of_nonneg hnon).mpr (fun i => by simpa only [Real.norm_eq_abs] using hcoord i)
  change ‖V‖ ≤ _
  rw [← HilbertVec.ofVec_toVec V]
  refine (HilbertVec.norm_ofVec_le_mul_norm V.toVec).trans ?_
  refine (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)).trans_eq ?_
  simp only [μ, u, H1Function.addConst_apply, ← sub_eq_add_neg, pow_two, mul_assoc]

end SpontaneousStochasticity.Energy
