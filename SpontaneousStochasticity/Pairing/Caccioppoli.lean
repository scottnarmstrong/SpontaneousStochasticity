module

public import SpontaneousStochasticity.Pairing.TraceEnergy
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.QuantCutoffLowerH1
import SpontaneousStochasticity.Resolvent.Energy
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderExistence
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Interior energy for a divergence load -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder
open Homogenization MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U : Set (Vec d)}

private theorem memVectorL2_pairing_smul {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hf : MemLp f ∞ (volume.restrict U)) (hg : MemVectorL2 U g) :
    MemVectorL2 U (fun x => f x • g x) := by
  apply MemLp.of_eval
  intro i
  exact hf.smul (memScalarL2_coord_of_memVectorL2 hg i)

/-- The cutoff gradient is controlled by the product of the potential with the
cutoff derivative and by the localized divergence load. -/
theorem pairing_caccioppoli_cutoff {ν B : ℝ} (hν : 0 < ν) (hB₀ : 0 ≤ B)
    (hU : IsOpenBoundedConvexDomain U) {k : CoeffField d}
    (hk : ∀ᵐ x ∂volume.restrict U, matTranspose (k x) = -k x)
    (ha : AEStronglyMeasurable (fun x => ν • (1 : Mat d) + k x) (volume.restrict U))
    (hB : ∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (ν • (1 : Mat d) + k x)‖ ≤ B)
    {F : Vec d → Vec d} (hF : MemVectorL2 U F) {u : H1Function U}
    (hu : IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + k x) U u F)
    (η : Vec d → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ U) :
    ∃ hp : MemVectorL2 U (fun x => η x • u.grad x),
    ∃ hq : MemVectorL2 U (fun x => u.toFun x • fun i => fderiv ℝ η x (basisVec i)),
    ∃ hG : MemVectorL2 U (fun x => η x • F x),
      ‖toHilbertVectorL2OfVecField hp‖ ≤ (1 + (3 + 2 * B) / ν) *
        (‖toHilbertVectorL2OfVecField hq‖ + ‖toHilbertVectorL2OfVecField hG‖) := by
  let a := fun x => ν • (1 : Mat d) + k x
  let p := fun x => η x • u.grad x
  let q := fun x => u.toFun x • fun i => fderiv ℝ η x (basisVec i)
  let G := fun x => η x • F x
  have ht : MemLp η ∞ (volume.restrict U) :=
    (hη.continuous.memLp_of_hasCompactSupport hηc).restrict U
  have hp : MemVectorL2 U p := memVectorL2_pairing_smul ht u.grad_memVectorL2
  have hq : MemVectorL2 U q := by
    have hm := (u.mulContDiffHasCompactSupport hη hηc).grad_memVectorL2.sub hp
    apply hm.ae_eq
    exact Eventually.of_forall fun x => by
      change (u.mulContDiffHasCompactSupport hη hηc).grad x - p x = q x
      rw [H1Function.mulContDiffHasCompactSupport_grad]
      ext i
      simp only [p, q, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hG : MemVectorL2 U G := memVectorL2_pairing_smul ht hF
  let A := fun x => matVecMul (a x) (p x)
  have hA : MemVectorL2 U A := memVectorL2_pairing_flux ha hB hp
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (η * η) := hη.mul hη
  have hφc : HasCompactSupport (η * η) := hηc.mul_left
  have hφU : tsupport (η * η) ⊆ U := tsupport_mul_subset_left.trans hηU
  let w := u.mulContDiffHasCompactSupportToH10 hU hφ hφc hφU
  have hw : w.toH1Function.grad =ᵐ[volume.restrict U]
      fun x => η x • (p x + (2 : ℝ) • q x) := by
    filter_upwards [WeakPoissonEquationOn.mulContDiffHasCompactSupportToH10_grad_ae
      u hU hφ hφc hφU] with x hx
    rw [hx, fderiv_mul (hη.differentiable (by simp) x) (hη.differentiable (by simp) x)]
    ext i
    simp only [p, q, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_apply, smul_apply]
    ring
  have pairing_split {v V : Vec d → Vec d}
      (hV : MemVectorL2 U V)
      (he : ∀ x, V x = η x • v x) :
      (∫ x in U, vecDot (v x) (w.toH1Function.grad x)) =
        (∫ x in U, vecDot (V x) (p x)) + 2 * ∫ x in U, vecDot (V x) (q x) := by
    rw [← integral_const_mul, ← integral_add (integrableOn_vecDot_of_memVectorL2 hV hp)
      ((integrableOn_vecDot_of_memVectorL2 hV hq).const_mul _)]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    change vecDot (v x) (w.toH1Function.grad x) = vecDot (V x) (p x) + 2 * vecDot (V x) (q x)
    rw [hx, he]
    simp only [vecDot_smul_right, vecDot_smul_left, vecDot_add_right]
    ring
  have eq := hu w
  change (∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (w.toH1Function.grad x)) =
    -(∫ x in U, vecDot (F x) (w.toH1Function.grad x)) at eq
  rw [pairing_split hA (fun x => by simp only [A, a, p, matVecMul_smul]),
    pairing_split hG (fun _ => rfl)] at eq
  have hdiag : (∫ x in U, vecDot (A x) (p x)) = ν * ‖toHilbertVectorL2OfVecField hp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toHilbertVectorL2OfVecField_eq_integral,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hk] with x hx
    have he := SpontaneousStochasticity.Resolvent.killedWeak_flux_transpose hx ν (p x) (p x)
    simp only [add_matVecMul, matVecMul_smul_one, sub_eq_add_neg, neg_matVecMul,
      vecDot_add_left, vecDot_neg_left, vecDot_smul_left] at he
    change vecDot (matVecMul (ν • (1 : Mat d) + k x) (p x)) (p x) = _
    rw [add_matVecMul, matVecMul_smul_one, vecDot_add_left, vecDot_smul_left]
    linarith only [he]
  rw [hdiag] at eq
  have hpair {f g : Vec d → Vec d} (hf : MemVectorL2 U f) (hg : MemVectorL2 U g) :
      |∫ x in U, vecDot (f x) (g x)| ≤
        ‖toHilbertVectorL2OfVecField hf‖ * ‖toHilbertVectorL2OfVecField hg‖ := by
    have h := abs_real_inner_le_norm (toHilbertVectorL2OfVecField hf)
      (toHilbertVectorL2OfVecField hg)
    rwa [inner_toHilbertVectorL2OfVecField_eq_integral] at h
  have hcross := (hpair hA hq).trans
    (mul_le_mul_of_nonneg_right (norm_pairing_flux_le hB hp hA) (norm_nonneg _))
  have hGp := hpair hG hp
  have hGq := hpair hG hq
  refine ⟨hp, hq, hG, ?_⟩
  let X := ‖toHilbertVectorL2OfVecField hp‖
  let Y := ‖toHilbertVectorL2OfVecField hq‖
  let Z := ‖toHilbertVectorL2OfVecField hG‖
  change X ≤ _
  have hx : 0 ≤ X := norm_nonneg _
  have hy : 0 ≤ Y := norm_nonneg _
  have hz : 0 ≤ Z := norm_nonneg _
  have he : ν * X ^ 2 ≤ Z * X + 2 * Z * Y + 2 * (B * X) * Y := by
    linarith only [eq, (neg_le_abs _).trans hcross, (neg_le_abs _).trans hGp,
      (neg_le_abs _).trans hGq]
  by_cases hs : X ≤ Y + Z
  · have hh : 0 ≤ (3 + 2 * B) / ν := by positivity
    exact hs.trans (le_mul_of_one_le_left (add_nonneg hy hz) (by linarith only [hh]))
  · have hpos : 0 < X := (add_nonneg hy hz).trans_lt (lt_of_not_ge hs)
    have hYZ : 2 * Z * Y ≤ 2 * Z * X :=
      mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right hz) (le_of_not_ge hs))
        (by positivity)
    have he' : ν * X ^ 2 ≤ ((3 + 2 * B) * (Y + Z)) * X := by
      nlinarith only [he, hYZ, mul_nonneg (mul_nonneg hB₀ hz) hx,
        mul_nonneg hy hx]
    have hn : X ≤ (3 + 2 * B) / ν * (Y + Z) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hν, mul_comm X ν]
      apply le_of_mul_le_mul_right _ hpos
      rwa [mul_assoc, ← pow_two]
    exact hn.trans (by rw [add_mul, one_mul]; exact le_add_of_nonneg_left (add_nonneg hy hz))

end SpontaneousStochasticity.Pairing
