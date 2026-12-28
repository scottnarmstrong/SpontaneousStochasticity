module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Load
import SpontaneousStochasticity.Energy.KernelSupport
import SpontaneousStochasticity.Energy.CommutatorKernel
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.HolderCalculus
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Mollification and commutation on a single cube -/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalAnalysis

open Homogenization MeasureTheory Radial
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal NNReal Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem kernel_derivative {ζ : Vec d → ℝ} (hζ : IsKernel ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (x : Vec d),
      let r := (3 : ℝ) ^ m
      ‖fderiv ℝ (fun y => radialMollifier ζ m (-y)) x‖ ≤ (r ^ d)⁻¹ * (C * r⁻¹) := by
  obtain ⟨K, hK⟩ := hζ.1.lipschitzWith_of_hasCompactSupport hζ.2.1 (by simp)
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro m x r
  have hr : 0 < r := by unfold r; positivity
  have hl : LipschitzWith ‖r⁻¹‖₊ (fun y : Vec d => r⁻¹ • (-y)) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [dist_eq_norm, ← smul_sub, norm_smul, neg_sub_neg, norm_sub_rev, coe_nnnorm, le_refl]
  have hk : LipschitzWith (‖(r ^ d)⁻¹‖₊ * (K * ‖r⁻¹‖₊)) (fun y => radialMollifier ζ m (-y)) :=
    (lipschitzWith_smul (r ^ d)⁻¹).comp (hK.comp hl)
  refine (norm_fderiv_le_of_lipschitz ℝ hk).trans ?_
  simp only [NNReal.coe_mul, coe_nnnorm, Real.norm_of_nonneg (by positivity : 0 ≤ (r ^ d)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity)) (by positivity)

theorem weighted_integrable {m : ℤ} {w : H1Function (cube (0 : Vec d) m)}
    {k : Vec d → ℝ} (hk : Continuous k) :
    IntegrableOn (fun x => k x • HilbertVec.ofVec (w.grad x)) (cube 0 m) := by
  let := cube_finite (0 : Vec d) m
  have hg := (HilbertVec.ofVecL d).comp_memLp' w.grad_memVectorL2
  have hm : MemLp (fun x => k x • HilbertVec.ofVec (w.grad x)) 2
      (volume.restrict (cube 0 m)) := (memLp_top_cube hk.continuousOn).smul hg
  exact hm.integrable (by norm_num)

private theorem test_gradient {m : ℤ} (w : H1Function (cube (0 : Vec d) m))
    {k : Vec d → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hc : HasCompactSupport k)
    (hs : tsupport k ⊆ cube 0 m) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ x, ‖fderiv ℝ k x‖ ≤ M)
    {A : ℝ} (ha : 0 ≤ A) (ho : ∀ x ∈ cube 0 m, ∀ y ∈ cube 0 m, |w x - w y| ≤ A) :
    ‖∫ x in cube 0 m, k x • HilbertVec.ofVec (w.grad x)‖ ≤
      (d : ℝ) * (A * M * (((3 : ℝ) ^ m) ^ d)) := by
  let Q := cube (0 : Vec d) m
  let := cube_finite (0 : Vec d) m
  have hz : (0 : Vec d) ∈ Q := by
    rw [show Q = Metric.ball 0 ((3 : ℝ) ^ m / 2) from
      Classical.openCube_eq_supBall 0 (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  let u := w.addConst (-w 0)
  let V := ∫ x in Q, k x • HilbertVec.ofVec (w.grad x)
  have hi := weighted_integrable (w := w) hk.continuous
  change ‖V‖ ≤ _
  rw [← HilbertVec.ofVec_toVec V]
  refine (HilbertVec.norm_ofVec_le_mul_norm V.toVec).trans (mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg _))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i
  have he : L V = -(∫ x in Q, u x * fderiv ℝ k x (basisVec i)) := by
    unfold V
    rw [← L.integral_comp_comm hi, u.hasWeakGradient i k hk hc hs, neg_neg]
    change (∫ x in Q, k x * w.grad x i) = _
    simp only [u, Q, H1Function.grad_addConst, mul_comm]
  change ‖L V‖ ≤ _
  rw [he, norm_neg]
  have hb : ∀ᵐ x ∂volume.restrict Q, ‖u x * fderiv ℝ k x (basisVec i)‖ ≤ A * M := by
    filter_upwards [ae_restrict_mem (cube_open (0 : Vec d) m).measurableSet] with x hx
    have hbi : ‖basisVec i‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j => ?_
      by_cases h : j = i <;> simp [basisVec, h]
    rw [norm_mul, Real.norm_eq_abs (u x)]
    exact mul_le_mul (ho x hx 0 hz) (((fderiv ℝ k x).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hbi).trans (hd x))) (norm_nonneg _) ha
  simpa only [Q, Measure.real, Measure.restrict_apply_univ, cube,
    Classical.volume_openCube_side _ (by positivity : 0 < (3 : ℝ) ^ m),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ((3 : ℝ) ^ m) ^ d)] using
    norm_integral_le_of_norm_le_const hb

private theorem oscillation {m : ℤ} (w : H1Function (cube (0 : Vec d) m))
    {A : ℝ} (ha : 0 ≤ A) (ho : ∀ x ∈ cube 0 m, ∀ y ∈ cube 0 m, |w x - w y| ≤ A) :
    let Q := cube (0 : Vec d) m
    normalizedL2On Q (fun x => w x - volumeAverage Q w.toFun) ≤ A := by
  intro Q
  let := cube_finite (0 : Vec d) m
  have hv : volume Q = ENNReal.ofReal (((3 : ℝ) ^ m) ^ d) :=
    Classical.volume_openCube_side _ (by positivity)
  have hp : 0 < (volume Q).toReal := by rw [hv, ENNReal.toReal_ofReal (by positivity)]; positivity
  have ht := hv.trans_ne ENNReal.ofReal_ne_top
  have hm := (cube_open (0 : Vec d) m).measurableSet
  refine normalizedL2On_le_of_abs_le hm hp ht ha ?_ ?_
  · have hf : MemLp (fun x => w x - volumeAverage Q w.toFun) 2 (volume.restrict Q) :=
      w.memL2.sub (memLp_const _)
    exact hf.integrable_sq
  · intro x hx
    exact Perturb.perturb_sub_average_le hm ht hp (w.memL2.integrable (by norm_num)) (ho x hx)

/-- Both integral estimates on the centered cube use only the oscillation
of the potential there. The second uses the entry derivatives of the matrix. -/
theorem kernel_estimates {ζ : Vec d → ℝ} (hζ : IsKernel ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (w : H1Function (cube (0 : Vec d) m))
      {A : ℝ}, 0 ≤ A → (∀ x ∈ cube 0 m, ∀ y ∈ cube 0 m, |w x - w y| ≤ A) →
      let Q := cube (0 : Vec d) m
      let k := fun x => radialMollifier ζ m (-x)
      ‖∫ x in Q, k x • HilbertVec.ofVec (w.grad x)‖ ≤ C * ((3 : ℝ) ^ (-m) * A) ∧
      ∀ {B : Vec d → Mat d}, ContDiff ℝ 1 B → ∀ {η : ℝ}, 0 ≤ η →
        (∀ i j x, x ∈ Q → ‖fderiv ℝ (fun y => B y i j) x‖ ≤ (d : ℝ) * η / (3 : ℝ) ^ m) →
        ‖∫ x in Q, k x • HilbertVec.ofVec (matVecMul (B x - B 0) (w.grad x))‖ ≤
          C * (η * ((3 : ℝ) ^ (-m) * A)) := by
  obtain ⟨C, hC, h⟩ := kernel_derivative hζ
  obtain ⟨K, hK, hcomm⟩ := Energy.block_commutator_kernel d hζ.1 hζ.2.1 hζ.2.2.2.2.1
  refine ⟨max (d * C) K, hK.trans_le (le_max_right ..), ?_⟩
  intro m w A ha ho Q k
  obtain ⟨hk, hc, hs⟩ := Energy.block_mollifier_origin_support m hζ.1 hζ.2.1 hζ.2.2.2.2.1
  constructor
  · refine (test_gradient w hk hc hs (by positivity) (h m) ha ho).trans ?_
    calc
      _ = (d : ℝ) * C * ((3 : ℝ) ^ (-m) * A) := by rw [zpow_neg]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  · intro B hB η hη hd
    exact (hcomm m w hB hη hd).trans
      (mul_le_mul (le_max_right ..) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (oscillation w ha ho) (by positivity)) hη)
        (mul_nonneg hη (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)))
        (hK.le.trans (le_max_right ..)))

end SpontaneousStochasticity.BlockExpansion.LocalAnalysis
