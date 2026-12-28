module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Load
import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Kernel
import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Caccioppoli
import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Product
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Energy.KernelSupport
import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.Sobolev.H1.BasicLemmas

/-! # Local Hölder bounds for the mollified gradient and the flux commutator -/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalAnalysis

open Homogenization MeasureTheory Pairing Radial
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem smooth_center (ζ : Vec d → ℝ) (m : ℤ) (g : Vec d → Vec d) (x : Vec d) :
    smooth ζ m g x =
      ∫ y in cube 0 m, radialMollifier ζ m (-y) • HilbertVec.ofVec (g (y + x)) := by
  rw [smooth, cube_translate x, ← setIntegral_comp_addRight_translateSet]
  simp only [show ∀ y, x - (y + x) = -y from fun y => by abel]

private theorem split_flux {m : ℤ} (w : H1Function (cube (0 : Vec d) m))
    {k : Vec d → ℝ} (hk : Continuous k) {B : Vec d → Mat d} (hB : Continuous B) :
    let Q := cube (0 : Vec d) m
    let G := ∫ x in Q, k x • HilbertVec.ofVec (w.grad x)
    (∫ x in Q, k x • HilbertVec.ofVec (matVecMul (B x) (w.grad x))) -
        HilbertVec.ofVec (matVecMul (B 0) G.toVec) =
      ∫ x in Q, k x • HilbertVec.ofVec (matVecMul (B x - B 0) (w.grad x)) := by
  intro Q G
  let L := matToHilbertOperator d
  let v := fun x => k x • HilbertVec.ofVec (w.grad x)
  let μ := volume.restrict Q
  let : IsFiniteMeasure μ := cube_finite _ _
  have hv : MemLp v 2 μ := (memLp_top_cube hk.continuousOn).smul
    ((HilbertVec.ofVecL d).comp_memLp' w.grad_memVectorL2)
  have hi : Integrable v μ := hv.integrable (by norm_num)
  have hi₀ : Integrable (fun x => L (B 0) (v x)) μ := (L (B 0)).integrable_comp hi
  have hiB : Integrable (fun x => L (B x) (v x)) μ := by
    have hm : MemLp (fun x => L (B x)) ∞ μ := memLp_top_cube (L.continuous.comp hB).continuousOn
    have hh : MemLp (fun x => L (B x) (v x)) 2 μ :=
      hm.of_bilin (fun f a => f a) 1 hv (continuous_fst.clm_apply continuous_snd)
        (ae_of_all _ fun x => by simpa only [one_mul] using (L (B x)).le_opNNNorm (v x))
    exact hh.integrable (by norm_num)
  have he : (∫ x, L (B x) (v x) ∂μ) - L (B 0) G =
      ∫ x, L (B x - B 0) (v x) ∂μ := by
    change _ - L (B 0) (∫ x, v x ∂μ) = _
    rw [← (L (B 0)).integral_comp_comm hi, ← integral_sub hiB hi₀]
    simp only [map_sub, sub_apply]
  simpa only [v, L, μ, map_smul, matToHilbertOperator_apply, HilbertVec.applyMat_apply,
    HilbertVec.toVec_ofVec] using he

private theorem entry_bound {B : Vec d → Mat d} {x : Vec d}
    (hB : DifferentiableAt ℝ B x) (i j : Fin d) :
    ‖fderiv ℝ (fun y => B y i j) x‖ ≤ ‖fderiv ℝ B x‖ := by
  let L₁ : (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) i
  let L₂ : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j
  let L : Mat d →L[ℝ] ℝ := L₂.comp L₁
  rw [show fderiv ℝ (fun y => B y i j) x = L.comp (fderiv ℝ B x) from
    (L.hasFDerivAt.comp x hB.hasFDerivAt).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  exact ((norm_le_pi_norm (fderiv ℝ B x v i) j).trans (norm_le_pi_norm (fderiv ℝ B x v) i)).trans
    ((fderiv ℝ B x).le_opNorm v)

private theorem add_mem {m : ℤ} {x y : Vec d} (hy : y ∈ cube (0 : Vec d) m) :
    y + x ∈ cube x m := by
  rw [cube_translate, mem_translateSet_iff_sub_mem, add_sub_cancel_right]
  exact hy

private theorem increment_scale (hd : 1 ≤ d) {m : ℤ} {x : Vec d} {β : ℝ} (hb : 0 ≤ β)
    (hb' : β ≤ 1 / 4) {w : Vec d → ℝ} (hw : pairingHolderSeminormOn (cube x m) (1 - β) w < ∞)
    {p q : Vec d} (hp : p ∈ cube x m) (hq : q ∈ cube x m) :
    |w p - w q| ≤ (3 : ℝ) ^ m * ((d : ℝ) * ((3 : ℝ) ^ (-β * (m : ℝ)) *
      (pairingHolderSeminormOn (cube x m) (1 - β) w).toReal)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (d : ℝ) ^ (1 - β) ≤ d := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd' (sub_le_self 1 hb)
  have hscale : ((3 : ℝ) ^ m) ^ (1 - β) = (3 : ℝ) ^ ((1 - β) * (m : ℝ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
  rw [← Real.norm_eq_abs]
  refine (Perturb.perturb_pair_norm_le hw hp hq).trans ?_
  have hpow := Real.rpow_le_rpow (euclideanDist_nonneg p q)
    (Perturb.perturb_cube_diameter (by positivity) hp hq) (by linarith : 0 ≤ 1 - β)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity), hscale, power_split] at hpow
  exact (mul_le_mul_of_nonneg_left (hpow.trans
    (mul_le_mul_of_nonneg_right he (by positivity))) ENNReal.toReal_nonneg).trans_eq (by ring)

/-- The local gradient and commutator bounds following Lemma 4.11.
Both estimates use the Hölder seminorm on the kernel cube alone. -/
theorem smoothing (hd : 1 ≤ d) {ζ : Vec d → ℝ} (hζ : IsKernel ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (x : Vec d) {β : ℝ}, 0 ≤ β → β ≤ 1 / 4 →
      ∀ {H : Vec d → Mat d}, ContDiff ℝ 2 H →
      ∀ {U : Set (Vec d)} (w : H1Function U),
      let V := cube x m
      let g := smooth ζ m w.grad x
      let D := eLpNorm (fun y => ShellField.matrixDerivativeNorm (fderiv ℝ H y)) ∞
        (volume.restrict V)
      let N := ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) * pairingHolderSeminormOn V (1 - β) w.toFun
      V ⊆ U → pairingHolderSeminormOn V (1 - β) w.toFun < ∞ →
      ‖g‖ₑ ≤ ENNReal.ofReal C * N ∧
      ‖smooth ζ m (fun y => matVecMul (H y) (w.grad y)) x -
        HilbertVec.ofVec (matVecMul (H x) g.toVec)‖ₑ ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ m) * D * N := by
  obtain ⟨C, hC, h⟩ := kernel_estimates hζ
  refine ⟨C * d, by positivity, ?_⟩
  intro m x β hb hb' H hH U w V g D N hsub hw
  let Q := cube (0 : Vec d) m
  let r := (3 : ℝ) ^ m
  let P := (3 : ℝ) ^ (-β * (m : ℝ)) * (pairingHolderSeminormOn V (1 - β) w.toFun).toReal
  let k := fun y => radialMollifier ζ m (-y)
  let B := fun y => H (y + x)
  have hr : 0 < r := by unfold r; positivity
  have hp : 0 ≤ P := by unfold P; positivity
  have hN : N = ENNReal.ofReal P := by
    unfold P
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hw.ne]
  obtain ⟨v, hv, hg⟩ := pullback (cube_translate x m) (w.restrict (cube_open x m) hsub)
  have ho : ∀ a ∈ Q, ∀ b ∈ Q, |v a - v b| ≤ r * (d * P) := by
    intro a ha b hb₁
    rw [hv, hv]
    exact increment_scale hd hb hb' hw (add_mem ha) (add_mem hb₁)
  have hge : g = ∫ y in Q, k y • HilbertVec.ofVec (v.grad y) := by
    unfold g
    rw [smooth_center]
    simp only [hg]
    rfl
  have hB : ContDiff ℝ 1 B := (hH.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
    (contDiff_id.add contDiff_const)
  obtain ⟨ht, hder⟩ := first_derivative hH x m
  have hentry (i j : Fin d) (y : Vec d) (hy : y ∈ Q) :
      ‖fderiv ℝ (fun t => B t i j) y‖ ≤ (d : ℝ) * (r * D.toReal) / (3 : ℝ) ^ m := by
    refine (entry_bound (hB.differentiable one_ne_zero y) i j).trans ?_
    have he : fderiv ℝ B y = fderiv ℝ H (y + x) :=
      fderiv_comp_add_right (𝕜 := ℝ) (f := H) x
    rw [he]
    refine (hder _ (add_mem hy)).trans_eq ?_
    change (d : ℝ) * D.toReal = (d : ℝ) * (r * D.toReal) / r
    field_simp
  have hk : Continuous k :=
    (Energy.block_mollifier_origin_support m hζ.1 hζ.2.1 hζ.2.2.2.2.1).1.continuous
  have hflux : smooth ζ m (fun y => matVecMul (H y) (w.grad y)) x -
      HilbertVec.ofVec (matVecMul (H x) g.toVec) =
      ∫ y in Q, k y • HilbertVec.ofVec (matVecMul (B y - B 0) (v.grad y)) := by
    rw [← split_flux v hk hB.continuous, ← hge, smooth_center]
    simp only [B, zero_add, hg]
    rfl
  obtain ⟨hgrad, hcomm⟩ := h m v (by positivity) ho
  have hscale : (3 : ℝ) ^ (-m) * (r * (d * P)) = d * P := by
    rw [zpow_neg, inv_mul_cancel_left₀ hr.ne']
  rw [hN]
  constructor
  · rw [hge, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hgrad.trans_eq (by rw [hscale, mul_assoc]))
  · rw [hflux, ← ofReal_norm]
    have hD : D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal ht).symm
    rw [hD, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact (hcomm hB (by positivity) hentry).trans_eq (by rw [hscale]; unfold r; ring)

end SpontaneousStochasticity.BlockExpansion.LocalAnalysis
