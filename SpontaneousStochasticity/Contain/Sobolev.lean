module

public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Homogenization.Sobolev.Foundations.CoerciveSmooth
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # A subcritical Sobolev gain in every dimension at least two -/

public section

namespace SpontaneousStochasticity.Contain

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {d : ℕ}

private theorem containment_smooth_fderiv_l2 {U : Set (Vec d)} (hU : IsOpen U)
    {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfC : HasCompactSupport f) (hfU : tsupport f ⊆ U) :
    eLpNorm (fderiv ℝ f) 2 volume ≤
      ∑ i : Fin d, eLpNorm (fun x => (fderiv ℝ f x) (basisVec i)) 2 (volume.restrict U) := by
  let v : H1Function U := H1Function.ofContDiff hU (hf.of_le (by simp)) hfC
  have hm : MemLp (fderiv ℝ f) 2 volume :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hfC.fderiv (𝕜 := ℝ))
  have hi (i : Fin d) : MemLp (fun x => (fderiv ℝ f x) (basisVec i)) 2 (volume.restrict U) :=
    v.gradMemL2 i
  apply (ENNReal.toReal_le_toReal hm.eLpNorm_ne_top (ENNReal.sum_ne_top.2 fun i _ =>
    (hi i).eLpNorm_ne_top)).1
  rw [ENNReal.toReal_sum (fun i _ => (hi i).eLpNorm_ne_top)]
  have heq (i : Fin d) : ‖v.gradCoordToScalarL2 i‖ =
      (eLpNorm (fun x => (fderiv ℝ f x) (basisVec i)) 2 (volume.restrict U)).toReal := by
    rw [H1Function.gradCoordToScalarL2, Homogenization.toScalarL2, Lp.norm_toLp]
    rfl
  have hh := H1Function.fderivL2Norm_le_gradientCoordL2NormSum_ofContDiff hU hf hfC hfU
  change _ ≤ ∑ i, ‖v.gradCoordToScalarL2 i‖ at hh
  simpa only [heq] using hh

private theorem containment_smooth_fderiv_downgrade {U : Set (Vec d)}
    {p : ℝ≥0} (hp : 0 < p) (hp2 : p ≤ 2)
    {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfU : tsupport f ⊆ U) :
    eLpNorm (fderiv ℝ f) p volume ≤
      volume U ^ ((p : ℝ)⁻¹ - (2 : ℝ)⁻¹) * eLpNorm (fderiv ℝ f) 2 volume := by
  let D := fderiv ℝ f
  let μ : Measure (Vec d) := volume
  have hsub : Function.support D ⊆ U := (support_fderiv_subset ℝ).trans hfU
  have hm : AEStronglyMeasurable D μ := (hf.continuous_fderiv (by simp)).aestronglyMeasurable
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (μ := μ.restrict U) (f := D) (p := p) (q := 2)
    (by exact_mod_cast hp2) (ENNReal.coe_pos.mpr hp)
  rw [eLpNorm_restrict_eq_of_support_subset hm hsub,
    eLpNorm_restrict_eq_of_support_subset hm hsub, Measure.restrict_apply_univ] at h
  simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofNat, one_div, mul_comm] using h

private theorem containment_sobolev_smooth {U : Set (Vec d)} (hU : IsOpen U)
    {p q : ℝ≥0} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hd : 0 < d)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (d : ℝ)⁻¹)
    {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfC : HasCompactSupport f) (hfU : tsupport f ⊆ U) :
    eLpNorm f q (volume.restrict U) ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Vec d)) p : ℝ≥0∞) *
        (volume U ^ ((p : ℝ)⁻¹ - (2 : ℝ)⁻¹) *
          ∑ i : Fin d, eLpNorm (fun x => (fderiv ℝ f x) (basisVec i)) 2 (volume.restrict U)) := by
  have hdim : Module.finrank ℝ (Vec d) = d := by
    simp [Homogenization.Vec, Module.finrank_fintype_fun_eq_card]
  let μ : Measure (Vec d) := volume
  have hdim0 : 0 < Module.finrank ℝ (Vec d) := hdim.symm ▸ hd
  have heq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ (Vec d) : ℝ)⁻¹ := by rw [hdim, hpq]
  have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hh := eLpNorm_le_eLpNorm_fderiv_of_eq μ h1 hfC hp hdim0 heq
  have hdown := containment_smooth_fderiv_downgrade (zero_lt_one.trans_le hp) hp2 hf hfU
  have hgrad := containment_smooth_fderiv_l2 hU hf hfC hfU
  exact ((eLpNorm_mono_measure f (Measure.restrict_le_self (μ := μ))).trans hh).trans
    (mul_le_mul' le_rfl (hdown.trans (mul_le_mul' le_rfl hgrad)))

private theorem containment_sobolev_h10 {U : Set (Vec d)} (hU : IsOpen U)
    (hUfinite : volume U ≠ ∞)
    {p q : ℝ≥0} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hd : 0 < d)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (d : ℝ)⁻¹) (u : H10Function U) :
    eLpNorm u.toH1Function.toFun q (volume.restrict U) ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Vec d)) p : ℝ≥0∞) *
        (volume U ^ ((p : ℝ)⁻¹ - (2 : ℝ)⁻¹) *
          ∑ i : Fin d, eLpNorm (fun x => u.toH1Function.grad x i) 2 (volume.restrict U)) := by
  let μ := volume.restrict U
  let C := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Vec d)) p : ℝ≥0∞) *
    volume U ^ ((p : ℝ)⁻¹ - (2 : ℝ)⁻¹)
  have hexp : 0 ≤ (p : ℝ)⁻¹ - (2 : ℝ)⁻¹ := by
    exact sub_nonneg.mpr (inv_anti₀ (by exact_mod_cast zero_lt_one.trans_le hp)
      (by exact_mod_cast hp2))
  have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hexp hUfinite)
  let g (i : Fin d) := eLpNorm (fun x => u.toH1Function.grad x i) 2 μ
  let D (n : ℕ) (i : Fin d) := eLpNorm
    (fun x => (fderiv ℝ (u.approx n) x) (basisVec i) - u.toH1Function.grad x i) 2 μ
  have hseq (n : ℕ) (i : Fin d) :
      eLpNorm (fun x => (fderiv ℝ (u.approx n) x) (basisVec i)) 2 μ ≤ g i + D n i := by
    convert eLpNorm_add_le (μ := μ) (p := 2)
      (f := fun x => u.toH1Function.grad x i)
      (g := fun x => (fderiv ℝ (u.approx n) x) (basisVec i) - u.toH1Function.grad x i)
      (by norm_num) using 2
    funext x
    simp only [Pi.add_apply, add_sub_cancel]
  have hb (n : ℕ) : eLpNorm (u.approx n) q μ ≤ C * ∑ i, (g i + D n i) := by
    have h := containment_sobolev_smooth hU hp hp2 hd hpq
      (u.approx_smooth n) (u.approx_hasCompactSupport n) (u.approx_support_subset n)
    rw [← mul_assoc] at h
    refine h.trans ?_
    gcongr
    exact hseq n _
  have hlim : Tendsto (fun n => C * ∑ i, (g i + D n i)) atTop (𝓝 (C * ∑ i, g i)) := by
    apply ENNReal.Tendsto.const_mul _ (Or.inr hC)
    apply tendsto_finsetSum
    intro i _
    simpa only [add_zero] using tendsto_const_nhds.add (u.tendsto_approx_grad i)
  rw [← mul_assoc]
  apply le_of_forall_gt_imp_ge_of_dense
  intro B hB
  have hevent := (tendsto_order.1 hlim).2 B hB
  exact eLpNorm_le_of_tendstoInMeasure (hevent.mono fun n hn => (hb n).trans hn.le)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) u.tendsto_approx)
    (fun n => (u.approx_smooth n).continuous.aestronglyMeasurable)

/-- On a bounded open set the zero-trace Sobolev gain uses a dimension-only
constant and the subcritical exponent (2d/(d-1)), including (d=2). -/
theorem containment_sobolev_gain (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ≥0, ∀ {U : Set (Vec d)}, IsOpen U → volume U ≠ ∞ →
      ∀ u : H10Function U,
        eLpNorm u.toH1Function.toFun (ENNReal.ofReal (2 * d / (d - 1))) (volume.restrict U) ≤
          C * (volume U ^ ((2 * (d : ℝ))⁻¹) *
            eLpNorm (fun x => vecNorm (u.toH1Function.grad x)) 2 (volume.restrict U)) := by
  let p : ℝ≥0 := 2 * d / (d + 1)
  let q : ℝ≥0 := 2 * d / (d - 1)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hdp : 0 < (d : ℝ) + 1 := by positivity
  have hdm : (1 : ℝ≥0) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hp : (p : ℝ) = 2 * d / (d + 1) := by simp [p]
  have hq : (q : ℝ) = 2 * d / (d - 1) := by
    simp only [q, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
      NNReal.coe_sub hdm, NNReal.coe_one]
  have hp1 : 1 ≤ p := by
    change (1 : ℝ) ≤ (p : ℝ)
    rw [hp, le_div_iff₀ hdp]
    linarith
  have hp2 : p ≤ 2 := by
    change (p : ℝ) ≤ 2
    rw [hp, div_le_iff₀ hdp]
    linarith
  have hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (d : ℝ)⁻¹ := by
    rw [hp, hq, inv_div, inv_div]
    field_simp
    ring
  have hexp : (p : ℝ)⁻¹ - (2 : ℝ)⁻¹ = (2 * (d : ℝ))⁻¹ := by
    rw [hp, inv_div]
    field_simp
    ring
  refine ⟨SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Vec d)) p * d, ?_⟩
  intro U hU hUfinite u
  have h := containment_sobolev_h10 hU hUfinite hp1 hp2 (by omega) hpq u
  rw [hexp] at h
  have hq' : ENNReal.ofReal (2 * (d : ℝ) / (d - 1)) = q := by
    rw [← hq, ENNReal.ofReal_coe_nnreal]
  rw [hq']
  refine h.trans ?_
  have hi (i : Fin d) :
      eLpNorm (fun x => u.toH1Function.grad x i) 2 (volume.restrict U) ≤
        eLpNorm (fun x => vecNorm (u.toH1Function.grad x)) 2 (volume.restrict U) := by
    apply eLpNorm_mono_real (u.toH1Function.gradMemL2 i).aestronglyMeasurable
    intro x
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (vecNorm_nonneg _)).1
    rw [sq_abs, vecNorm_sq_eq_vecNormSq, pow_two]
    exact Finset.single_le_sum (f := fun j => u.toH1Function.grad x j * u.toH1Function.grad x j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hi i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  rw [show ∀ (a b c e : ℝ≥0∞), a * b * (c * e) = a * (c * (b * e)) from
    fun _ _ _ _ => by ac_rfl]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hsum)

end SpontaneousStochasticity.Contain
