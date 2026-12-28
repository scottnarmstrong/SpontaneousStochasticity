module

public import SpontaneousStochasticity.BlockExpansion.FluxTest.Interface
import SpontaneousStochasticity.BlockExpansion.FluxTest.Joint
import Homogenization.Sobolev.CubeEmbedding.LimitFiniteP
import Homogenization.Sobolev.W1p.FiniteMeasureDowngrade
import SpontaneousStochasticity.FractionalNecas.OpenCube
import SpontaneousStochasticity.Trace.Density

/-! # Gradient control of all subcritical conjugate norms on the unit cube -/

public section

namespace SpontaneousStochasticity.BlockExpansion.FluxTest

open MeasureTheory Homogenization Filter Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace Topology Pointwise NNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

local notation "Q" => openCube (0 : Vec d) 1
local instance : IsProbabilityMeasure (volumeMeasureOn Q) := unit_prob

theorem lower (hd : 2 ≤ d) {p : ℝ} (hp : 2 * d / ((d : ℝ) + 2) < p) : 1 < p := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact lt_of_le_of_lt ((le_div_iff₀ (by positivity)).2 (by linarith)) hp

private theorem exponents (hd : 2 ≤ d) {p : ℝ} (hp : 2 * d / ((d : ℝ) + 2) < p)
    (hp' : p < 2) :
    ∃ a s : FiniteLpExponent, a.exponent.toReal < d ∧ a.exponent ≤ 2 ∧
      s.exponent.toReal⁻¹ = a.exponent.toReal⁻¹ - (d : ℝ)⁻¹ ∧
      s.exponent = ENNReal.ofReal (p / (p - 1)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hp1 := lower hd hp
  have hp0 : 0 < p := by linarith
  have hp2 := (div_lt_iff₀ (by positivity)).1 hp
  let t := p / (p - 1)
  have ht : 1 < t := (lt_div_iff₀ (by linarith)).2 (by linarith)
  let r := t⁻¹ + (d : ℝ)⁻¹
  have hr : r < 1 := by
    unfold r t
    rw [inv_div]
    field_simp
    linarith
  have hr' : 1 / 2 < r := by
    unfold r t
    rw [inv_div]
    field_simp
    linarith
  have h1 : 1 < r⁻¹ := (one_lt_inv₀ (by linarith)).2 hr
  have h2 : r⁻¹ < 2 := (inv_lt_comm₀ (by linarith) (by norm_num)).2 (by simpa using hr')
  let a : FiniteLpExponent := ⟨ENNReal.ofReal r⁻¹, by simpa using h1, ENNReal.ofReal_lt_top⟩
  let s : FiniteLpExponent := ⟨ENNReal.ofReal t, by simpa using ht, ENNReal.ofReal_lt_top⟩
  have ha : a.exponent.toReal = r⁻¹ := ENNReal.toReal_ofReal (by linarith)
  have hs : s.exponent.toReal = t := ENNReal.toReal_ofReal (by linarith)
  refine ⟨a, s, ha.trans_lt (lt_of_lt_of_le h2 hd'), ?_, ?_, rfl⟩
  · simpa only [a, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h2.le
  · rw [ha, hs, inv_inv, show r = t⁻¹ + (d : ℝ)⁻¹ from rfl, add_sub_cancel_right]

private theorem embedding (hd : 0 < d) {a s : FiniteLpExponent}
    (hpd : a.exponent.toReal < d) (hp₂ : a.exponent ≤ 2)
    (hps : s.exponent.toReal⁻¹ = a.exponent.toReal⁻¹ - (d : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ v : H1Function Q,
      eLpNorm v.toFun s.exponent (volumeMeasureOn Q) ≤
        (C : ℝ≥0∞) * ((∑ i, eLpNorm (fun x => v.grad x i) a.exponent (volumeMeasureOn Q)) +
          eLpNorm v.toFun a.exponent (volumeMeasureOn Q)) := by
  obtain ⟨C, _, hC⟩ := cubeSobolevEmbedding_finiteLp hd a hpd
  refine ⟨C, ?_⟩
  rw [FractionalNecas.necas_cube_eq_axisCube]
  intro v
  let _ : IsFiniteMeasure (volumeMeasureOn (axisCube (FractionalNecas.necasCubeCorner (0 : Vec d) 1) 1)) :=
    (isOpenBoundedConvexDomain_axisCube _ _).isFiniteMeasure_restrict_volume
  simpa only [inv_one, ENNReal.ofReal_one, one_mul, H1Function.toW1pOfExponentLETwo_toFun,
    H1Function.toW1pOfExponentLETwo_grad] using
    hC s hps _ 1 zero_lt_one (v.toW1pOfExponentLETwo a hp₂)

private theorem centered_L2 :
    ∃ K : ℝ≥0, ∀ w : H1Function Q,
      eLpNorm w.toMeanZero.toH1Function.toFun 2 (volumeMeasureOn Q) ≤
        (K : ℝ≥0∞) * eLpNorm (hilbertifyVecField w.grad) 2 (volumeMeasureOn Q) := by
  let hC := h1CoerciveEstimate_of_isOpenBoundedConvexDomain (Trace.trace_openCube_domain (0 : Vec d) 1)
  refine ⟨⟨hC.constant, hC.constant_nonneg⟩, fun w => ?_⟩
  have h := (hC.bound_subAverage w).trans (mul_le_mul_of_nonneg_left
    w.norm_gradToVectorL2_le_norm_gradToHilbertVectorL2 hC.constant_nonneg)
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul hC.constant_nonneg, H1MeanZeroFunction.valueL2Norm, ofReal_norm,
    ofReal_norm, Lp.enorm_def, Lp.enorm_def] at he
  rw [← eLpNorm_congr_ae w.toMeanZero.toH1Function.coeFn_toScalarL2,
    ← eLpNorm_congr_ae w.coeFn_gradToHilbertVectorL2]
  have hk := @ENNReal.ofReal_coe_nnreal (⟨hC.constant, hC.constant_nonneg⟩ : ℝ≥0)
  change ENNReal.ofReal hC.constant = _ at hk
  rw [hk] at he
  exact he

/-- Sobolev–Poincaré at the conjugate exponent, also in dimension two. -/
theorem sobolev (hd : 2 ≤ d) {p : ℝ} (hp : 2 * d / ((d : ℝ) + 2) < p)
    (hp' : p < 2) :
    ∃ B : ℝ≥0, ∀ w : H1Function Q,
      eLpNorm (fun x => w x - integralAverage Q w) (ENNReal.ofReal (p / (p - 1)))
        (volumeMeasureOn Q) ≤
      (B : ℝ≥0∞) * eLpNorm (hilbertifyVecField w.grad) 2 (volumeMeasureOn Q) := by
  obtain ⟨a, s, hpd, ha, hps, hs⟩ := exponents hd hp hp'
  obtain ⟨C, hC⟩ := embedding (by omega) hpd ha hps
  obtain ⟨K, hK⟩ := centered_L2 (d := d)
  refine ⟨C * (d + K), fun w => ?_⟩
  let v := w.toMeanZero.toH1Function
  have hv : v.toFun = fun x => w x - integralAverage Q w := funext w.toMeanZero_apply
  have hg (i : Fin d) : eLpNorm (fun x => v.grad x i) a.exponent (volumeMeasureOn Q) ≤
      eLpNorm (hilbertifyVecField w.grad) 2 (volumeMeasureOn Q) := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le ha).trans
      (eLpNorm_mono (v.gradMemL2 i).aestronglyMeasurable fun x => ?_)
    rw [show v.grad x = w.grad x from w.toMeanZero_grad x, Real.norm_eq_abs]
    exact HilbertVec.abs_apply_le_norm (HilbertVec.ofVec (w.grad x)) i
  rw [← hs, ← hv]
  refine (hC v).trans ?_
  push_cast
  rw [mul_assoc, add_mul]
  exact mul_le_mul_right (add_le_add (by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hg i))
    ((eLpNorm_le_eLpNorm_of_exponent_le ha).trans (hK w))) _

end SpontaneousStochasticity.BlockExpansion.FluxTest
