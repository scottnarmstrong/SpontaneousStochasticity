module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.W1p.FiniteMeasureDowngrade
import Homogenization.Sobolev.Foundations.PoincareW1p.Dilation
import Homogenization.Sobolev.Foundations.PoincareW1p.Translation
import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import Homogenization.Sobolev.CubeEmbedding.LimitFiniteP

/-! # Sobolev and Poincaré estimates on level sets of cube functions -/

public section

namespace SpontaneousStochasticity.UniformRates.Oscillation

open Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

open scoped Pointwise

private theorem cube_axis (x : Vec d) (r : ℝ) :
    openCube x r = axisCube (fun i => x i - r / 2) r := by
  unfold openCube axisCube
  congr 1
  funext i
  congr 1
  ring

theorem cube_domain (x : Vec d) (r : ℝ) : IsOpenBoundedConvexDomain (openCube x r) := by
  rw [cube_axis]
  exact isOpenBoundedConvexDomain_axisCube _ _

private theorem scaled_poincare [NeZero d] {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ u : W1pFunction (axisCube z r) (ENNReal.ofReal p),
        u.subAverageLpSeminorm ≤ C * r * u.gradientCoordLpSeminormSum := by
  obtain ⟨C, hC, h⟩ :=
    W1pFunction.exists_subAverage_poincare_constant_of_isOpenBoundedConvexDomain
      (isOpenBoundedConvexDomain_axisCube (0 : Vec d) 1) hp
  refine ⟨C, hC, fun z r hr => ?_⟩
  have hdil : ∀ u : W1pFunction (r • axisCube (0 : Vec d) 1) (ENNReal.ofReal p),
      u.subAverageLpSeminorm ≤ C * r * u.gradientCoordLpSeminormSum := by
    intro u
    have hu := h (u.unscale hr)
    rw [W1pFunction.subAverageLpSeminorm_unscale_eq hr ENNReal.ofReal_ne_top,
      W1pFunction.gradientCoordLpSeminormSum_unscale_eq hr ENNReal.ofReal_ne_top] at hu
    apply (mul_le_mul_iff_right₀
      (W1pFunction.dilationLpFactor_pos d (ENNReal.ofReal p) (inv_pos.mpr hr))).mp
    exact hu.trans_eq (by ring)
  intro u
  have he : translateSet (-z) (axisCube z r) = r • axisCube (0 : Vec d) 1 := by
    rw [axisCube_eq_translateSet_smul z r hr, translateSet_translateSet]
    simp
  rw [← he] at hdil
  simpa only [W1pFunction.subAverageLpSeminorm_translate_eq,
    W1pFunction.gradientCoordLpSeminormSum_translate_eq] using hdil (u.translate (-z))

private theorem lower_norm {U T : Set (Vec d)} (hT : MeasurableSet T) (hTU : T ⊆ U)
    (q : FiniteLpExponent) {f : Vec d → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ x ∈ T, a ≤ |f x|) :
    ENNReal.ofReal a * volume T ^ (1 / q.exponent.toReal) ≤
      eLpNorm f q.exponent (volume.restrict U) := by
  have h := eLpNorm_mono_measure (p := q.exponent) f
    (Measure.restrict_mono hTU (le_refl volume))
  refine le_trans ?_ h
  have hle : eLpNorm (fun _ => a) q.exponent (volume.restrict T) ≤
      eLpNorm f q.exponent (volume.restrict T) := by
    apply eLpNorm_mono_ae aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem hT] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg ha] using hf x hx
  rwa [eLpNorm_const' _ (zero_lt_one.trans q.one_lt).ne' q.lt_top.ne,
    Real.enorm_eq_ofReal ha, Measure.restrict_apply_univ] at hle

private theorem choose_exponents (hd : 2 ≤ d) :
    ∃ p q : ℝ, 1 < p ∧ p ≤ 2 ∧ p < d ∧ 1 < q ∧
      q⁻¹ = p⁻¹ - (d : ℝ)⁻¹ ∧
      (1 / p - 1 / 2) * 2 = (d : ℝ)⁻¹ ∧
      (1 / q) * 2 = ((d - 1 : ℕ) : ℝ) / d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0 : ℝ) < d := by linarith
  have h1 : (0 : ℝ) < d - 1 := by linarith
  refine ⟨2 * d / (d + 1), 2 * d / (d - 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
  · rw [lt_div_iff₀ h1]; linarith
  · field_simp; ring
  · field_simp; ring
  · rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    field_simp

private def exponent {p : ℝ} (hp : 1 < p) : FiniteLpExponent where
  exponent := ENNReal.ofReal p
  one_lt := by rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  lt_top := ENNReal.ofReal_lt_top

private theorem exponent_real {p : ℝ} (hp : 1 < p) :
    (exponent hp).exponent.toReal = p := ENNReal.toReal_ofReal (by linarith)

/-- A level set bound after subtracting the mean. The two exponents give a
gain of one dimension in the squared norm and in the support estimate. -/
theorem centered_sobolev (hd : 2 ≤ d) :
    ∃ p : FiniteLpExponent, p.exponent ≤ 2 ∧
      (1 / p.exponent.toReal - 1 / 2) * 2 = (d : ℝ)⁻¹ ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (r : ℝ), 0 < r →
      ∀ u : H1Function (openCube x r), ∃ m : ℝ,
      ∀ T : Set (Vec d), MeasurableSet T → T ⊆ openCube x r →
      ∀ a : ℝ, 0 ≤ a → (∀ y ∈ T, a ≤ |u.toFun y - m|) →
        a ^ 2 * (volume T).toReal ^ (((d - 1 : ℕ) : ℝ) / d) ≤
          (C * ∑ i : Fin d, (eLpNorm (fun y => u.grad y i) p.exponent
            (volume.restrict (openCube x r))).toReal) ^ 2 := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨p,q,hp,hp2,hpd,hq,hrel,hp',hq'⟩ := choose_exponents hd
  have hpE : (exponent hp).exponent ≤ 2 := by
    change ENNReal.ofReal p ≤ 2
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp2
  obtain ⟨P,hP,hpoi⟩ := scaled_poincare (d := d) hp
  obtain ⟨C,hC,hemb⟩ := cubeSobolevEmbedding_finiteLp (d := d) (by omega)
    (exponent hp) (by rwa [exponent_real])
  specialize hemb (exponent hq) (by rwa [exponent_real, exponent_real])
  refine ⟨exponent hp, hpE, by rwa [exponent_real], (C : ℝ) * (1 + P),
    by positivity, fun x r hr => ?_⟩
  rw [cube_axis]
  generalize (fun i => x i - r / 2) = z
  intro u
  let U := axisCube z r
  let μ := volumeMeasureOn U
  let v := u.subAverage
  let m := integralAverage U u.toFun
  have hv : v.toFun = fun y => u.toFun y - m := funext (H1Function.subAverage_apply u)
  have hg : v.grad = u.grad := funext (H1Function.grad_subAverage u)
  refine ⟨m, fun T hT hTU a ha hf => ?_⟩
  have hl := lower_norm hT hTU (exponent hq) ha (f := v.toFun) (by rwa [hv])
  have he := hemb z r hr (v.toW1pOfExponentLETwo (exponent hp) hpE)
  simp only [H1Function.toW1pOfExponentLETwo_toFun,
    H1Function.toW1pOfExponentLETwo_grad, hg] at he
  let G (i : Fin d) := eLpNorm (fun y => u.grad y i) (exponent hp).exponent μ
  let V := eLpNorm v.toFun (exponent hp).exponent μ
  have hG (i : Fin d) : G i ≠ ∞ := ((u.gradMemL2 i).mono_exponent hpE).eLpNorm_lt_top.ne
  have hs : ∑ i, G i ≠ ∞ := (ENNReal.sum_lt_top.2 fun i _ => (hG i).lt_top).ne
  have ht : ENNReal.ofReal r⁻¹ * V ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (v.memL2.mono_exponent hpE).eLpNorm_lt_top.ne
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.mpr ⟨hs,ht⟩)) (hl.trans he)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ← ENNReal.toReal_rpow,
    exponent_real, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add hs ht,
    ENNReal.toReal_sum (fun i _ => hG i), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ r⁻¹)] at h
  have hpo : V.toReal ≤ P * r * ∑ i, (G i).toReal := by
    unfold V
    rw [hv]
    exact hpoi z r hr (u.toW1pOfExponentLETwo (exponent hp) hpE)
  have haux : r⁻¹ * V.toReal ≤ P * ∑ i, (G i).toReal := by
    rw [inv_mul_le_iff₀ hr]
    exact hpo.trans_eq (by ring)
  have hfin : a * (volume T).toReal ^ (1 / q) ≤
      C * (1 + P) * ∑ i, (G i).toReal := by
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl haux)
      (by positivity : (0 : ℝ) ≤ C)).trans_eq ?_)
    ring
  rw [← hq', Real.rpow_mul (by positivity), Real.rpow_two, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hfin 2

end SpontaneousStochasticity.UniformRates.Oscillation
