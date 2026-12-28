module

public import SpontaneousStochasticity.Pairing.Basic
public import SpontaneousStochasticity.Trace.HolderLift
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.LocalScaledDatumEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! # Hölder bounds and lifts for normalized solutions -/

public section

namespace SpontaneousStochasticity.Pairing

open Homogenization MeasureTheory Set
open scoped ENNReal NNReal

variable {d : ℕ} {U : Set (Vec d)}

private theorem real_holder_bound {E : Type*} [NormedAddCommGroup E]
    {f : Vec d → E} {α a : ℝ} (ha : 0 < a)
    (h : ENNReal.ofReal a * pairingHolderSeminormOn U α f ≤ 1) :
    ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ a⁻¹ * euclideanDist x y ^ α := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simpa only [sub_self, norm_zero] using
      mul_nonneg (inv_nonneg.mpr ha.le) (Real.rpow_nonneg (euclideanDist_nonneg x x) α)
  have he : 0 < euclideanDist x y :=
    lt_of_le_of_ne (euclideanDist_nonneg _ _) (Ne.symm (mt euclideanDist_eq_zero_iff.mp hxy))
  have hp := Real.rpow_pos_of_pos he α
  have hquot : ENNReal.ofReal (‖f x - f y‖ / euclideanDist x y ^ α) ≤
      pairingHolderSeminormOn U α f :=
    le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hxy le_rfl))))
  have hh : ENNReal.ofReal a * ENNReal.ofReal (‖f x - f y‖ / euclideanDist x y ^ α) ≤ 1 :=
    le_trans (by gcongr) h
  rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one,
    ← mul_div_assoc, div_le_iff₀ hp, one_mul] at hh
  rw [inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
  exact hh

private theorem extend_pairingHolderBound {E : Type*} [NormedAddCommGroup E]
    {f : Vec d → E} {α K : ℝ} (hα : 0 ≤ α) (hf : ContinuousOn f (closure U))
    (h : ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ K * euclideanDist x y ^ α) :
    ∀ x ∈ closure U, ∀ y ∈ closure U, ‖f x - f y‖ ≤ K * euclideanDist x y ^ α := by
  have hd : Continuous (fun p : Vec d × Vec d => euclideanDist p.1 p.2) := by
    simp only [euclideanDist_eq_norm_sub_ofVec]
    exact (((HilbertVec.continuousLinearEquivVec d).symm.continuous.comp continuous_fst).sub
      ((HilbertVec.continuousLinearEquivVec d).symm.continuous.comp continuous_snd)).norm
  have hg : Continuous (fun p : Vec d × Vec d => K * euclideanDist p.1 p.2 ^ α) :=
    continuous_const.mul (hd.rpow_const (fun _ => Or.inr hα))
  intro x hx y hy
  have h₁ (x' : Vec d) (hx' : x' ∈ U) :
      ‖f x' - f y‖ ≤ K * euclideanDist x' y ^ α :=
    le_on_closure (h x' hx') (continuousOn_const.sub hf).norm
      (hg.comp (continuous_const.prodMk continuous_id)).continuousOn hy
  exact le_on_closure h₁ (hf.sub continuousOn_const).norm
    (hg.comp (continuous_id.prodMk continuous_const)).continuousOn hx

/-- Each term of the original normalization bounds the corresponding closed-cube
Hölder difference. -/
theorem localPairingSolution_holderBounds {r : ℤ} {β ν s : ℝ}
    (hβ : β ≤ 1) (hs : 0 < s) {k : PairingSkewField U} {u : H1Function U} {F : Vec d → Vec d}
    (h : IsLocalPairingSolution r β ν s k u F) :
    (∀ x ∈ closure U, ∀ y ∈ closure U,
      ‖u.toFun x - u.toFun y‖ ≤
        ((3 : ℝ) ^ (-β * (r : ℝ)))⁻¹ * euclideanDist x y ^ (1 - β)) ∧
    (∀ x ∈ closure U, ∀ y ∈ closure U,
      ‖HilbertVec.ofVec (F x) - HilbertVec.ofVec (F y)‖ ≤
        (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (r : ℝ)))⁻¹ * euclideanDist x y ^ (1 - β)) := by
  have hn := h.2.2.1
  unfold holderPairNorm at hn
  have hn₁ := (le_add_right (le_refl (_ : ℝ≥0∞))).trans hn
  have hn₂ := (le_add_left (le_refl (_ : ℝ≥0∞))).trans hn
  refine ⟨extend_pairingHolderBound (sub_nonneg.mpr hβ) h.1
    (real_holder_bound (by positivity) hn₁), ?_⟩
  have hF : ContinuousOn (HilbertVec.ofVec ∘ F) (closure U) :=
    (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp_continuousOn h.2.1
  exact extend_pairingHolderBound (sub_nonneg.mpr hβ) hF
    (real_holder_bound (by positivity) hn₂)

private theorem pairing_holderOnWith_of_dist {E : Type*} [PseudoMetricSpace E]
    {K α : ℝ≥0} {f : Vec d → E} {V : Set (Vec d)}
    (h : ∀ x ∈ V, ∀ y ∈ V, dist (f x) (f y) ≤ (K : ℝ) * dist x y ^ (α : ℝ)) :
    HolderOnWith K α f V := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

private theorem pairing_potential_holderOnWith {r : ℤ} {β ν s : ℝ}
    (hβ : β < 1 / 2) (hs : 0 < s) {k : PairingSkewField U} {u : H1Function U} {F : Vec d → Vec d}
    (h : IsLocalPairingSolution r β ν s k u F) :
    HolderOnWith (⟨((3 : ℝ) ^ (-β * (r : ℝ)))⁻¹ * (d : ℝ) ^ (1 - β), by positivity⟩)
      (⟨1 - β, by linarith⟩ : ℝ≥0) u.toFun (closure U) := by
  have hsup : Algsuperdiff.Section4.Support.HolderSeminormBoundOn (closure U) (1 - β)
      (((3 : ℝ) ^ (-β * (r : ℝ)))⁻¹ * (d : ℝ) ^ (1 - β)) u.toFun := by
    have hb := (localPairingSolution_holderBounds (by linarith : β ≤ 1) hs h).1
    intro x hx y hy
    have he : euclideanDist x y ≤ (d : ℝ) * ‖x - y‖ := by
      rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
      exact HilbertVec.norm_ofVec_le_mul_norm _
    have hn : 0 ≤ (1 - β : ℝ) := by linarith
    have hr := Real.rpow_le_rpow (euclideanDist_nonneg _ _) he hn
    have hd : 0 ≤ (d : ℝ) := by positivity
    have hk : 0 ≤ ((3 : ℝ) ^ (-β * (r : ℝ)))⁻¹ := by positivity
    rw [Real.mul_rpow hd (norm_nonneg _)] at hr
    change ‖u.toFun x - u.toFun y‖ ≤ _ * ‖x - y‖ ^ (1 - β)
    rw [mul_assoc]
    exact (hb x hx y hy).trans (mul_le_mul_of_nonneg_left hr hk)
  apply pairing_holderOnWith_of_dist
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm]
  exact hsup x hx y hy

/-- The direct boundary lift gives an energy bound independent
of the cube center, coefficient and particular admissible solution. -/
theorem exists_localPairing_traceLift (r : ℤ) {β ν s : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : β < 1 / 2) (hs : 0 < s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : Vec d)
      {k : PairingSkewField (openCube z ((3 : ℝ) ^ (r + 1)))}
      {u : H1Function (openCube z ((3 : ℝ) ^ (r + 1)))} {F : Vec d → Vec d},
      IsLocalPairingSolution r β ν s k u F →
      ∃ v : H1Function (openCube z ((3 : ℝ) ^ (r + 1))),
        ContinuousOn v.toFun (closure (openCube z ((3 : ℝ) ^ (r + 1)))) ∧
        EqOn v.toFun u.toFun (closure (openCube z ((3 : ℝ) ^ (r + 1))) \ openCube z ((3 : ℝ) ^ (r + 1))) ∧
        ‖v.gradToHilbertVectorL2‖ ≤ B ∧
        MemH10 (openCube z ((3 : ℝ) ^ (r + 1))) (fun x => u.toFun x - v.toFun x) := by
  let α : ℝ≥0 := ⟨1 - β, by linarith⟩
  let K : ℝ≥0 := ⟨((3 : ℝ) ^ (-β * (r : ℝ)))⁻¹ * (d : ℝ) ^ (1 - β), by positivity⟩
  obtain ⟨C, hC, hLift⟩ := Trace.exists_trace_openCube_holder_lift d
    (r := (3 : ℝ) ^ (r + 1)) (by positivity) (α := α)
      (by change (1 / 2 : ℝ) < 1 - β; linarith)
      (by exact_mod_cast (show (α : ℝ) ≤ 1 from sub_le_self _ hβ₀))
  let D := ENNReal.ofReal (d : ℝ) * (C * K)
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hC ENNReal.coe_ne_top)
  refine ⟨D.toReal, ENNReal.toReal_nonneg, fun z k u F hu => ?_⟩
  obtain ⟨v, hvc, hve, hvE, hrem⟩ := hLift z K u.toFun (pairing_potential_holderOnWith hβ hs hu)
  refine ⟨v, hvc, hve, ?_, hrem u (Filter.EventuallyEq.rfl)⟩
  have hm := memHilbertVectorL2_hilbertifyVecField v.grad_memVectorL2
  have hE := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => HilbertVec.norm_ofVec_le_mul_norm (v.grad x)) 2
  rw [CubeCalderonZygmund.eLpNorm_hilbertify_grad_two_eq_ofReal_norm_gradToHilbertVectorL2] at hE
  have hh : ENNReal.ofReal ‖v.gradToHilbertVectorL2‖ ≤ D :=
    hE.trans (by dsimp [D]; gcongr)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hD hh

end SpontaneousStochasticity.Pairing
