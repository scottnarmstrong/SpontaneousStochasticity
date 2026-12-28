module

public import SpontaneousStochasticity.BlockExpansion.ConditionalGradient.Flux
public import SpontaneousStochasticity.BlockExpansion.ConditionalGradient.Versions
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.HolderCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The quadratic flux remainder in Proposition 5.1 -/

@[expose] public section
noncomputable section

namespace SpontaneousStochasticity.BlockExpansion.ConditionalGradient

open MeasureTheory Homogenization Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

open Algsuperdiff.Section3.Cutoff Pairing Perturb Book.Ch02

variable (b : Expansion hP) {β C : ℝ} {ζ : Vec d → ℝ}

lemma width : 1 ≤ (b.h : ℝ) := by exact_mod_cast b.lower

lemma kernel_cube : cube (0 : Vec d) b.m ⊆ b.Q 3 := by
  simpa only [add_zero] using nested (d := d) b.m (by norm_num : (0 : ℤ) ≤ 3)

lemma increment_smooth (ω : ShellSequence d) : ContDiff ℝ 2 (b.H ω) := by
  unfold Expansion.H increment Blocks.normalizedUpperBlock
  apply ContDiff.const_smul
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [finiteShellIncrement_apply_entry]
  exact ContDiff.sum fun k _ => contDiff_pi.mp (contDiff_pi.mp ((ω k).contDiff_two) i) j

lemma increment_skew (ω : ShellSequence d) (x : Vec d) : (b.H ω x).transpose = -b.H ω x := by
  unfold Expansion.H increment Blocks.normalizedUpperBlock
  rw [Matrix.transpose_smul, finiteShellIncrement_skew, smul_neg]

abbrev valSize (ω : ShellSequence d) :=
  eLpNorm (fun x => matrixOperatorNorm (b.H ω x)) ∞ (volume.restrict (cube 0 b.m))

abbrev derSize := derivativeSize hP b.ν b.m b.h (cube 0 b.m)

lemma operator_bound (ω : ShellSequence d) : ‖H b ω‖ₑ ≤ valSize b ω := by
  let f := fun x => matrixOperatorNorm (b.H ω x)
  let V := cube (0 : Vec d) b.m
  let K := valSize b ω
  have hc : Continuous (fun x => ‖f x‖ₑ) :=
    (ShellField.continuous_matrixOperatorNorm.comp (increment_smooth b ω).continuous).enorm
  have he : (fun x => min ‖f x‖ₑ K) =ᵐ[volume.restrict V] (fun x => ‖f x‖ₑ) := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict V)] with x hx
    exact min_eq_left (hx.trans eLpNormEssSup_le_eLpNorm_top)
  have hz : (0 : Vec d) ∈ V := by
    rw [show V = Metric.ball 0 ((3 : ℝ)^b.m / 2) from
      Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have hh := Measure.eqOn_open_of_ae_eq he (open_cube _ _) (hc.min continuous_const).continuousOn
    hc.continuousOn hz
  have hl := min_eq_left_iff.mp hh
  rw [← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ f 0 from norm_nonneg (H b ω))] at hl
  rw [← ofReal_norm]
  exact hl

lemma factor_finite {a : ℝ} {x : ℝ≥0∞} (ha : 0 < a) (h : ENNReal.ofReal a * x < ∞) :
    x < ∞ := by
  rcases ENNReal.mul_lt_top_iff.mp h with h | h | h
  · exact h.2
  · exact ((ENNReal.ofReal_pos.mpr ha).ne' h).elim
  · rw [h]; exact ENNReal.zero_lt_top

abbrev raw (β : ℝ) := b.Y β 3 b.w b.dw (b.load b.v)

def Comm (ζ : Vec d → ℝ) (C : ℝ) : Prop :=
  ∀ (m : ℤ) (β : ℝ), 0 ≤ β → β ≤ 1/4 →
    ∀ H : Vec d → Mat d, ContDiff ℝ 2 H → (∀ x, (H x).transpose = -H x) →
    ∀ u : H1Function (cube (0 : Vec d) (m+1)),
      pairingHolderSeminormOn (closure (cube 0 (m+1))) (1-β) u.toFun < ∞ →
      let g := smooth ζ m u.grad 0
      ‖smooth ζ m (fun y => matVecMul (H y) (u.grad y)) 0 -
        HilbertVec.ofVec (matVecMul (H 0) g.toVec)‖ₑ ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ m) *
          eLpNorm (fun y => ShellField.matrixDerivativeNorm (fderiv ℝ H y)) ∞
            (volume.restrict (cube 0 m)) *
          (ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
            pairingHolderSeminormOn (cube 0 m) (1-β) u.toFun)

lemma comm_of_skew (hk : smoothSkewStmt) (hd : 2 ≤ d) (hζ : IsKernel ζ) :
    ∃ C, 0 < C ∧ Comm ζ C := by
  obtain ⟨C,hC,h⟩ := hk d hd ζ hζ
  refine ⟨C,hC,fun m β h₀ h₁ H hh hs u hu => ?_⟩
  have he := (h m 1 0 β h₀ h₁ H hh hs).2
  have hi : cube (0 : Vec d) m ⊆ cube 0 (m+1) := by
    simpa only [add_zero] using nested (d := d) m (by norm_num : (0 : ℤ) ≤ 1)
  exact (he u hu 0 hi).2

/-- The commutator on the difference of the two potentials is bounded by the
derivative gauge times the local size on the larger cube. -/
lemma comm_bound (hk : Comm ζ C) (hC : 0 < C) (h₀ : 0 ≤ β) (h₁ : β ≤ 1/4)
    (ω : ShellSequence d) (hw : Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (b.load b.v ω))
    (hf : raw b β ω < ∞) :
    ‖b.newFlux ζ b.dw ω - H b ω (smooth ζ b.m (b.dw ω) 0)‖ₑ ≤
      ENNReal.ofReal C * (derSize b ω * raw b β ω) := by
  obtain ⟨u,hu,hg,_⟩ := exact_solution (restrict_solution hw (open_cube _ _)
    (nested b.m (by norm_num : (1 : ℤ) ≤ 5)))
  have hy : ENNReal.ofReal ((3 : ℝ) ^ (-β * (b.m : ℝ))) *
      pairingHolderSeminormOn (b.Q 3) (1-β) (b.w ω) ≤ raw b β ω :=
    le_add_left (le_add_right le_rfl)
  have hs : pairingHolderSeminormOn (closure (b.Q 1)) (1-β) u.toFun < ∞ := by
    rw [hu]
    exact (perturb_holder_mono (inner b.m (by norm_num : (1 : ℤ) < 3))).trans_lt
      (factor_finite (by positivity) (hy.trans_lt hf))
  have he := hk _ _ h₀ h₁ _ (increment_smooth b ω) (increment_skew b ω) u hs
  dsimp only at he
  rw [hu, hg, ENNReal.ofReal_mul hC.le, mul_assoc (ENNReal.ofReal C), mul_assoc (ENNReal.ofReal C)] at he
  refine he.trans (mul_le_mul_right ?_ _)
  apply mul_le_mul'
  · unfold derSize derivativeSize Interfaces.Blocksetup.forcingHolderGauge
    rw [inv_one, ENNReal.ofReal_one, one_mul]
    exact le_add_right le_rfl
  · exact (mul_le_mul_right (perturb_holder_mono (kernel_cube b)) _).trans hy

abbrev T (ζ : Vec d → ℝ) := b.newFlux ζ b.dw - b.quadratic
abbrev err (ζ : Vec d → ℝ) (ω : ShellSequence d) := smooth ζ b.m (b.dw ω) 0 - b.q ω

lemma remainder_bound (hk : Comm ζ C) (hC : 0 < C) (h₀ : 0 ≤ β) (h₁ : β ≤ 1/4)
    (ω : ShellSequence d) (hw : Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (b.load b.v ω))
    (hf : raw b β ω < ∞) :
    ‖T b ζ ω‖ₑ ≤ ENNReal.ofReal C * (derSize b ω * raw b β ω) + valSize b ω * ‖err b ζ ω‖ₑ := by
  have he : T b ζ ω = b.newFlux ζ b.dw ω - H b ω (smooth ζ b.m (b.dw ω) 0) +
      H b ω (err b ζ ω) := by
    unfold err
    rw [map_sub, sub_add_sub_cancel]
    rfl
  rw [he]
  refine (enorm_add_le _ _).trans (add_le_add (comm_bound b hk hC h₀ h₁ ω hw hf) ?_)
  refine le_trans ?_ (mul_le_mul_left (operator_bound b ω) _)
  simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((H b ω).le_opNorm _)

def tConst (C D E F : ℝ) := C * (D * Real.sqrt 16 * E) + D * Real.sqrt 24 * F

lemma tPos {D E F : ℝ} (hc : 0 < C) (hd : 0 < D) (he : 0 < E) (hf : 0 < F) :
    0 < tConst C D E F := by unfold tConst; positivity

/-- The order-eight remainder of Proposition 5.1 is controlled by the product of
the derivative size with the potential and the value size with the slope error. -/
lemma remainder_moment {D E F : ℝ} (hg : 0 < γ) (hζ : IsKernel ζ)
    (hc : 0 < C) (hd : 0 < D) (he : 0 < E) (hf : 0 < F)
    (hk : Comm ζ C) (h₀ : 0 ≤ β) (h₁ : β ≤ 1/4)
    (hw : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (b.load b.v ω))
    (hy : Moment P 16 (E * Real.sqrt (γ * b.h)) (raw b β))
    (herr : Moment P 12 (F * Real.sqrt γ) (err b ζ))
    (hder : Moment P 16 (D * Real.sqrt (16 * γ)) (derSize b))
    (hval : Moment P 24 (D * Real.sqrt (24 * γ * b.h)) (valSize b))
    (hq : Integrable b.quadratic P.toMeasure) :
    Moment P 8 (tConst C D E F * γ * Real.sqrt b.h) (T b ζ) := by
  have h₁' := scale (times (r := 8) hder hy (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hc.le
  have h₂' := times (r := 8) hval (size herr) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht := plus h₁' h₂' (by norm_num) (by positivity) (by positivity)
  have hm := ((new_add b hζ).1.sub hq).aestronglyMeasurable
  refine raise (bound ht hm ?_) ?_
  · filter_upwards [hw, fin hy (by norm_num)] with ω ho hp
    exact remainder_bound b hk hc h₀ h₁ ω ho hp
  · unfold tConst
    rw [Real.sqrt_mul (by positivity : 0 ≤ (24 : ℝ) * γ), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), Real.sqrt_mul hg.le]
    apply le_of_eq
    linear_combination (C * D * Real.sqrt 16 * E * Real.sqrt b.h +
      D * Real.sqrt 24 * F * Real.sqrt b.h) * Real.sq_sqrt hg.le

end SpontaneousStochasticity.BlockExpansion.ConditionalGradient
