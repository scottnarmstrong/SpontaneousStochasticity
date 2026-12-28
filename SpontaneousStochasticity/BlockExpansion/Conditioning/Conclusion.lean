module

public import SpontaneousStochasticity.BlockExpansion.Conditioning.Control
public import SpontaneousStochasticity.BlockExpansion.Conditioning.Cancel
import SpontaneousStochasticity.BlockExpansion.Conditioning.Estimates
import SpontaneousStochasticity.BlockExpansion.Conditioning.Load
import SpontaneousStochasticity.BlockExpansion.Conditioning.Gradient

/-! # Moment constants for the averaged equation -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Conditioning

open MeasureTheory Homogenization Pairing Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable (b : Expansion hP) {β D S W T : ℝ}

theorem axis_unit (i : Fin d) : Book.Ch02.vecNorm (basisVec i) = 1 := by
  have H := HilbertVec.norm_sq_eq_vecDot (HilbertVec.ofVec (basisVec i))
  change ‖HilbertVec.ofVec (basisVec i)‖ ^ 2 = vecNormSq (basisVec i) at H
  rw [vecNormSq_basisVec] at H
  change ‖HilbertVec.ofVec (basisVec i)‖ = 1
  nlinarith only [H, norm_nonneg (HilbertVec.ofVec (basisVec i))]

theorem width_le (hγ : 0 < γ) (ht : γ ≤ 1 / 32) : (b.h : ℝ) ≤ γ⁻¹ := by
  refine b.upper.trans ?_
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le hγ (by nlinarith [Real.sq_sqrt hγ.le, Real.sqrt_nonneg γ])

@[expose] noncomputable def combined (D S W T : ℝ) :=
  2 * T + D * 3 ^ 3 * (S * Real.sqrt 48 * W)

theorem load_constant (hγ : 0 < γ) (hD : 0 < D) (hS : 0 < S) (hT : 0 < T) :
    ENNReal.ofReal (D * 3 ^ (3 : ℕ)) *
      (ENNReal.ofReal (S * Real.sqrt (48 * γ)) * ENNReal.ofReal (W * Real.sqrt (γ * b.h))) ≤
    ENNReal.ofReal (combined D S W T * γ * Real.sqrt b.h) := by
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ S * Real.sqrt (48 * γ)),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 48), Real.sqrt_mul hγ.le]
  unfold combined
  have h := mul_nonneg (mul_nonneg hT.le hγ.le) (Real.sqrt_nonneg (b.h : ℝ))
  linear_combination 2 * h +
    D * 3 ^ 3 * S * Real.sqrt 48 * W * Real.sqrt b.h * Real.sq_sqrt hγ.le

theorem crude_constant (hD : 0 < D) (hS : 0 < S) (hW : 0 < W) :
    2 * ENNReal.ofReal (T * Real.sqrt γ) ≤ ENNReal.ofReal (combined D S W T * Real.sqrt γ) := by
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)

/-- Proposition 5.1, Step 4. Combine the two cancellations with the conditional
energy and load estimates for a fixed choice of cutoffs. -/
theorem assemble (hγ : 0 < γ) (ha : 0 < 1 - β) (hD : 0 < D) (hS : 0 < S)
    (hW : 0 < W) (hT : 0 < T)
    (hu : MemLp (b.Y β 5 b.u b.du 0) 16 P.toMeasure)
    (hv : MemLp (b.Y β 5 b.v b.dv 0) 16 P.toMeasure)
    (hb : ∀ i, MemLp (b.Y β 5 (b.basis i)
      (gradient hP b.ν b.m b.adj (basisVec i)) 0) 2 P.toMeasure)
    (h5 : MemLp (gauge b 5) 48 P.toMeasure)
    (h3 : Moment P 48 (S * Real.sqrt (48 * γ)) (gauge b 3))
    (hprod : ∀ k, ProductEstimate b β D k)
    (hw : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (b.load b.v ω))
    (hL : MemLp (fun ω => loadSize b.m β b.s (b.Q 5) (b.load b.v ω)) 2 P.toMeasure)
    (hw3 : Moment P 16 (W * Real.sqrt (γ * b.h)) (b.Y β 3 b.w b.dw (b.load b.v)))
    (hq : NewSlope b)
    (hr : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.remainder ω)
      (b.remainderGrad ω) (b.load b.v ω))
    (hr3 : Moment P 8 (T * Real.sqrt γ) (b.Y β 3 b.remainder b.remainderGrad (b.load b.v))) :
    let C := combined D S W T
    ∃ w g F, b.MeanPair w g F ∧
      (∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (w ω) (g ω) (F ω)) ∧
      eLpNorm (fun ω => spatialL2 (b.Q 5) (b.w ω) +
        spatialL2 (b.Q 5) (HilbertVec.ofVec ∘ b.dw ω) +
        (⨆ x ∈ closure (b.Q 5), ‖HilbertVec.ofVec (b.load b.v ω x)‖ₑ)) 2 P.toMeasure < ∞ ∧
      (∀ x ∈ closure (b.Q 5), Integrable (fun ω => b.remainder ω x) P.toMeasure ∧
        Integrable (fun ω => b.load b.w ω x) P.toMeasure ∧
        (fun ω => w ω x) =ᵐ[P.toMeasure]
          P.toMeasure[fun ω => b.remainder ω x | Shell.lowerSigma b.m Set.univ] ∧
        (fun ω => F ω x) =ᵐ[P.toMeasure]
          P.toMeasure[fun ω => b.load b.w ω x | Shell.lowerSigma b.m Set.univ]) ∧
      Moment P 8 (C * Real.sqrt γ) (b.Y β 3 w g 0) ∧
      Moment P 12 (C * γ * Real.sqrt b.h) (fun ω => loadSize b.m β b.s (b.Q 3) (F ω)) := by
  have ru := regular_Y b ha b.old.1 (b.old.2.2.mono fun _ h => ⟨h.1, h.2.1⟩)
    (hu.mono_exponent (by norm_num))
  have rv := regular_Y b ha b.top.1 (b.top.2.2.mono fun _ h => ⟨h.1, h.2.1⟩)
    (hv.mono_exponent (by norm_num))
  have rb (i) := regular_Y b ha (b.axes i).1
    ((b.axes i).2.2.mono fun _ h => ⟨h.1, h.2.1⟩) (hb i)
  have rw' := w_regular b ru rv
  have lu := load_reg_old b (hprod 5) ha h5 hu
  obtain ⟨lv, lf⟩ := regular_load b ha (load_meas b b.top.1) (b.top.2.2.mono fun _ h =>
    ⟨load_cont b h.1, by simp [Expansion.load, h.2.1]⟩) hL
  obtain ⟨g, hm, hs, he⟩ := mean_equation b rw' lv hw
  refine ⟨_, g, _, hm, hs, square_bound b rw' lf, identities b rw' hq rb lv lu, ?_, ?_⟩
  · simp only [Moment, ENNReal.ofReal_ofNat] at hr3 ⊢
    have hc := crude b ha rw' hq (pair_gradient_meas b hm) he hw hr
      (memLp_iff.mpr (hr3.trans_lt ENNReal.ofReal_lt_top))
    exact hc.trans ((mul_le_mul_right hr3 _).trans (crude_constant hD hS hW))
  · simp only [Moment, ENNReal.ofReal_ofNat] at h3 hw3 ⊢
    have h := load_bound b (hprod 3) ha (w_meas b) (w_cont b)
      (memLp_iff.mpr (h3.trans_lt ENNReal.ofReal_lt_top))
      (memLp_iff.mpr (hw3.trans_lt ENNReal.ofReal_lt_top))
    exact (conditional_load b β lv lu).trans (h.trans
      ((mul_le_mul_right (mul_le_mul' h3 hw3) _).trans (load_constant b hγ hD hS hT)))

end SpontaneousStochasticity.BlockExpansion.Conditioning
