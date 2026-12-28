module

public import SpontaneousStochasticity.BlockExpansion.Smoothed.Difference
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.Smoothed.Equation
import SpontaneousStochasticity.BlockExpansion.Smoothed.Measurable
import SpontaneousStochasticity.BlockExpansion.Smoothed.Moments
import SpontaneousStochasticity.BlockExpansion.Smoothed.Skew

/-! # Initial moments and the common event for the local estimates -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Smoothed

open MeasureTheory Homogenization Grad Interfaces.Common
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem scale_order {hP : ShellLaw d γ cstar P} (b : Expansion hP) (hγ : 0 < γ) :
    Real.sqrt γ ≤ Real.sqrt (γ * (b.h : ℝ)) := by
  apply Real.sqrt_le_sqrt
  exact le_mul_of_one_le_right hγ.le (by exact_mod_cast b.lower)

/-- Apply Lemmas 4.5 and 4.14 at one threshold, including width one. -/
theorem inputs (shell : shellMomentsStmt) (below : belowCutoffStmt)
    (d : ℕ) (c : ℝ) (hc : 0 < c) (hd : 2 ≤ d) [NeZero d]
    (R : ℝ) (hR : isCutoffPairingRegularityConstant d c R) :
    ∃ A U t : ℝ, 0 < A ∧ 0 < U ∧ 0 < t ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ t →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ c P) (b : Expansion hP),
      Moment P 32 A (initial b (R * Real.sqrt γ)) ∧
      Moment P 192 (U * Real.sqrt γ) (gauge b) ∧
      Moment P 96 (U * Real.sqrt (γ * b.h)) (supValue b) := by
  obtain ⟨A,t,hA,ht,_,_,HA⟩ := below d c hc hd R hR
  obtain ⟨U,u,hU,hu,h32,HU⟩ := shell d c hd hc
  refine ⟨A+A, U * Real.sqrt 192, min t u, by positivity, by positivity, lt_min ht hu, ?_⟩
  intro γ hγ hsmall P hP b
  have ha := HA γ hγ (le_min_iff.mp hsmall).1 P hP b.ν b.m
  have hv := (ha (b.m+b.h) (by have := b.lower; omega)
    (by simpa only [add_sub_cancel_left] using b.upper) b.adj b.e b.unit).2 b.v b.top 0
  have ho := (ha b.m le_rfl (by rw [sub_self, Int.cast_zero]; positivity)
    b.adj b.e b.unit).2 b.u b.old 0
  have h1 : γ ≤ 1 := ((le_min_iff.mp hsmall).2.trans h32).trans (by norm_num)
  have hlo : γ ≤ Real.sqrt γ := by
    exact (Real.le_sqrt hγ.le hγ.le).mpr (by nlinarith only [h1,hγ])
  have hw : (b.h : ℝ) ≤ γ⁻¹ := b.upper.trans (inv_anti₀ hγ hlo)
  obtain ⟨hg, hs⟩ := HU γ hγ (le_min_iff.mp hsmall).2 P hP b.ν 192
    (by norm_num) b.m b.h (b.m+5) b.lower hw le_rfl 0
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 192), ← mul_assoc] at hg
  rw [mul_assoc (192 : ℝ), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 192), ← mul_assoc] at hs
  exact ⟨plus hv ho (by norm_num) hA.le hA.le,hg,weaken hs (by norm_num) le_rfl⟩

/-- Both flux and interior estimates apply to the same difference with
the same continuous load on a single event of probability one. -/
theorem pointwise (stat : stationaryGradientsStmt) (skew : smoothSkewStmt)
    (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ) (hζ : IsKernel ζ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} {hP : ShellLaw d γ cstar P}
      (b : Expansion hP) (β C : ℝ) (M D : ShellSequence d → ℝ),
      0 < γ → 0 ≤ β → β ≤ 1/4 → 0 < C → (∀ ω, 0 ≤ D ω) →
      (∀ᵐ ω ∂P.toMeasure, LocalBounds ζ b.m β b.ν b.s C (M ω) (D ω) 0 (b.a ω)) →
      (∀ᵐ ω ∂P.toMeasure, initial b β ω < ∞) → (∀ᵐ ω ∂P.toMeasure, gauge b ω < ∞) →
      ∀ᵐ ω ∂P.toMeasure,
        Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (b.load b.v ω) ∧
        (load b β ω ≤ ENNReal.ofReal (K*3^5) * (gauge b ω * initial b β ω) ∧
        ‖source b ζ ω‖ₑ ≤
          ENNReal.ofReal (C * ratio d) * (ENNReal.ofReal (D ω) * initial b β ω) +
          ENNReal.ofReal C * ((1 + ENNReal.ofReal (D ω) * ENNReal.ofReal (D ω)) * load b β ω) +
          ENNReal.ofReal K * ((gauge b ω + supValue b ω) * initial b β ω)) ∧
        b.Y β 3 b.w b.dw (b.load b.v) ω ≤ ENNReal.ofReal (M ω) *
          (spatialL2 (b.Q 4) (averaged b ζ ω) +
            ENNReal.ofReal (D ω) * initial b β ω + load b β ω) := by
  obtain ⟨K,hK,H⟩ := skew_estimates skew d hd ζ hζ
  refine ⟨K,hK,?_⟩
  intro γ cstar P hP b β C M D hγ hb hb' hC hD hl hi hg
  filter_upwards [equations b stat hγ, b.top.2.2, w_cont b, load_cont b, hl, hi, hg]
    with ω he hv hw hc hloc hz ht
  obtain ⟨⟨v,hv₁,hv₂⟩, w, hw₁, hw₂, hw₃⟩ := he (b.m+5)
  obtain ⟨_, u, _, hu₂, hu₃⟩ := he (b.m+1)
  obtain ⟨hF,hJ⟩ := H b β hb hb' ω hv.1 hv.2.1 hz v hv₁ hv₂
  have hf : load b β ω < ∞ := hF.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ht hz))
  have hf' := load_finite (s_pos b) hb' hc hf
  exact ⟨⟨w, Filter.Eventually.of_forall (congrFun hw₁),
    Filter.Eventually.of_forall (congrFun hw₂), hw₃⟩,
    ⟨hF,(source_le b hC (hD ω) hloc hf' hu₂ hu₃).trans (add_le_add le_rfl hJ)⟩,
    local_le b hloc hf' hw hw₁ hw₂ hw₃⟩

end SpontaneousStochasticity.BlockExpansion.Smoothed
