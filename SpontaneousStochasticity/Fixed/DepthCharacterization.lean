module

public import SpontaneousStochasticity.Fixed.Depth

/-! # The least-depth characterization and the finite-depth event -/

public section

namespace SpontaneousStochasticity.Fixed

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The extended natural furnished by the depth formula is the least element
of the finite admissible depths together with infinity. -/
theorem fixedCutoffDepth_isLeast (r : ℤ) (α δ : ℝ) (η : ℤ → ℝ) :
    IsLeast ({⊤} ∪ {k : ℕ∞ | ∃ l : ℕ, k = (l : ℕ∞) ∧
      ∀ j : ℤ, r + (l : ℤ) ≤ j → η j ≤ δ * (3 : ℝ) ^ (-α * (j - r : ℤ))})
      (fixedCutoffDepth r α δ η) := by
  constructor
  · generalize hx : fixedCutoffDepth r α δ η = X
    induction X using ENat.recTopCoe with
    | top => exact Or.inl rfl
    | coe k =>
      exact Or.inr ⟨k, rfl, (fixedCutoffDepth_le_natCast_iff r α δ η k).mp hx.le⟩
  · rintro k (hk | ⟨l, rfl, hl⟩)
    · rw [mem_singleton_iff.mp hk]
      exact le_top
    · exact (fixedCutoffDepth_le_natCast_iff r α δ η l).mpr hl

/-- A tail of the stated form excludes infinite depth on a full event. -/
theorem ae_fixed_depth_finite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℕ∞) {c C : ℝ} (hc : 0 < c)
    (h : ∀ k : ℕ, μ {ω | (k : ℕ∞) < X ω} ≤
      ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ))))) :
    ∀ᵐ ω ∂μ, X ω < ⊤ := by
  have ht : Tendsto (fun k : ℕ => (3 : ℝ) ^ (c * (k : ℝ))) atTop atTop := by
    have hc' : 1 < (3 : ℝ) ^ c := Real.one_lt_rpow (by norm_num) hc
    exact (tendsto_pow_atTop_atTop_of_one_lt hc').congr (fun k => by
      rw [← Real.rpow_natCast, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)])
  have he : Tendsto (fun k : ℕ => Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ)))) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) ht)
  have hlim : Tendsto (fun k : ℕ =>
      ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ))))) atTop (𝓝 0) := by
    have ht' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds (x := C)).mul he)
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] using ht'
  apply ae_iff.mpr
  apply le_antisymm _ zero_le
  apply ge_of_tendsto' hlim
  intro k
  refine (measure_mono ?_).trans (h k)
  intro ω hω
  have heq : X ω = ⊤ := top_le_iff.mp (not_lt.mp hω)
  rw [mem_ofPred_eq, heq]
  exact ENat.natCast_lt_top k

end SpontaneousStochasticity.Fixed
