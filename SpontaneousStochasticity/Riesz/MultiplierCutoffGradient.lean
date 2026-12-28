module

public import SpontaneousStochasticity.Riesz.MatrixMultiplier
public import Mathlib.Analysis.Calculus.Deriv.Basic
import SpontaneousStochasticity.Riesz.MultiplierDerivative
import SpontaneousStochasticity.Riesz.MultiplierLimit
import SpontaneousStochasticity.TranslationSpectral.ShellConsequences

/-! # Frequency cutoffs of the stationary projection

Excluding a neighborhood of zero makes the scalar inverse-divergence symbol
bounded, and its strong gradient is the corresponding cutoff of the
stationary matrix multiplier.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection TranslationSpectral Filter
open scoped ENNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

@[expose] noncomputable def rieszCutoffPotentialSymbol (ε : ℝ) (j : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if ε < ‖ξ‖ then -(ξ j : ℂ) * Complex.I / (↑(‖ξ‖ ^ 2) : ℂ) else 0

@[expose] noncomputable def rieszCutoffGradientEntry (ε : ℝ) (i j : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if ε < ‖ξ‖ then (euclideanGradientSymbol ξ i j : ℂ) else 0

theorem measurable_rieszCutoffPotentialSymbol (ε : ℝ) (j : Fin d) :
    Measurable (rieszCutoffPotentialSymbol ε j) :=
  (((Complex.continuous_ofReal.measurable.comp (PiLp.continuous_apply 2 _ j).measurable).neg.mul
    measurable_const).div (Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.pow_const 2))).ite
    (measurableSet_lt measurable_const continuous_norm.measurable) measurable_const

theorem measurable_rieszCutoffGradientEntry (ε : ℝ) (i j : Fin d) :
    Measurable (rieszCutoffGradientEntry ε i j) :=
  (measurable_complexGradientSymbol_entry i j).ite
    (measurableSet_lt measurable_const continuous_norm.measurable) measurable_const

theorem norm_rieszCutoffPotentialSymbol_le {ε : ℝ} (hε : 0 < ε) (j : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖rieszCutoffPotentialSymbol ε j ξ‖ ≤ ε⁻¹ := by
  by_cases h : ε < ‖ξ‖
  · have hpos := hε.trans h
    rw [rieszCutoffPotentialSymbol, ite_eq_left h, norm_div, norm_mul, norm_neg, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖ξ‖)]
    calc
      _ ≤ ‖ξ‖ / ‖ξ‖ ^ 2 := div_le_div_of_nonneg_right (PiLp.norm_apply_le ξ j) (sq_nonneg _)
      _ = ‖ξ‖⁻¹ := by rw [pow_two, div_mul_eq_div_div, div_self hpos.ne', one_div]
      _ ≤ ε⁻¹ := inv_anti₀ hε h.le
  · simp only [rieszCutoffPotentialSymbol, ite_eq_right h, norm_zero, inv_nonneg]
    exact hε.le

theorem norm_rieszCutoffGradientEntry_le (ε : ℝ) (i j : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖rieszCutoffGradientEntry ε i j ξ‖ ≤ 1 := by
  by_cases h : ε < ‖ξ‖
  · simpa only [rieszCutoffGradientEntry, ite_eq_left h] using norm_complexGradientSymbol_entry_le i j ξ
  · simp only [rieszCutoffGradientEntry, ite_eq_right h, norm_zero, zero_le_one]

private theorem coordinate_mul_rieszCutoffPotentialSymbol (ε : ℝ) (i j : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (ξ i : ℂ) * Complex.I * rieszCutoffPotentialSymbol ε j ξ = rieszCutoffGradientEntry ε i j ξ := by
  by_cases h : ε < ‖ξ‖
  · rw [rieszCutoffPotentialSymbol, ite_eq_left h, rieszCutoffGradientEntry, ite_eq_left h, euclideanGradientSymbol,
      Complex.ofReal_div, Complex.ofReal_mul, ← mul_div_assoc]
    congr 1
    calc
      _ = -((ξ i : ℂ) * (ξ j : ℂ)) * (Complex.I ^ 2) := by ring
      _ = _ := by rw [Complex.I_sq, mul_neg_one, neg_neg]
  · simp only [rieszCutoffPotentialSymbol, rieszCutoffGradientEntry, ite_eq_right h, mul_zero]

private theorem tendsto_rieszCutoffGradientEntry {ι : Type*} {l : Filter ι} (ε : ι → ℝ)
    (hε : ∀ a, 0 < ε a) (ht : Tendsto ε l (𝓝 0)) (i j : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun a => rieszCutoffGradientEntry (ε a) i j ξ) l (𝓝 (euclideanGradientSymbol ξ i j : ℂ)) := by
  by_cases hξ : ξ = 0
  · subst ξ
    have hz (a : ι) : ¬ ε a < ‖(0 : EuclideanSpace ℝ (Fin d))‖ := by
      rw [norm_zero, not_lt]
      exact (hε a).le
    simp only [rieszCutoffGradientEntry, ite_eq_right (hz _), euclideanGradientSymbol_zero,
      Matrix.zero_apply, Complex.ofReal_zero, tendsto_const_nhds]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually_lt_const (norm_pos_iff.mpr hξ)] with a ha
    simp only [rieszCutoffGradientEntry, ite_eq_left ha]

/-- The scalar inverse-divergence potential with frequencies at most ε discarded. -/
@[expose] noncomputable def rieszCutoffPotential (hP : ShellLaw d gamma cstar P)
    (f : Fin d → Lp ℂ 2 P.toMeasure) (ε : ℝ) (hε : 0 < ε) : Lp ℂ 2 P.toMeasure :=
  ∑ j : Fin d, unitaryBoundedMultiplier (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP)
    (rieszCutoffPotentialSymbol ε j) (measurable_rieszCutoffPotentialSymbol ε j)
    (norm_rieszCutoffPotentialSymbol_le hε j) (f j)

/-- The matrix projection after excluding frequencies of norm at most ε. -/
@[expose] noncomputable def rieszCutoffGradient (hP : ShellLaw d gamma cstar P)
    (f : Fin d → Lp ℂ 2 P.toMeasure) (ε : ℝ) (i : Fin d) : Lp ℂ 2 P.toMeasure :=
  ∑ j : Fin d, unitaryBoundedMultiplier (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP)
    (rieszCutoffGradientEntry ε i j) (measurable_rieszCutoffGradientEntry ε i j)
    (norm_rieszCutoffGradientEntry_le ε i j) (f j)

/-- For every positive cutoff, the inverse-divergence potential has the
truncated projected vector as its strong stationary gradient. -/
theorem hasDerivAt_rieszCutoffPotential (hP : ShellLaw d gamma cstar P)
    (f : Fin d → Lp ℂ 2 P.toMeasure) {ε : ℝ} (hε : 0 < ε) (i : Fin d) :
    HasDerivAt (fun t : ℝ => shellEuclideanTranslation hP
      (t • EuclideanSpace.single i (1 : ℝ)) (rieszCutoffPotential hP f ε hε))
        (rieszCutoffGradient hP f ε i) 0 := by
  let U := shellEuclideanTranslation hP
  let U₀ := shellEuclideanTranslation_zero hP
  let Uadd := shellEuclideanTranslation_add hP
  let Ucont := continuous_shellEuclideanTranslation hP
  let g (j : Fin d) := unitaryBoundedMultiplier U U₀ Uadd Ucont
    (rieszCutoffPotentialSymbol ε j) (measurable_rieszCutoffPotentialSymbol ε j)
    (norm_rieszCutoffPotentialSymbol_le hε j) (f j)
  let v (j : Fin d) := unitaryBoundedMultiplier U U₀ Uadd Ucont
    (rieszCutoffGradientEntry ε i j) (measurable_rieszCutoffGradientEntry ε i j)
    (norm_rieszCutoffGradientEntry_le ε i j) (f j)
  change HasDerivAt (fun t : ℝ => U (t • EuclideanSpace.single i (1 : ℝ)) (∑ j, g j))
    (∑ j, v j) 0
  have hderiv (j : Fin d) : HasDerivAt (fun t : ℝ =>
      U (t • EuclideanSpace.single i (1 : ℝ)) (g j)) (v j) 0 := by
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := shellSpectralMeasure hP (f j)
    have hm : MemLp (rieszCutoffPotentialSymbol ε j) 2 μ :=
      MemLp.of_bound (measurable_rieszCutoffPotentialSymbol _ _).aestronglyMeasurable _
        (ae_of_all _ (norm_rieszCutoffPotentialSymbol_le hε j))
    have hv : MemLp (rieszCutoffGradientEntry ε i j) 2 μ :=
      MemLp.of_bound (measurable_rieszCutoffGradientEntry _ _ _).aestronglyMeasurable _
        (ae_of_all _ (norm_rieszCutoffGradientEntry_le _ _ _))
    have he : (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℂ) * Complex.I *
          rieszCutoffPotentialSymbol ε j ξ) = rieszCutoffGradientEntry ε i j := by
      funext ξ
      simpa only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
        using coordinate_mul_rieszCutoffPotentialSymbol ε i j ξ
    have hD := hasDerivAt_unitarySpectralApply U U₀ Uadd Ucont (f j)
      (EuclideanSpace.single i (1 : ℝ)) _ hm (he.symm ▸ hv)
    change HasDerivAt (fun t : ℝ => U (t • EuclideanSpace.single i (1 : ℝ))
      (unitarySpectralApply U U₀ Uadd Ucont (f j) _ hm)) _ 0 at hD
    have hEq : unitarySpectralApply U U₀ Uadd Ucont (f j) _ (he.symm ▸ hv) =
        unitarySpectralApply U U₀ Uadd Ucont (f j) _ hv := by
      unfold unitarySpectralApply
      congr 1
      exact MemLp.toLp_congr _ _ (ae_of_all _ (congrFun he))
    rw [hEq] at hD
    simpa only [g, v, unitaryBoundedMultiplier_apply U U₀ Uadd Ucont _ _ _ _ hm,
      unitaryBoundedMultiplier_apply U U₀ Uadd Ucont _ _ _ _ hv] using hD
  simpa only [← map_sum] using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hderiv j)

/-- The truncated gradient tends in L² to the stationary multiplier as
any family of positive cutoffs tends to zero. -/
theorem tendsto_rieszCutoffGradient (hP : ShellLaw d gamma cstar P)
    (f : Fin d → Lp ℂ 2 P.toMeasure) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (ε : ι → ℝ) (hε : ∀ a, 0 < ε a) (ht : Tendsto ε l (𝓝 0)) (i : Fin d) :
    Tendsto (fun a => rieszCutoffGradient hP f (ε a) i) l (𝓝 (shellGradientMultiplier hP f i)) := by
  simp only [rieszCutoffGradient, shellGradientMultiplier, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.proj_apply]
  apply tendsto_finsetSum
  intro j _
  exact tendsto_unitaryBoundedMultiplier_of_bounded_ae (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP)
    (fun a => rieszCutoffGradientEntry (ε a) i j) (fun _ => measurable_rieszCutoffGradientEntry _ i j)
    _ (measurable_complexGradientSymbol_entry i j) (fun a => norm_rieszCutoffGradientEntry_le (ε a) i j)
    (norm_complexGradientSymbol_entry_le i j) (f j)
    (ae_of_all _ (tendsto_rieszCutoffGradientEntry ε hε ht i j))

/-- The particular sequence of cutoffs used to take the closed-range limit. -/
theorem exists_tendsto_cutoff_shellGradientMultiplier (hP : ShellLaw d gamma cstar P)
    (f : Fin d → Lp ℂ 2 P.toMeasure) :
    ∃ (g : ℕ → Lp ℂ 2 P.toMeasure) (v : ℕ → Fin d → Lp ℂ 2 P.toMeasure),
      (∀ n i, HasDerivAt (fun t : ℝ =>
        shellEuclideanTranslation hP (t • EuclideanSpace.single i (1 : ℝ)) (g n)) (v n i) 0) ∧
      ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (shellGradientMultiplier hP f i)) := by
  let ε (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  exact ⟨fun n => rieszCutoffPotential hP f (ε n) (hε n), fun n => rieszCutoffGradient hP f (ε n),
    fun n => hasDerivAt_rieszCutoffPotential hP f (hε n),
    tendsto_rieszCutoffGradient hP f ε hε (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))⟩

end SpontaneousStochasticity.Riesz
