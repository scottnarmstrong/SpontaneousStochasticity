module

public import SpontaneousStochasticity.Chain.LevelEvents
public import SpontaneousStochasticity.Localexit.GoodCube
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
public import Mathlib.Data.List.Chain
public import SpontaneousStochasticity.Chain.Cover
public import SpontaneousStochasticity.Statements.Defs.AnnealedPathLaw
import SpontaneousStochasticity.AnnealedMoments.Tail

/-! # The finite-viscosity annealed displacement bound -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization MarkovProcess MeasureTheory
open Localexit
open scoped ENNReal NNReal

/-- Evaluating the annealed law on a measurable set averages its quenched probabilities. -/
theorem chain_annealed_apply {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    {A : Set (ShellSequence d)} (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
    {L : A → Vec d → PathLaw d}
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    {S : Set (ContinuousPath (Vec d))} (hS : MeasurableSet S) :
    (annealedPathLaw P hA hfull L hL).toMeasure S =
      ∫⁻ j : A, (L j 0).toMeasure S ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)) := by
  let f : ContinuousPath (Vec d) → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  calc
    _ = ∫⁻ w, f w ∂(annealedPathLaw P hA hfull L hL).toMeasure :=
      (lintegral_indicator_one hS).symm
    _ = ∫⁻ j : A, (∫⁻ w, f w ∂(L j 0).toMeasure)
        ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)) :=
      AnnealedMoments.lintegral_annealedPathLaw P hA hfull hL hf
    _ = _ := lintegral_congr fun _ => lintegral_indicator_one hS

private theorem chain_cost_arithmetic (delta₁ delta₂ p₀ b₀ : ℝ)
    (hδ₁ : 0 < delta₁) (hδ₂ : 0 < delta₂) (hp : p₀ ∈ Set.Ioo (0 : ℝ) 1) (hb : 0 < b₀)
    (s : ℝ) (hs : b₀ ≤ s) :
    let N := ⌊s / delta₂⌋₊
    let N' := ⌈s / delta₁⌉₊
    let C := (delta₂⁻¹ + b₀⁻¹) - Real.log p₀ * (delta₂⁻¹ + delta₁⁻¹ + b₀⁻¹)
    Real.exp (-C * s) ≤ Real.exp (-((N : ℝ) + 1)) * p₀ ^ (N + N') := by
  intro N N' C
  have hs₀ : 0 ≤ s := hb.le.trans hs
  have hN : (N : ℝ) ≤ s / delta₂ := Nat.floor_le (by positivity)
  have hN' : (N' : ℝ) ≤ s / delta₁ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hb' : (1 : ℝ) ≤ s / b₀ := (le_div_iff₀ hb).mpr (by rwa [one_mul])
  have hlog : Real.log p₀ ≤ 0 := (Real.log_neg hp.1 hp.2).le
  have hpow : p₀ ^ (N + N') = Real.exp (((N + N' : ℕ) : ℝ) * Real.log p₀) := by
    rw [Real.exp_nat_mul, Real.exp_log hp.1]
  rw [hpow, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add]
  have h₀ : (N : ℝ) + 1 ≤ (delta₂⁻¹ + b₀⁻¹) * s := by
    rw [add_mul, mul_comm delta₂⁻¹ s, mul_comm b₀⁻¹ s, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact add_le_add hN hb'
  have h₁ : (N : ℝ) + (N' : ℝ) ≤ (delta₂⁻¹ + delta₁⁻¹ + b₀⁻¹) * s := by
    rw [add_mul, add_mul, mul_comm delta₂⁻¹ s, mul_comm delta₁⁻¹ s, mul_comm b₀⁻¹ s,
      ← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]
    linarith only [hN, hN', hb']
  have h₂ := mul_le_mul_of_nonpos_right h₁ hlog
  dsimp only [C]
  nlinarith only [h₀, h₂]

end SpontaneousStochasticity.Chain
