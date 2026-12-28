module

public import SpontaneousStochasticity.TranslationSpectral.SpectralCalculus
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Bounded spectral multipliers

Linearity in the input vector follows by restriction from the sum of the
relevant scalar measures. Both sides are continuous linear maps on that
common L² space and agree on every character.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory BoundedContinuousFunction
open scoped ENNReal

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
  (hcont : ∀ f, Continuous fun x => U x f)

private noncomputable def transfer (ν : Measure E) (f : H)
    (h : (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) ≤ ν) :
    Lp ℂ 2 ν →L[ℂ] H :=
  (unitaryCyclicIsometry U hzero hadd f (hcont f)).toContinuousLinearMap.comp
    (shellLpRestrict ENNReal.one_ne_top (by rwa [one_smul]))

omit [FiniteDimensional ℝ E] in
private theorem shellLpRestrict_character {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : μ ≤ ν) (x : E) :
    shellLpRestrict ENNReal.one_ne_top (show μ ≤ (1 : ℝ≥0∞) • ν by rwa [one_smul])
      (shellCharacterLp ν x) = shellCharacterLp μ x := by
  apply Lp.ext
  exact (ae_shellLpRestrict ENNReal.one_ne_top (by rwa [one_smul]) _).trans
    (((Measure.absolutelyContinuous_of_le h).ae_eq (ae_shellCharacterLp ν x)).trans
      (ae_shellCharacterLp μ x).symm)

private theorem transfer_character (ν : Measure E) [IsFiniteMeasure ν] (f : H)
    (h : (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) ≤ ν) (x : E) :
    transfer U hzero hadd hcont ν f h (shellCharacterLp ν x) = U x f := by
  unfold transfer
  rw [ContinuousLinearMap.comp_apply, shellLpRestrict_character h]
  exact unitaryCyclicIsometry_character U hzero hadd f (hcont f) x

private theorem transfer_toLp (ν : Measure E) (f : H)
    (h : (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) ≤ ν)
    (m : E → ℂ) (hmν : MemLp m 2 ν)
    (hmf : MemLp m 2 (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E)) :
    transfer U hzero hadd hcont ν f h (hmν.toLp m) =
      unitarySpectralApply U hzero hadd hcont f m hmf := by
  unfold transfer unitarySpectralApply
  rw [ContinuousLinearMap.comp_apply, shellLpRestrict_toLp _ _ hmν hmf]
  rfl

variable (m : E → ℂ) (hm : Measurable m) {M : ℝ} (hb : ∀ ξ, ‖m ξ‖ ≤ M)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
include hm hb in
private theorem bounded_memLp (μ : Measure E) [IsFiniteMeasure μ] : MemLp m 2 μ :=
  MemLp.of_bound hm.aestronglyMeasurable M (ae_of_all _ hb)

private theorem boundedSpectralApply_add (f g : H) :
    unitarySpectralApply U hzero hadd hcont (f + g) m (bounded_memLp m hm hb _) =
      unitarySpectralApply U hzero hadd hcont f m (bounded_memLp m hm hb _) +
        unitarySpectralApply U hzero hadd hcont g m (bounded_memLp m hm hb _) := by
  let μf : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let μg : Measure E := unitaryCoefficientMeasure U hzero hadd g (hcont g)
  let μfg : Measure E := unitaryCoefficientMeasure U hzero hadd (f + g) (hcont (f + g))
  let ν := (μf + μg) + μfg
  let F := transfer U hzero hadd hcont ν f (Measure.le_add_right (Measure.le_add_right (le_rfl : μf ≤ μf)))
  let G := transfer U hzero hadd hcont ν g (Measure.le_add_right (Measure.le_add_left (le_rfl : μg ≤ μg)))
  let S := transfer U hzero hadd hcont ν (f + g) (Measure.le_add_left (le_rfl : μfg ≤ μfg))
  have he : S = F + G := by
    apply shellCharacterLp_ext
    intro x
    simp only [F, G, S, _root_.add_apply, transfer_character, map_add]
  have h := congrArg (fun L : Lp ℂ 2 ν →L[ℂ] H => L ((bounded_memLp m hm hb ν).toLp m)) he
  simp only [F, G, S, _root_.add_apply] at h
  rw [transfer_toLp U hzero hadd hcont ν (f + g) _ m _ (bounded_memLp m hm hb μfg),
    transfer_toLp U hzero hadd hcont ν f _ m _ (bounded_memLp m hm hb μf),
    transfer_toLp U hzero hadd hcont ν g _ m _ (bounded_memLp m hm hb μg)] at h
  exact h

private theorem boundedSpectralApply_smul (c : ℂ) (f : H) :
    unitarySpectralApply U hzero hadd hcont (c • f) m (bounded_memLp m hm hb _) =
      c • unitarySpectralApply U hzero hadd hcont f m (bounded_memLp m hm hb _) := by
  let μf : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let μcf : Measure E := unitaryCoefficientMeasure U hzero hadd (c • f) (hcont (c • f))
  let ν := μf + μcf
  let F := transfer U hzero hadd hcont ν f (Measure.le_add_right (le_rfl : μf ≤ μf))
  let S := transfer U hzero hadd hcont ν (c • f) (Measure.le_add_left (le_rfl : μcf ≤ μcf))
  have he : S = c • F := by
    apply shellCharacterLp_ext
    intro x
    simp only [F, S, _root_.smul_apply, transfer_character, map_smul]
  have h := congrArg (fun L : Lp ℂ 2 ν →L[ℂ] H => L ((bounded_memLp m hm hb ν).toLp m)) he
  simp only [F, S, _root_.smul_apply] at h
  rw [transfer_toLp U hzero hadd hcont ν (c • f) _ m _ (bounded_memLp m hm hb μcf),
    transfer_toLp U hzero hadd hcont ν f _ m _ (bounded_memLp m hm hb μf)] at h
  exact h

/-- A bounded Borel function acts as a bounded linear operator on the unitary representation. -/
noncomputable def unitaryBoundedMultiplier : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun f => unitarySpectralApply U hzero hadd hcont f m (bounded_memLp m hm hb _)
      map_add' := boundedSpectralApply_add U hzero hadd hcont m hm hb
      map_smul' := boundedSpectralApply_smul U hzero hadd hcont m hm hb }
    M (fun f => norm_unitarySpectralApply_le U hzero hadd hcont f
      ((norm_nonneg (m 0)).trans (hb 0)) (bounded_memLp m hm hb _) hb)

/-- The bounded calculus agrees with the scalar integral on each vector. -/
theorem unitaryBoundedMultiplier_apply (f : H)
    (hmf : MemLp m 2 (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E)) :
    unitaryBoundedMultiplier U hzero hadd hcont m hm hb f =
      unitarySpectralApply U hzero hadd hcont f m hmf := by
  unfold unitaryBoundedMultiplier
  rfl

/-- The operator norm is bounded by the chosen pointwise bound on the symbol. -/
theorem norm_unitaryBoundedMultiplier_le :
    ‖unitaryBoundedMultiplier U hzero hadd hcont m hm hb‖ ≤ M := by
  unfold unitaryBoundedMultiplier
  exact LinearMap.mkContinuous_norm_le _ ((norm_nonneg (m 0)).trans (hb 0)) _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem shellLpMultiply_symbol {μ : Measure E} {k l : E → ℂ}
    (hk : MemLp k ∞ μ) (hl : MemLp l 2 μ) (hkl : MemLp (fun ξ => k ξ * l ξ) 2 μ) :
    shellLpMultiply μ (hk.toLp k) (hl.toLp l) = hkl.toLp _ := by
  apply Lp.ext
  filter_upwards [ae_shellLpMultiply μ (hk.toLp k) (hl.toLp l),
    hk.coeFn_toLp, hl.coeFn_toLp, hkl.coeFn_toLp] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

omit [FiniteDimensional ℝ E] in
private theorem shellLpMultiply_character_comm (μ : Measure E) [IsFiniteMeasure μ]
    {n : E → ℂ} (hnTop : MemLp n ∞ μ) (hn₂ : MemLp n 2 μ) (x : E) :
    shellLpMultiply μ (hnTop.toLp n) (shellCharacterLp μ x) =
      shellLpMultiply μ (BoundedContinuousFunction.toLp ∞ μ ℂ (innerProbChar x)) (hn₂.toLp n) := by
  apply Lp.ext
  filter_upwards [ae_shellLpMultiply μ (hnTop.toLp n) (shellCharacterLp μ x),
    ae_shellLpMultiply μ (BoundedContinuousFunction.toLp ∞ μ ℂ (innerProbChar x)) (hn₂.toLp n),
    hnTop.coeFn_toLp, hn₂.coeFn_toLp, ae_shellCharacterLp μ x,
    BoundedContinuousFunction.coeFn_toLp ∞ μ ℂ (innerProbChar x)] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆, mul_comm]

/-- The bounded spectral calculus is multiplicative. -/
theorem unitaryBoundedMultiplier_mul (n : E → ℂ) (hn : Measurable n) {N : ℝ}
    (hnB : ∀ ξ, ‖n ξ‖ ≤ N) :
    unitaryBoundedMultiplier U hzero hadd hcont (fun ξ => m ξ * n ξ) (hm.mul hn)
      (fun ξ => (norm_mul (m ξ) (n ξ)).le.trans
        (mul_le_mul (hb ξ) (hnB ξ) (norm_nonneg _) ((norm_nonneg (m ξ)).trans (hb ξ)))) =
      (unitaryBoundedMultiplier U hzero hadd hcont m hm hb).comp
        (unitaryBoundedMultiplier U hzero hadd hcont n hn hnB) := by
  ext f
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let v : H := unitaryBoundedMultiplier U hzero hadd hcont n hn hnB f
  let μv : Measure E := unitaryCoefficientMeasure U hzero hadd v (hcont v)
  let ν := μ + μv
  let J := (unitaryCyclicIsometry U hzero hadd f (hcont f)).toContinuousLinearMap
  have hn₂ : MemLp n 2 μ := bounded_memLp n hn hnB μ
  have hnTop : MemLp n ∞ μ := memLp_top_of_bound hn.aestronglyMeasurable N (ae_of_all _ hnB)
  let R : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
    shellLpRestrict ENNReal.one_ne_top (show μ ≤ (1 : ℝ≥0∞) • ν by
      rw [one_smul]
      exact Measure.le_add_right (le_rfl : μ ≤ μ))
  let A := J.comp ((shellLpMultiply μ (hnTop.toLp n)).comp R)
  let B := transfer U hzero hadd hcont ν v (Measure.le_add_left (le_rfl : μv ≤ μv))
  have he : A = B := by
    apply shellCharacterLp_ext
    intro x
    change J (shellLpMultiply μ (hnTop.toLp n) (R (shellCharacterLp ν x))) =
      transfer U hzero hadd hcont ν v _ (shellCharacterLp ν x)
    rw [show R (shellCharacterLp ν x) = shellCharacterLp μ x from
      shellLpRestrict_character (Measure.le_add_right (le_rfl : μ ≤ μ)) x, transfer_character,
      shellLpMultiply_character_comm μ hnTop hn₂ x]
    have hv : v = J (hn₂.toLp n) := unitaryBoundedMultiplier_apply U hzero hadd hcont n hn hnB f hn₂
    exact (congrArg (U x) hv).trans
      (unitaryCyclicIsometry_intertwines U hzero hadd f (hcont f) x (hn₂.toLp n)) |>.symm
  have hmν : MemLp m 2 ν := bounded_memLp m hm hb ν
  have hmμ : MemLp m 2 μ := bounded_memLp m hm hb μ
  have hmμv : MemLp m 2 μv := bounded_memLp m hm hb μv
  have hnm : MemLp (fun ξ => n ξ * m ξ) 2 μ := by
    exact (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 2 hnTop hmμ
  have hmn : MemLp (fun ξ => m ξ * n ξ) 2 μ := by
    simpa only [mul_comm] using hnm
  have hA : A (hmν.toLp m) = J (hmn.toLp _) := by
    change J (shellLpMultiply μ (hnTop.toLp n) (R (hmν.toLp m))) = J (hmn.toLp _)
    rw [show R (hmν.toLp m) = hmμ.toLp m from shellLpRestrict_toLp _ _ hmν hmμ,
      shellLpMultiply_symbol hnTop hmμ hnm]
    congr 1
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun ξ => mul_comm (n ξ) (m ξ))
  have hB := transfer_toLp U hzero hadd hcont ν v (Measure.le_add_left (le_rfl : μv ≤ μv)) m hmν hmμv
  rw [ContinuousLinearMap.comp_apply,
    unitaryBoundedMultiplier_apply U hzero hadd hcont _ _ _ f hmn,
    unitaryBoundedMultiplier_apply U hzero hadd hcont _ _ _ v hmμv]
  exact hA.symm.trans ((congrArg (fun L : Lp ℂ 2 ν →L[ℂ] H => L (hmν.toLp m)) he).trans hB)

end SpontaneousStochasticity.TranslationSpectral
