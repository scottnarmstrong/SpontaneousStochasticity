module

public import SpontaneousStochasticity.Composite.CutoffDefectMoments
public import Algsuperdiff.Section3.Observable.CutoffMultiscaleEllipticity
import SpontaneousStochasticity.Composite.CutoffInduction
import SpontaneousStochasticity.Composite.ScalarComparison
import Algsuperdiff.Frozen.Section3.CoarseEllipticityBounds
import Algsuperdiff.Section3.Provider.Induction.StateCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Cutoff-scale moments of the two ellipticity factors -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Section3 MeasureTheory Homogenization.IndependentSums
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

private theorem inv_pow_ten_gate {E γ : ℝ} (hE : 1 ≤ E) (hγ : 0 < γ)
    (hγE : γ ≤ E⁻¹ ^ (10 : ℕ)) : E ≤ γ ^ (-(1 / 5 : ℝ)) := by
  have hEpos : 0 < E := zero_lt_one.trans_le hE
  have hE10 : E ^ (10 : ℕ) ≤ γ⁻¹ := by
    rw [le_inv_comm₀ (pow_pos hEpos 10) hγ, ← inv_pow]
    exact hγE
  have he : γ ^ (-(1 / 5 : ℝ)) = γ⁻¹ ^ (5 : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hγ.le]
    norm_num
  rw [he, Real.le_rpow_inv_iff_of_pos hEpos.le (inv_pos.mpr hγ).le (by norm_num)]
  exact (Real.rpow_natCast E 5).trans_le
    ((pow_le_pow_right₀ hE (by norm_num : (5 : ℕ) ≤ 10)).trans hE10)

private theorem tile_window {c γ : ℝ} (hγ : 0 < γ)
    (hγ₁ : γ ≤ 1 / 4096) (hγ₂ : γ ≤ c / 1024) :
    γ / 2 + Real.exp (-(c * γ⁻¹)) ≤ 1 / 512 := by
  have hquot : 1024 ≤ c * γ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hγ]
    linarith only [hγ₂]
  have hExp : Real.exp (-(c * γ⁻¹)) ≤ 1 / 1024 := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1024)]
    have h := Real.add_one_le_exp (c * γ⁻¹)
    linarith only [h, hquot]
  linarith only [hγ₁, hExp]

private theorem tile_positivePart_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {s A : ℝ} (hA : 0 < A) (hX : IsBigOWith μ (gammaSigma s) X A) :
    IsBigOWith μ (gammaSigma s) (fun ω => max 0 (X ω)) A := by
  intro t ht
  have hat := mul_nonneg hA.le (zero_le_one.trans ht)
  simpa only [upperTailEvent, lt_max_iff, not_lt_of_ge hat, false_or] using hX ht

private theorem tile_oneTerm_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX₀ : ∀ ω, 0 ≤ X ω) {A C p s : ℝ} (hC : 0 ≤ C) (hA : 0 < A)
    (hp : 1 ≤ p) (hs : 0 < s) (hXY : ∀ ω, X ω ≤ C + Y ω)
    (hTail : IsBigOWith μ (gammaSigma s) Y A) :
    eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C + gammaMomentConst s * p ^ s⁻¹ * A) := by
  let Ypos := fun ω => max 0 (Y ω)
  have hy : Measurable Ypos := measurable_const.max hY
  have hb := composite_eLpNorm_le_gammaMoment hy (fun _ => le_max_left _ _) hs hA hp
    (tile_positivePart_tail hA hTail)
  have h1 : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have hc : eLpNorm (fun _ : Ω => C) (ENNReal.ofReal p) μ = ENNReal.ofReal C := by
    rw [eLpNorm_const C hp0 (IsProbabilityMeasure.ne_zero μ), measure_univ,
      ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hC]
  have hdom : eLpNorm X (ENNReal.ofReal p) μ ≤
      eLpNorm ((fun _ : Ω => C) + Ypos) (ENNReal.ofReal p) μ := by
    apply eLpNorm_mono_ae_real hX.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX₀ ω)]
      exact (hXY ω).trans (add_le_add_right (le_max_right _ _) _)
  have hpos : 0 ≤ gammaMomentConst s * p ^ s⁻¹ * A :=
    mul_nonneg (mul_nonneg (gammaMomentConst_pos hs).le (Real.rpow_nonneg (zero_le_one.trans hp) _)) hA.le
  exact hdom.trans ((eLpNorm_add_le h1).trans
    ((add_le_add hc.le hb).trans_eq (ENNReal.ofReal_add hC hpos).symm))

private theorem tile_shifted_twoTerm_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX₀ : ∀ ω, 0 ≤ X ω)
    {A B C p s t : ℝ} (hC : 0 ≤ C) (hp : 1 ≤ p) (hs : 0 < s) (ht : 0 < t)
    (h : Probability.IsDeterministicShiftTwoTermOneSidedOrlicz μ (gammaSigma s)
      (gammaSigma t) X C A B) :
    eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
      (C + (gammaMomentConst s * p ^ s⁻¹ * A + gammaMomentConst t * p ^ t⁻¹ * B)) := by
  obtain ⟨Y, Z, hS, hT, hA, hB, hX, hY, hZ, hdom, hy, hz⟩ :=
    Probability.deterministicShiftTwoTermOneSidedOrlicz_iff_exists.mp h
  let W := fun ω => max 0 (X ω - C)
  have hw : Measurable W := measurable_const.max (hX.sub measurable_const)
  have hW : Probability.IsTwoTermBigOWith μ (gammaSigma s) (gammaSigma t) W A B := by
    refine ⟨fun ω => max 0 (Y ω), fun ω => max 0 (Z ω), hS, hT, hA, hB, hw,
      measurable_const.max hY, measurable_const.max hZ, ?_,
      tile_positivePart_tail hA hy, tile_positivePart_tail hB hz⟩
    intro ω
    apply max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    exact (sub_le_iff_le_add.mpr (by linarith only [hdom ω])).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  have hwb := composite_eLpNorm_twoTerm (fun _ => le_max_left _ _) hs ht hp hW
  have h1 : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have hc : eLpNorm (fun _ : Ω => C) (ENNReal.ofReal p) μ = ENNReal.ofReal C := by
    rw [eLpNorm_const C hp0 (IsProbabilityMeasure.ne_zero μ), measure_univ,
      ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hC]
  have hdom' : eLpNorm X (ENNReal.ofReal p) μ ≤
      eLpNorm ((fun _ : Ω => C) + W) (ENNReal.ofReal p) μ := by
    apply eLpNorm_mono_ae_real hX.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX₀ ω)]
      have hh : X ω - C ≤ W ω := le_max_right _ _
      change X ω ≤ C + W ω
      linarith only [hh]
  have hnonneg (σ A₁ : ℝ) (hσ : 0 < σ) (hA₁ : 0 < A₁) :
      0 ≤ gammaMomentConst σ * p ^ σ⁻¹ * A₁ :=
    mul_nonneg (mul_nonneg (gammaMomentConst_pos hσ).le
      (Real.rpow_nonneg (zero_le_one.trans hp) _)) hA₁.le
  exact hdom'.trans ((eLpNorm_add_le h1).trans ((add_le_add hc.le hwb).trans_eq
    (ENNReal.ofReal_add hC (add_nonneg (hnonneg s A hs hA) (hnonneg t B ht hB))).symm))

private theorem eLpNorm_mul_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {a B : ℝ} {p : ℝ≥0∞}
    (ha : 0 ≤ a) (h : eLpNorm X p μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => a * X ω) p μ ≤ ENNReal.ofReal (a * B) := by
  change eLpNorm (a • X) p μ ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ha,
    ENNReal.ofReal_mul ha]
  exact mul_le_mul_right h _

/-- The two normalized ellipticity factors on the centered tile at the
cutoff scale. The positive cutoff viscosity is arbitrary. -/
theorem cutoff_tile_ellipticity_moments (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ c C γ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : {v : ℝ // 0 < v}) (p : ℝ), 1 ≤ p →
          let M := cutoffABKModel P hP ν
          let q : CoarseEllipticityExponent := .finite ⟨2, by norm_num⟩
          let s := (1 / 512 : ℝ)
          let a := (effectiveDiffusivity P hP m ν : ℝ)
          eLpNorm (fun ω => a * Observable.cutoffLowerEllipticityInv M m m s (by norm_num) q ω)
            (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤
              ENNReal.ofReal (C * (1 + Real.exp (-c / γ) * p ^ (32 / 15 : ℝ))) ∧
          eLpNorm (fun ω => a⁻¹ * Observable.cutoffUpperEllipticity M m m s (by norm_num) q ω)
            (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤
              ENNReal.ofReal (C * (1 + γ * p + Real.exp (-c / γ) * p ^ (16 / 5 : ℝ))) := by
  obtain ⟨Ccg, hCcg, hcg⟩ := Algsuperdiff.Frozen.Section3.coarse_ellipticity_bounds d
  obtain ⟨E₀, _, g₀, _, hg₀, _, hg₀E, hg₀s, hstate⟩ := cutoff_induction_state d cstar
  obtain ⟨g₁, hg₁, _, hcomp⟩ := cutoff_effectiveDiffusivity_comparison d cstar hcstar
  let E : {e : ℝ // 1 ≤ e} :=
    ⟨max E₀.1 (max (Real.exp (Ccg / (1 / 16))) cstar⁻¹), E₀.2.trans (le_max_left _ _)⟩
  let c := Ccg⁻¹ * E.1⁻¹ ^ 2
  let g := min (min g₀ g₁) (min (E.1⁻¹ ^ 10) (c / 1024))
  have hE : 0 < E.1 := zero_lt_one.trans_le E.2
  have hc : 0 < c := mul_pos (inv_pos.mpr hCcg) (pow_pos (inv_pos.mpr hE) _)
  have hg : 0 < g := lt_min (lt_min hg₀ hg₁)
    (lt_min (pow_pos (inv_pos.mpr hE) _) (div_pos hc (by norm_num)))
  have hgg₀ : g ≤ g₀ := (min_le_left _ _).trans (min_le_left _ _)
  let s := (1 / 512 : ℝ)
  let K := Ccg * cstar⁻¹ * s * s⁻¹ ^ 3
  have hK : 0 < K := mul_pos
    (mul_pos (mul_pos hCcg (inv_pos.mpr hcstar)) (by norm_num : 0 < s))
    (pow_pos (inv_pos.mpr (by norm_num : 0 < s)) _)
  let D := 1 + Ccg + gammaMomentConst (15 / 32) + gammaMomentConst (15 / 48) +
    gammaMomentConst 1 * K
  let C := 5 * D
  have hD₁ : Ccg ≤ D := by
    dsimp only [D]
    have h₁ := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 15 / 32)).le
    have h₂ := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 15 / 48)).le
    have h₃ := mul_nonneg (gammaMomentConst_pos zero_lt_one).le hK.le
    linarith only [h₁, h₂, h₃]
  have hD₂ : gammaMomentConst (15 / 32) ≤ D := by
    have h₂ := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 15 / 48)).le
    have h₃ := mul_nonneg (gammaMomentConst_pos zero_lt_one).le hK.le
    dsimp only [D]
    linarith only [hCcg, h₂, h₃]
  have hD₃ : gammaMomentConst (15 / 48) ≤ D := by
    have h₁ := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 15 / 32)).le
    have h₃ := mul_nonneg (gammaMomentConst_pos zero_lt_one).le hK.le
    dsimp only [D]
    linarith only [hCcg, h₁, h₃]
  have hD₄ : gammaMomentConst 1 * K ≤ D := by
    have h₁ := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 15 / 32)).le
    have h₂ := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 15 / 48)).le
    dsimp only [D]
    linarith only [hCcg, h₁, h₂]
  refine ⟨c, C, g, hc, mul_pos (by norm_num) (hCcg.trans_le hD₁), hg,
    (mul_le_mul_of_nonneg_left hgg₀ (by norm_num)).trans hg₀s, ?_⟩
  intro γ hγ hγg P hP m ν p hp M q s' a
  have hcs : Disorder.cstar M = cstar := cutoffABKModel_cstar P hP ν
  have hγg₀ := hγg.trans hgg₀
  have hγg₁ : γ ≤ g₁ := hγg.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγE : γ ≤ E.1⁻¹ ^ (10 : ℕ) := hγg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγc : γ ≤ c / 1024 := hγg.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγsmall : γ ≤ 1 / 4096 := by
    have h8 := (mul_le_mul_of_nonneg_left hγg₀ (by norm_num : (0 : ℝ) ≤ 8)).trans hg₀s
    linarith only [h8]
  have hstate' : Algsuperdiff.Frozen.Section3.inductionState M (m - 1) E :=
    Algsuperdiff.Section3.Provider.Induction.inductionState_mono_E
      (hstate γ hγ hγg₀ P hP m ν) (le_max_left _ _)
  have hsWin : s' ∈ Set.Icc (M.gamma / 2 + Real.exp (-(c * M.gamma⁻¹))) 1 :=
    ⟨tile_window hγ hγsmall hγc, by norm_num [s']⟩
  have hEcg : max (Real.exp (Ccg / (1 / 16))) (Disorder.cstar M)⁻¹ ≤ E.1 := by
    rw [hcs]
    exact le_max_right _ _
  obtain ⟨hl, hu⟩ := hcg M m E hstate' (1 / 16) (by norm_num) hEcg
    (inv_pow_ten_gate E.2 hγ hγE) q s' hsWin
  let f := Observable.cutoffLowerEllipticityInv M m m s' (by norm_num [s']) q
  let u := Observable.cutoffUpperEllipticity M m m s' (by norm_num [s']) q
  let b := (Annealed.sigmaBar M (m - 1) : ℝ)
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  let τ := Real.exp (-c / γ)
  have hτ : 0 < τ := Real.exp_pos _
  have hτeq : Real.exp (-(c * M.gamma⁻¹)) = τ := by
    change Real.exp (-(c * γ⁻¹)) = _
    dsimp only [τ]
    rw [div_eq_mul_inv, neg_mul]
  have hb := (Annealed.sigmaBar M (m - 1)).2
  have ha := (effectiveDiffusivity P hP m ν).2
  have hq : 0 ≤ 2 * s - γ := by dsimp only [s]; linarith only [hγsmall]
  have hinv : (2 * s - γ)⁻¹ ≤ s⁻¹ := by
    apply inv_anti₀ (by norm_num [s])
    dsimp only [s]
    linarith only [hγsmall]
  have hL : lowerEllipticityProfile Ccg M.gamma s' q ≤ Ccg := by
    change (if (2 : ℝ) < 2 then _ else _) ≤ _
    rw [ite_eq_right (lt_irrefl _)]
    change Ccg * s * (2 * s - γ)⁻¹ ≤ Ccg
    calc
      _ ≤ Ccg * s * s⁻¹ := mul_le_mul_of_nonneg_left hinv (mul_nonneg hCcg.le (by norm_num [s]))
      _ = Ccg := by rw [mul_assoc, mul_inv_cancel₀ (by norm_num [s]), mul_one]
  let L := fun ω => f ω * b
  let U := fun ω => u ω * b⁻¹
  have hL₀ (ω : Cutoff.CutoffSample d) : 0 ≤ L ω :=
    mul_nonneg (Observable.cutoffLowerEllipticityInv_nonneg M m m s' _ q ω) hb.le
  have hU₀ (ω : Cutoff.CutoffSample d) : 0 ≤ U ω :=
    mul_nonneg (Observable.cutoffUpperEllipticity_nonneg M m m s' _ q ω) (inv_nonneg.mpr hb.le)
  obtain ⟨Y, hY⟩ := hl
  have hLtail : IsBigOWith μ (gammaSigma (15 / 32)) Y τ := by
    rw [← hτeq, show (15 / 32 : ℝ) = (1 - 1 / 16) / 2 by norm_num]
    exact hY.tail
  have hLm : Measurable L := hY.measurable_observable m (by omega)
  have hLp := tile_oneTerm_norm hLm hY.measurable_witness hL₀ hCcg.le hτ hp
    (by norm_num : (0 : ℝ) < 15 / 32)
    (fun ω => (hY.dominates ω m (by omega)).trans (add_le_add_left hL _)) hLtail
  have hu' : Probability.IsDeterministicShiftTwoTermOneSidedOrlicz μ
      (gammaSigma 1) (gammaSigma (15 / 48)) U Ccg
      (Ccg * cstar⁻¹ * s * γ * (2 * s - γ)⁻¹ ^ 3) τ := by
    rw [← hτeq, show (15 / 48 : ℝ) = (1 - 1 / 16) / 3 by norm_num, ← hcs]
    exact hu
  have hUp := tile_shifted_twoTerm_norm hU₀ hCcg.le hp zero_lt_one
    (by norm_num : (0 : ℝ) < 15 / 48) hu'
  rw [show (15 / 32 : ℝ)⁻¹ = 32 / 15 by norm_num] at hLp
  rw [inv_one, Real.rpow_one, show (15 / 48 : ℝ)⁻¹ = 16 / 5 by norm_num] at hUp
  have hscale : Ccg * cstar⁻¹ * s * γ * (2 * s - γ)⁻¹ ^ 3 ≤ K * γ := by
    calc
      _ ≤ Ccg * cstar⁻¹ * s * γ * s⁻¹ ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hq) hinv 3)
          (mul_nonneg (mul_nonneg (mul_nonneg hCcg.le (inv_nonneg.mpr hcstar.le))
            (by norm_num [s])) hγ.le)
      _ = _ := by dsimp only [K]; ring
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hDL : eLpNorm L (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (D * (1 + τ * p ^ (32 / 15 : ℝ))) := by
    apply hLp.trans (ENNReal.ofReal_le_ofReal _)
    rw [mul_add, mul_one]
    apply add_le_add hD₁
    rw [mul_comm τ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD₂ (Real.rpow_nonneg hp₀ _)) hτ.le
  have hDU : eLpNorm U (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (D * (1 + γ * p + τ * p ^ (16 / 5 : ℝ))) := by
    apply hUp.trans (ENNReal.ofReal_le_ofReal _)
    have h₁ : gammaMomentConst 1 * p *
        (Ccg * cstar⁻¹ * s * γ * (2 * s - γ)⁻¹ ^ 3) ≤ D * (γ * p) := by
      calc
        _ ≤ gammaMomentConst 1 * p * (K * γ) :=
          mul_le_mul_of_nonneg_left hscale (mul_nonneg (gammaMomentConst_pos zero_lt_one).le hp₀)
        _ = (gammaMomentConst 1 * K) * (γ * p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hD₄ (mul_nonneg hγ.le hp₀)
    have h₂ : gammaMomentConst (15 / 48) * p ^ (16 / 5 : ℝ) * τ ≤
        D * (τ * p ^ (16 / 5 : ℝ)) := by
      rw [mul_comm τ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hD₃ (Real.rpow_nonneg hp₀ _)) hτ.le
    rw [mul_add, mul_add, mul_one]
    linarith only [hD₁, h₁, h₂]
  obtain ⟨hlo, hhi⟩ := hcomp γ hγ hγg₁ P hP (m - 1) ν 1
  norm_num only [Nat.cast_one, sub_add_cancel] at hlo hhi
  rw [effectiveDiffusivity_eq_sigmaBar P hP (m - 1) ν] at hlo hhi
  change 3 / 5 * b ≤ a at hlo
  change a ≤ 5 / 3 * (3 : ℝ) ^ (γ * 1) * b at hhi
  have hrup : a / b ≤ 5 := (div_le_iff₀ hb).mpr (by
    have h3 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (show γ * 1 ≤ 1 by linarith only [hγsmall])
    rw [Real.rpow_one] at h3
    exact hhi.trans (by
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 5 / 3)) hb.le
      norm_num at hh
      simpa only [mul_one] using hh))
  have hrlo : b / a ≤ 5 := (div_le_iff₀ ha).mpr (by linarith only [hlo, ha.le])
  have hDpos : 0 ≤ D := hCcg.le.trans hD₁
  have hR₁ : 0 ≤ 1 + τ * p ^ (32 / 15 : ℝ) := by positivity
  have hR₂ : 0 ≤ 1 + γ * p + τ * p ^ (16 / 5 : ℝ) := by positivity
  have hlf : (fun ω => a * f ω) = (fun ω => (a / b) * L ω) := by
    funext ω
    dsimp only [L]
    field_simp [show b ≠ 0 from hb.ne']
  have huf : (fun ω => a⁻¹ * u ω) = (fun ω => (b / a) * U ω) := by
    funext ω
    dsimp only [U]
    field_simp [show b ≠ 0 from hb.ne', show a ≠ 0 from ha.ne']
  change eLpNorm (fun ω => a * f ω) _ μ ≤ ENNReal.ofReal (C * _) ∧
    eLpNorm (fun ω => a⁻¹ * u ω) _ μ ≤ ENNReal.ofReal (C * _)
  constructor
  · rw [hlf]
    refine (eLpNorm_mul_of_bound (div_nonneg ha.le hb.le) hDL).trans
      (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [C]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hrup (mul_nonneg hDpos hR₁)
  · rw [huf]
    refine (eLpNorm_mul_of_bound (div_nonneg hb.le ha.le) hDU).trans
      (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [C]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hrlo (mul_nonneg hDpos hR₂)

end SpontaneousStochasticity.Composite
