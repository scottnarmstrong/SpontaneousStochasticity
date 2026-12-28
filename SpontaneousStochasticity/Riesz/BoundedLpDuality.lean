module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Lᵖ duality from bounded tests on a finite measure space -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory
open scoped ENNReal

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem rieszDualTest_norm {p : ℝ} (hp : 2 ≤ p) (x : H) :
    ‖‖x‖ ^ (p - 2) • x‖ = ‖x‖ ^ (p - 1) := by
  by_cases hx : x = 0
  · subst x
    simp only [smul_zero, norm_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hpos := norm_pos_iff.mpr hx
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_add_one hpos.ne', sub_add_eq_add_sub]
    congr 1
    ring

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem rieszDualTest_inner {p : ℝ} (hp : 2 ≤ p) (x : H) :
    inner ℝ (‖x‖ ^ (p - 2) • x) x = ‖x‖ ^ p := by
  by_cases hx : x = 0
  · subst x
    simp only [smul_zero, inner_zero_left, norm_zero, Real.zero_rpow (by linarith : p ≠ 0)]
  · have hpos := norm_pos_iff.mpr hx
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, ← Real.rpow_natCast,
      ← Real.rpow_add hpos, Nat.cast_two, sub_add_cancel]

private theorem rpow_le_of_le_mul_rpow_conjugate {p q a K : ℝ} (hpq : p.HolderConjugate q)
    (ha : 0 ≤ a) (hK : 0 ≤ K) (h : a ≤ K * a ^ q⁻¹) : a ≤ K ^ p := by
  by_cases hz : a = 0
  · rw [hz]
    exact Real.rpow_nonneg hK _
  have ha' := lt_of_le_of_ne ha (Ne.symm hz)
  have he : a ^ p⁻¹ ≤ K := by
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos ha' q⁻¹)).2 h
    have hr : a ^ p⁻¹ = a / a ^ q⁻¹ := by
      rw [← hpq.symm.one_sub_inv, Real.rpow_sub ha', Real.rpow_one]
    exact hr.le.trans hh
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg ha p⁻¹) he hpq.pos.le
  rwa [← Real.rpow_mul ha, inv_mul_cancel₀ hpq.ne_zero, Real.rpow_one] at hh

/-- Bounded measurable dual tests suffice to establish Lᵖ membership and the
norm bound, even though the input is given initially only as an L² class. -/
theorem memLp_eLpNorm_le_of_riesz_bounded_dual_tests (u : Lp H 2 μ)
    {p q K : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q) (hK : 0 ≤ K)
    (h : ∀ (g : Ω → H), Measurable g → (∃ B : ℝ, ∀ ω, ‖g ω‖ ≤ B) →
      ∀ G : Lp H 2 μ, (⇑G) =ᵐ[μ] g →
        |inner ℝ G u| ≤ K * lpNorm g (ENNReal.ofReal q) μ) :
    MemLp (⇑u) (ENNReal.ofReal p) μ ∧ eLpNorm (⇑u) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal K := by
  let S (n : ℕ) := {ω : Ω | ‖u ω‖ ≤ (n : ℝ)}
  have hm := (Lp.stronglyMeasurable u).measurable
  have hs (n : ℕ) : MeasurableSet (S n) := measurableSet_le hm.norm measurable_const
  let g (n : ℕ) := (S n).indicator (fun ω => ‖u ω‖ ^ (p - 2) • u ω)
  have hgm (n : ℕ) : Measurable (g n) := ((hm.norm.pow_const _).smul hm).indicator (hs n)
  have hgb (n : ℕ) (ω : Ω) : ‖g n ω‖ ≤ (n : ℝ) ^ (p - 1) := by
    by_cases hw : ω ∈ S n
    · dsimp only [g]
      rw [Set.indicator_of_mem hw, rieszDualTest_norm hp]
      exact Real.rpow_le_rpow (norm_nonneg _) hw (by linarith)
    · dsimp only [g]
      rw [Set.indicator_of_notMem hw, norm_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  let M (n : ℕ) := (S n).indicator (fun ω => ‖u ω‖ ^ p)
  have hM (n : ℕ) (ω : Ω) : 0 ≤ M n ω := Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) ω
  have hMg (n : ℕ) (ω : Ω) : ‖g n ω‖ ^ q = M n ω := by
    by_cases hw : ω ∈ S n
    · dsimp only [g, M]
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, rieszDualTest_norm hp,
        ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
    · dsimp only [g, M]
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, norm_zero, Real.zero_rpow hpq.symm.ne_zero]
  have hMu (n : ℕ) (ω : Ω) : inner ℝ (g n ω) (u ω) = M n ω := by
    by_cases hw : ω ∈ S n
    · dsimp only [g, M]
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, rieszDualTest_inner hp]
    · dsimp only [g, M]
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, inner_zero_left]
  have hgLp (n : ℕ) (r : ℝ≥0∞) : MemLp (g n) r μ :=
    MemLp.of_bound (hgm n).aestronglyMeasurable _ (ae_of_all _ (hgb n))
  have hMi (n : ℕ) : Integrable (M n) μ := by
    have hi := (hgLp n (ENNReal.ofReal q)).integrable_norm_rpow
      (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hpq.symm.nonneg] at hi
    exact hi.congr (ae_of_all _ (hMg n))
  have hstep (n : ℕ) : (∫ ω, M n ω ∂μ) ≤ K ^ p := by
    let G := (hgLp n 2).toLp (g n)
    have hG := (hgLp n 2).coeFn_toLp
    have hh := h (g n) (hgm n) ⟨_, hgb n⟩ G hG
    rw [L2.inner_def, integral_congr_ae (hG.mono fun ω hx =>
      (congrArg (fun z : H => inner ℝ z (u ω)) hx).trans (hMu n ω)),
      abs_of_nonneg (integral_nonneg (hM n)), lpNorm_eq_integral_norm_rpow_toReal
        (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos) ENNReal.ofReal_ne_top (hgm n).aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.symm.nonneg] at hh
    simp_rw [hMg] at hh
    exact rpow_le_of_le_mul_rpow_conjugate hpq (integral_nonneg (hM n)) hK hh
  let L (n : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (M n ω)
  have hLm (n : ℕ) : Measurable (L n) :=
    ((hm.norm.pow_const p).indicator (hs n)).ennreal_ofReal
  have hLmono : Monotone L := by
    intro m n hmn ω
    have hsub : S m ⊆ S n := by
      intro x hx
      exact show ‖u x‖ ≤ n from (show ‖u x‖ ≤ m from hx).trans (Nat.cast_le.mpr hmn)
    exact ENNReal.ofReal_le_ofReal (Set.indicator_le_indicator_of_subset hsub
      (fun x => Real.rpow_nonneg (norm_nonneg (u x)) p) ω)
  have hLsup (ω : Ω) : (⨆ n, L n ω) = ENNReal.ofReal (‖u ω‖ ^ p) := by
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hw : ω ∈ S n
      · dsimp only [L, M]
        rw [Set.indicator_of_mem hw]
      · dsimp only [L, M]
        rw [Set.indicator_of_notMem hw, ENNReal.ofReal_zero]
        exact bot_le
    · obtain ⟨n, hn⟩ := exists_nat_ge ‖u ω‖
      have he : L n ω = ENNReal.ofReal (‖u ω‖ ^ p) := by
        dsimp only [L, M]
        rw [Set.indicator_of_mem (show ω ∈ S n from hn)]
      exact he.ge.trans (le_iSup (fun n => L n ω) n)
  have hIntegral : (∫⁻ ω, ‖u ω‖ₑ ^ p ∂μ) ≤ ENNReal.ofReal (K ^ p) := by
    have hl (ω : Ω) : ‖u ω‖ₑ ^ p = ENNReal.ofReal (‖u ω‖ ^ p) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.nonneg, ofReal_norm]
    simp_rw [hl, ← hLsup]
    rw [lintegral_iSup hLm hLmono]
    apply iSup_le
    intro n
    rw [show (∫⁻ ω, L n ω ∂μ) = ENNReal.ofReal (∫ ω, M n ω ∂μ) from
      (ofReal_integral_eq_lintegral_ofReal (hMi n) (ae_of_all _ (hM n))).symm]
    exact ENNReal.ofReal_le_ofReal (hstep n)
  have hbound : eLpNorm (⇑u) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal K := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos)
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable u), ENNReal.toReal_ofReal hpq.nonneg, one_div]
    refine (ENNReal.rpow_le_rpow hIntegral hpq.inv_nonneg).trans_eq ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg hK hpq.nonneg, ← ENNReal.rpow_mul, mul_inv_cancel₀ hpq.ne_zero,
      ENNReal.rpow_one]
  have hmem : MemLp (⇑u) (ENNReal.ofReal p) μ :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hmem, hbound⟩

end SpontaneousStochasticity.Riesz
