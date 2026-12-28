module

public import SpontaneousStochasticity.BlockExpansion.FourthMoment.Gauge
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Fluctuations of the weighted sum of fine scores -/

public section

namespace SpontaneousStochasticity.BlockExpansion.FourthMoment

open MeasureTheory Homogenization
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem mean_bound {X : ShellSequence d → ℝ≥0∞} (hX : Measurable X)
    {r : ℝ} (hr : 0 ≤ r) (hn : eLpNorm X 4 P.toMeasure ≤ ENNReal.ofReal r) :
    (∫ ω, (X ω).toReal ∂P.toMeasure) ≤ r := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ =>
    ENNReal.toReal_nonneg) hX.ennreal_toReal.aestronglyMeasurable]
  have h1 := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans hn
  rw [eLpNorm_one_eq_lintegral_enorm hX.aestronglyMeasurable] at h1
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans h1)).trans_eq
      (ENNReal.toReal_ofReal hr)

private theorem split_sum {ι : Type*} (S : Finset ι) (X H : ι → ℝ≥0∞) (b : ι → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ i ∈ S, b i ≤ r) (hf : ∀ i ∈ S, X i < ∞) :
    ∑ i ∈ S, (1 + H i) ^ 2 * X i ≤ ENNReal.ofReal (S.card * r) +
      (‖∑ i ∈ S, ((X i).toReal - b i)‖ₑ + ∑ i ∈ S, excess (H i) * X i) := by
  have he (i : ι) : (1 + H i) ^ 2 * X i = X i + excess (H i) * X i := by
    unfold excess
    ring
  simp_rw [he, Finset.sum_add_distrib, ← add_assoc]
  apply add_le_add_left
  rw [← ofReal_norm, ← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]
  have he' : (∑ i ∈ S, X i) = ENNReal.ofReal (∑ i ∈ S, (X i).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun i hi => (ENNReal.ofReal_toReal (hf i hi).ne).symm
  rw [he']
  apply ENNReal.ofReal_le_ofReal
  have h := Finset.sum_le_card_nsmul S b r hb
  rw [nsmul_eq_mul] at h
  rw [Finset.sum_sub_distrib, Real.norm_eq_abs]
  exact sub_le_iff_le_add'.mp ((sub_le_sub_left h _).trans (le_abs_self _))

private theorem larger_window {m : ℤ} {y : Vec d} :
    cube y (m+1) ⊆ cube y (m+2) := by
  rw [cube, cube, Classical.openCube_eq_supBall _ (by positivity),
    Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))

/-- The enlarged window and the real version of the score allow application
of Lemma 5.2 to the unweighted centered sum. -/
private theorem real_score {X : ShellSequence d → ℝ≥0∞} {m : ℤ} {y : Vec d}
    (hX : @Measurable _ _ (Shell.lowerSigma m (cube y (m+1))) _ X)
    {r : ℝ} (hn : eLpNorm X 4 P.toMeasure ≤ ENNReal.ofReal r) :
    let Y := fun ω => (X ω).toReal
    (MemLp Y 4 P.toMeasure ∧
      @Measurable _ _ (Shell.lowerSigma m (cube y (m+2))) _ Y) ∧
      eLpNorm Y 4 P.toMeasure ≤ ENNReal.ofReal r := by
  intro Y
  have hm : Measurable Y :=
    (hX.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl).ennreal_toReal
  have hY : eLpNorm Y 4 P.toMeasure ≤ ENNReal.ofReal r := by
    refine (eLpNorm_mono_enorm_ae hm.aestronglyMeasurable ?_).trans hn
    filter_upwards with ω
    rw [Real.enorm_eq_ofReal (show 0 ≤ Y ω from ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_toReal_le
  exact ⟨⟨hY.trans_lt ENNReal.ofReal_lt_top,
    (hX.mono (Shell.restrictionSigma_mono le_rfl larger_window) le_rfl).ennreal_toReal⟩, hY⟩

/-- Separate the deterministic mean, the centered fluctuation and the
contribution of the upper shells, before normalization by the large volume. -/
theorem sum_fluctuation (hP : ShellLaw d γ cstar P) {m : ℤ} (S : Finset (Vec d))
    (X H : Vec d → ShellSequence d → ℝ≥0∞)
    {r L B : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hx : ∀ y, @Measurable _ _ (Shell.lowerSigma m (cube y (m+1))) _ (X y))
    (hf : ∀ y, ∀ᵐ ω ∂P.toMeasure, X y ω < ∞)
    (hn : ∀ y, eLpNorm (X y) 4 P.toMeasure ≤ ENNReal.ofReal r)
    (hu : ∀ y, @Measurable _ _ (Shell.upperSigma m) _ (H y))
    (hb : ∀ y, eLpNorm (fun ω => excess (H y ω)) 4 P.toMeasure ≤ ENNReal.ofReal B)
    (hs : ∀ Y : Vec d → ShellSequence d → ℝ,
      (∀ y ∈ S, MemLp (Y y) 4 P.toMeasure ∧
        @Measurable _ _ (Shell.lowerSigma m (cube y (m+2))) _ (Y y)) →
      eLpNorm (fun ω => ∑ y ∈ S, (Y y ω - ∫ ξ, Y y ξ ∂P.toMeasure)) 4 P.toMeasure ≤
        ENNReal.ofReal (L * Real.sqrt S.card) * S.sup (fun y => eLpNorm (Y y) 4 P.toMeasure)) :
    ∃ Z : ShellSequence d → ℝ≥0∞, Measurable Z ∧
      eLpNorm Z 4 P.toMeasure ≤ ENNReal.ofReal ((L * Real.sqrt S.card + S.card * B) * r) ∧
      ∀ᵐ ω ∂P.toMeasure, ∑ y ∈ S, (1 + H y ω) ^ 2 * X y ω ≤
        ENNReal.ofReal (S.card * r) + Z ω := by
  let Y (y : Vec d) (ω : ShellSequence d) := (X y ω).toReal
  let b (y : Vec d) := ∫ ω, Y y ω ∂P.toMeasure
  let F (ω : ShellSequence d) := ∑ y ∈ S, (Y y ω - b y)
  let W (y : Vec d) (ω : ShellSequence d) := excess (H y ω) * X y ω
  have hm (y : Vec d) := (hx y).mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hF : Measurable F := Finset.measurable_fun_sum S fun y _ =>
    (hm y).ennreal_toReal.sub measurable_const
  have he (y : Vec d) : @Measurable _ _ (Shell.upperSigma m) _
      (fun ω => excess (H y ω)) :=
    ((hu y).add (hu y)).add ((hu y).pow_const _)
  have hW (y : Vec d) : Measurable (W y) :=
    ((he y).mono (Shell.restrictionSigma_le_ambient _ _) le_rfl).mul (hm y)
  have hwSum : Measurable (∑ y ∈ S, W y) := by
    simp_rw [← show (fun ω => ∑ y ∈ S, W y ω) = ∑ y ∈ S, W y from
      funext fun _ => (Finset.sum_apply ..).symm]
    exact Finset.measurable_fun_sum S fun y _ => hW y
  refine ⟨(fun ω => ‖F ω‖ₑ) + ∑ y ∈ S, W y,
    hF.enorm.add hwSum, ?_, ?_⟩
  · have hy (y : Vec d) := real_score (hx y) (hn y)
    have hcent : eLpNorm F 4 P.toMeasure ≤ ENNReal.ofReal (L * Real.sqrt S.card) *
        ENNReal.ofReal r :=
      (hs Y (fun y _ => (hy y).1)).trans
        (mul_le_mul_right (Finset.sup_le fun y _ => (hy y).2) _)
    have hw (y : Vec d) : eLpNorm (W y) 4 P.toMeasure ≤
        ENNReal.ofReal B * ENNReal.ofReal r := by
      unfold W
      rw [separated_norm hP (hx y) (he y)]
      exact mul_le_mul' (hb y) (hn y)
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [eLpNorm_enorm F hF.aestronglyMeasurable, add_mul,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (show 0 ≤ L * Real.sqrt S.card by positivity),
      mul_assoc (S.card : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_mul hB, ENNReal.ofReal_natCast]
    exact add_le_add hcent ((eLpNorm_sum_le (by norm_num)).trans
      ((Finset.sum_le_card_nsmul S _ _ (fun y _ => hw y)).trans_eq (nsmul_eq_mul _ _)))
  · have ha : ∀ᵐ ω ∂P.toMeasure, ∀ y ∈ S, X y ω < ∞ :=
      (Filter.eventually_all_finite S.finite_toSet).mpr fun y _ => hf y
    filter_upwards [ha] with ω hω
    rw [Pi.add_apply, Finset.sum_apply]
    exact split_sum S (fun y => X y ω) (fun y => H y ω) b hr
      (fun y _ => mean_bound (hm y) hr (hn y)) hω

private theorem count_bounds {N : ℕ} {h : ℤ} (hh : 1 ≤ h)
    (hn : N ≤ 3 ^ (d * (h+2).toNat)) :
    (3 : ℝ) ^ (-(d : ℤ) * h) * N ≤ 3 ^ (d * 2) ∧
    (3 : ℝ) ^ (-(d : ℤ) * h) * Real.sqrt N ≤
      3 ^ (d * 2) * (3 : ℝ) ^ (-(d : ℝ) * h / 2) := by
  let a := (3 : ℝ) ^ (-(d : ℤ) * h)
  let u := (3 : ℝ) ^ (-(d : ℝ) * h / 2)
  let D := (3 : ℝ) ^ (d * 2)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have ha : 0 < a := by unfold a; positivity
  have hn' : a * N ≤ D := by
    have hc : (N : ℝ) ≤ 3 ^ (d * (h+2).toNat) := by exact_mod_cast hn
    refine (mul_le_mul_of_nonneg_left hc ha.le).trans_eq ?_
    unfold a D
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_natCast]
    congr 1
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  have hu : u ^ 2 = a := by
    unfold u a
    rw [← Real.rpow_intCast, ← Real.rpow_two, ← Real.rpow_mul (by norm_num)]
    push_cast
    congr 1
    ring
  refine ⟨hn', ?_⟩
  change a * Real.sqrt N ≤ D * u
  apply le_of_sq_le_sq _ (by unfold D u; positivity)
  rw [mul_pow, mul_pow, hu, Real.sq_sqrt (by positivity)]
  calc
    _ = (a * N) * a := by ring
    _ ≤ D ^ 2 * a := mul_le_mul_of_nonneg_right
      (hn'.trans (by nlinarith only [hD])) ha.le

/-- After normalization the mean has a fixed coefficient, while the
centered part gains the square root of the volume ratio. -/
theorem normalize_sum {h : ℤ} {N : ℕ} (hh : 1 ≤ h) (hn : N ≤ 3 ^ (d * (h+2).toNat))
    {X Z : ShellSequence d → ℝ≥0∞} (hZ : Measurable Z)
    {r A L B C : ℝ} (hr : 0 ≤ r) (ha : 0 < A) (hl : 0 < L) (hb : 0 < B)
    (hc : A * 3 ^ (d * 2) ≤ C) (hcl : A * 3 ^ (d * 2) * L ≤ C)
    (hcb : A * 3 ^ (d * 2) * B ≤ C)
    (hw : eLpNorm Z 4 P.toMeasure ≤
      ENNReal.ofReal ((L * Real.sqrt N + N * (B * Real.sqrt γ)) * r))
    (hx : ∀ᵐ ω ∂P.toMeasure, X ω ≤ ENNReal.ofReal (A * (3 : ℝ) ^ (-(d : ℤ) * h)) *
      (ENNReal.ofReal (N * r) + Z ω)) :
    ∃ W : ShellSequence d → ℝ≥0∞,
      eLpNorm W 4 P.toMeasure ≤
        ENNReal.ofReal (C * ((3 : ℝ) ^ (-(d : ℝ) * h / 2) + Real.sqrt γ) * r) ∧
      ∀ᵐ ω ∂P.toMeasure, X ω ≤ ENNReal.ofReal (C * r) + W ω := by
  let a := (3 : ℝ) ^ (-(d : ℤ) * h)
  let u := (3 : ℝ) ^ (-(d : ℝ) * h / 2)
  let D := (3 : ℝ) ^ (d * 2)
  have ha0 : 0 ≤ A * a := by unfold a; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  obtain ⟨hN, hN'⟩ := count_bounds hh hn
  let W := fun ω => ENNReal.ofReal (A * a) * Z ω
  refine ⟨W, ?_, ?_⟩
  · have hm : Measurable W := measurable_const.mul hZ
    have hW : eLpNorm W 4 P.toMeasure ≤ ENNReal.ofReal (A * a) * eLpNorm Z 4 P.toMeasure := by
      rw [ENNReal.ofReal_eq_coe_nnreal ha0]
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' hm.aestronglyMeasurable ?_ _
      filter_upwards with ω
      simp only [W, enorm_eq_self, ENNReal.ofReal_eq_coe_nnreal ha0, le_refl]
    refine (hW.trans (mul_le_mul_right hw _)).trans ?_
    rw [← ENNReal.ofReal_mul ha0]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc, mul_add, mul_add C]
    apply mul_le_mul_of_nonneg_right _ hr
    apply add_le_add
    · calc
        _ = A * L * (a * Real.sqrt N) := by ring
        _ ≤ A * L * (D * u) := mul_le_mul_of_nonneg_left hN' (by positivity)
        _ = A * D * L * u := by ring
        _ ≤ C * u := mul_le_mul_of_nonneg_right hcl hu
    · calc
        _ = A * (a * N) * B * Real.sqrt γ := by ring
        _ ≤ A * D * B * Real.sqrt γ := by gcongr
        _ ≤ C * Real.sqrt γ := mul_le_mul_of_nonneg_right hcb (Real.sqrt_nonneg _)
  · filter_upwards [hx] with ω hω
    refine hω.trans ?_
    rw [mul_add, ← ENNReal.ofReal_mul ha0]
    apply add_le_add_left
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = A * (a * N) * r := by ring
      _ ≤ C * r := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hN ha.le).trans hc) hr

end SpontaneousStochasticity.BlockExpansion.FourthMoment
