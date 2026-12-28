module

public import SpontaneousStochasticity.Deductions.Signal.Response

/-! # Stationary averaging and moment interpolation in Proposition 2.12 -/

public section

namespace SpontaneousStochasticity.Deductions.Signal

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Sharp Sharp.Spectrum
open PathResults.FreeResponse
open scoped ENNReal

noncomputable section

variable {d : ℕ} {R t : ℝ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Measurability of the spatial marginal of the signed density. -/
theorem measurable_kappa (i : Fin d) (R t : ℝ) : Measurable (kappa i R t) := by
  let F (p : (Vec d × ℝ) × Vec d) := signedDensity i R t (p.1.2,p.1.1,p.2)
  have hw (n : ℝ) : Measurable (fun p : (Vec d × ℝ) × Vec d =>
      wave i n R t p.1.2 (p.1.1-p.2)) := by
    simp only [wave, Pi.sub_apply]
    fun_prop
  have hm : Measurable F :=
    ((base_meas d R t).comp
      (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))).mul
        ((hw 2).sub (hw 1))
  exact ((hm.stronglyMeasurable.integral_prod_right' (ν := volume)).integral_prod_right'
    (ν := volume.restrict (Set.Ioc 0 t))).measurable

/-- An integrable scalar weight times a family with bounded first absolute moments
is integrable on the product space. -/
theorem weighted_product {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] {k : Y → ℝ} (hk : Integrable k ν) {G : X × Y → E}
    (hm : AEStronglyMeasurable G (μ.prod ν)) {M : ℝ}
    (hG : ∀ y, Integrable (fun x => G (x,y)) μ)
    (hM : ∀ y, (∫ x, ‖G (x,y)‖ ∂μ) ≤ M) :
    Integrable (fun p : X × Y => k p.2 • G p) (μ.prod ν) := by
  have hmeas : AEStronglyMeasurable (fun p : X × Y => k p.2 • G p) (μ.prod ν) :=
    (hk.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).smul hm
  refine (integrable_prod_iff' hmeas).2
    ⟨ae_of_all _ fun y => (hG y).smul (k y), ?_⟩
  refine (hk.norm.mul_const M).mono' hmeas.norm.prod_swap.integral_prod_right' (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [norm_smul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _)

/-- The absolute moments of the translated velocity equal those at the origin. -/
theorem stationary_moment (hP : ShellLaw d γ cstar P) (i : Fin d) (n : ℕ)
    (h : Integrable (fun j => |Sharp.drift j 0 i|^n) P.toMeasure) (y : Vec d) :
    Integrable (fun j => |Sharp.drift j y i|^n) P.toMeasure ∧
      (∫ j, |Sharp.drift j y i|^n ∂P.toMeasure) = ∫ j, |Sharp.drift j 0 i|^n ∂P.toMeasure := by
  have hm := Shell.measurePreserving_translate hP y
  have he : (fun j => |Sharp.drift j y i|^n) =
      (fun j => |Sharp.drift j 0 i|^n) ∘ ShellField.translateSequence y := by
    funext j
    rw [Function.comp_apply, drift_translate, zero_add]
  rw [he]
  refine ⟨hm.integrable_comp_of_integrable h, ?_⟩
  exact (integral_map hm.measurable.aemeasurable
    (h.aestronglyMeasurable.mono_ac hm.map_eq.absolutelyContinuous)).symm.trans
      (congrArg (fun μ => ∫ j, |Sharp.drift j 0 i|^n ∂μ) hm.map_eq)

/-- Hölder in the spatial measure gives the fourth-power estimate for the
stationary form of the integral Minkowski inequality. -/
private theorem fourth_power_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : Integrable (fun x => |f x|^4) μ) :
    (∫ x, |f x| ∂μ)^4 ≤ (μ.real Set.univ)^3 * ∫ x, |f x|^4 ∂μ := by
  have hpq : (4 : ℝ).HolderConjugate (4/3) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have eq4 (z : ℝ) : z^(4 : ℝ) = z^(4 : ℕ) := Real.rpow_natCast z 4
  have hm : AEStronglyMeasurable (fun x => |f x|) μ := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have h4 : MemLp (fun x => |f x|) (ENNReal.ofReal 4) μ := by
    apply (integrable_norm_rpow_iff hm (by norm_num) (by simp)).1
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4),
      Real.norm_eq_abs, abs_abs, eq4] using h
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun x => abs_nonneg (f x)) (ae_of_all _ fun _ => zero_le_one)
    h4 (memLp_const (1 : ℝ))
  have he : (1 / (4 / 3) : ℝ) = 3/4 := by norm_num
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, he, eq4] at hh
  have hn : 0 ≤ ∫ x, |f x|^4 ∂μ := integral_nonneg fun _ => by positivity
  calc
    _ ≤ _ := pow_le_pow_left₀ (integral_nonneg (μ := μ) fun x => abs_nonneg (f x)) hh 4
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn,
        ← Real.rpow_mul_natCast (by positivity : 0 ≤ μ.real Set.univ),
        show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num,
        show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num,
        Real.rpow_one, Real.rpow_natCast, mul_comm]

/-- The spatial average is a measurable observation of the shell. -/
theorem measurable_averageDrift (i : Fin d) (R t : ℝ) :
    Measurable (averageDrift i R t) :=
  ((((measurable_kappa i R t).comp measurable_snd).mul (measurable_drift_joint i)
    ).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Minkowski's bound for the fourth moment of the stationary convolution. -/
theorem averageDrift_fourth (hP : ShellLaw d γ cstar P) (i : Fin d) (hR : 0 < R)
    (ht : 0 < t) (h₄ : Integrable (fun j => |Sharp.drift j 0 i|^4) P.toMeasure) :
    Integrable (fun j => |averageDrift i R t j|^4) P.toMeasure ∧
      (∫ j, |averageDrift i R t j|^4 ∂P.toMeasure) ≤
        (costBound*t)^4 * ∫ j, |Sharp.drift j 0 i|^4 ∂P.toMeasure := by
  let k := kappa i R t
  let μ := P.toMeasure
  let ν := (volume : Measure (Vec d)).withDensity (fun y => ENNReal.ofReal |k y|)
  let b := ∫ j, |Sharp.drift j 0 i|^4 ∂μ
  let A := ∫ y, |k y|
  obtain ⟨hk, hA⟩ := kappa_bound i hR ht
  have hkm : Measurable k := measurable_kappa i R t
  let _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hk.abs.2
  have hdens : Measurable (fun y => ENNReal.ofReal |k y|) := hkm.abs.ennreal_ofReal
  have hint (f : Vec d → ℝ) :
      (∫ y, f y ∂ν) = ∫ y, |k y| * f y := by
    rw [integral_withDensity_eq_integral_toReal_smul hdens (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  have hmass : ν.real Set.univ = A := by
    simpa only [integral_const, smul_eq_mul, mul_one] using hint (fun _ => 1)
  let G (p : ShellSequence d × Vec d) := |Sharp.drift p.1 p.2 i|^4
  have hG := stationary_moment hP i 4 h₄
  have hmG : Measurable G := (measurable_drift_joint i).abs.pow_const 4
  have hi : Integrable G (μ.prod ν) := by
    refine (integrable_prod_iff' hmG.aestronglyMeasurable).2
      ⟨ae_of_all _ fun y => (hG y).1, (integrable_const b).congr (ae_of_all _ fun y => ?_)⟩
    simpa only [G, Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)] using (hG y).2.symm
  have hkG (j : ShellSequence d) :
      |averageDrift i R t j| ≤ ∫ y, |Sharp.drift j y i| ∂ν := by
    rw [hint]
    simpa only [averageDrift, Real.norm_eq_abs, abs_mul] using
      (norm_integral_le_integral_norm (fun y => k y * Sharp.drift j y i))
  have hj : ∀ᵐ j ∂μ, |averageDrift i R t j|^4 ≤ A^3 * ∫ y, G (j,y) ∂ν := by
    filter_upwards [hi.prod_right_ae] with j hj
    have hm : AEStronglyMeasurable (fun y => Sharp.drift j y i) ν :=
      ((measurable_drift_joint i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hb := fourth_power_integral hm hj
    rw [hmass] at hb
    exact (pow_le_pow_left₀ (abs_nonneg _) (hkG j) 4).trans hb
  have hmeas := measurable_averageDrift i R t
  have hW : Integrable (fun j => |averageDrift i R t j|^4) μ :=
    (hi.integral_prod_left.const_mul (A^3)).mono' (hmeas.abs.pow_const 4).aestronglyMeasurable
      (hj.mono fun j hj => by rw [Real.norm_of_nonneg (by positivity)]; exact hj)
  refine ⟨hW, (integral_mono_ae hW (hi.integral_prod_left.const_mul (A^3)) hj).trans ?_⟩
  rw [integral_const_mul, integral_integral_swap hi]
  simp_rw [show ∀ y, (∫ j, G (j,y) ∂μ) = b from fun y => (hG y).2]
  rw [integral_const, smul_eq_mul, hmass, ← mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) hA 4)
      (integral_nonneg fun _ => by positivity)

/-- Interpolation between the first and fourth moments, with the exponents
cleared to avoid dividing by a moment that could vanish. -/
theorem moment_interpolation {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (h₄ : Integrable (fun x => |f x|^4) μ) :
    (∫ x, |f x|^2 ∂μ)^3 ≤ (∫ x, |f x| ∂μ)^2 * (∫ x, |f x|^4 ∂μ) := by
  let g (x : X) := |f x|^(2/3 : ℝ)
  let h (x : X) := |f x|^(4/3 : ℝ)
  have hg (x : X) : g x^(3/2 : ℝ) = |f x| := by
    dsimp only [g]
    rw [← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hh (x : X) : h x^(3 : ℝ) = |f x|^4 := by
    dsimp only [h]
    rw [← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have ha : AEMeasurable (fun x => |f x|) μ := by
    simpa only [Real.norm_eq_abs] using hf.norm.aemeasurable
  have hgm : AEStronglyMeasurable g μ := (ha.pow aemeasurable_const).aestronglyMeasurable
  have hhm : AEStronglyMeasurable h μ := (ha.pow aemeasurable_const).aestronglyMeasurable
  have hg0 (x : X) : 0 ≤ g x := by dsimp [g]; positivity
  have hh0 (x : X) : 0 ≤ h x := by dsimp [h]; positivity
  have h₁ : Integrable (fun x => |f x|) μ := by
    simpa only [Real.norm_eq_abs, pow_one] using
      integrable_norm_pow_of_le hf (by decide : 1 ≤ 4) (by simpa only [Real.norm_eq_abs] using h₄)
  have hgp : MemLp g (ENNReal.ofReal (3/2)) μ := by
    apply (integrable_norm_rpow_iff hgm (by norm_num) (by simp)).1
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3/2),
      Real.norm_of_nonneg (hg0 _), hg] using h₁
  have hhp : MemLp h (ENNReal.ofReal 3) μ := by
    apply (integrable_norm_rpow_iff hhm (by norm_num) (by simp)).1
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3),
      Real.norm_of_nonneg (hh0 _), hh] using h₄
  have hpq : (3/2 : ℝ).HolderConjugate 3 := by rw [Real.holderConjugate_iff]; norm_num
  have he (x : X) : g x * h x = |f x|^2 := by
    dsimp only [g, h]
    rw [← Real.rpow_add' (abs_nonneg _) (by norm_num), show (2/3+4/3 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hle := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ hg0) (ae_of_all _ hh0) hgp hhp
  simp only [he, hg, hh, show (1/(3/2) : ℝ) = 2/3 by norm_num] at hle
  have hpos (n : ℕ) : 0 ≤ (∫ x, |f x|^n ∂μ) := integral_nonneg fun _ => by positivity
  have hp := pow_le_pow_left₀ (hpos 2) hle 3
  rwa [mul_pow, ← Real.rpow_mul_natCast (integral_nonneg (μ := μ) fun x => abs_nonneg (f x)), ← Real.rpow_mul_natCast (hpos 4),
    show (2/3 * (3 : ℕ) : ℝ) = (2 : ℕ) by norm_num,
    show (1/3 * (3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_natCast, Real.rpow_one] at hp

end

end SpontaneousStochasticity.Deductions.Signal
