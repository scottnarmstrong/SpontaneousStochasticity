module

public import SpontaneousStochasticity.PathResults.Interfaces.Response
import SpontaneousStochasticity.Gauss.Event
public import SpontaneousStochasticity.Sharp.Elliptic.Parameters

/-! # Small-disorder probabilities at the terminal scale -/

public section

open SpontaneousStochasticity
open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal Topology
noncomputable section

namespace SpontaneousStochasticity.PathResults.LocalizedResponse

variable {d : ℕ}

open Filter Sharp.Elliptic

variable {γ B b : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- A property holding on a measurable set with a specified failure budget. -/
@[expose] def Likely (P : ProbabilityMeasure (ShellSequence d)) (r : ℝ)
    (F : ShellSequence d → Prop) : Prop :=
  ∃ E, MeasurableSet E ∧ P.toMeasure Eᶜ ≤ ENNReal.ofReal r ∧ ∀ j ∈ E, F j

variable {r s : ℝ} {F H : ShellSequence d → Prop}

theorem Likely.imp (h : Likely P r F) (e : ∀ j, F j → H j) : Likely P r H := by
  obtain ⟨E,m,p,g⟩ := h
  exact ⟨E,m,p,fun j hj => e j (g j hj)⟩

theorem Likely.and (h : Likely P r F) (k : Likely P s H) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Likely P (r+s) (fun j => F j ∧ H j) := by
  obtain ⟨E,m,p,g⟩ := h
  obtain ⟨E',m',p',g'⟩ := k
  refine ⟨E ∩ E', m.inter m', ?_, fun j hj => ⟨g j hj.1,g' j hj.2⟩⟩
  rw [compl_inter, ENNReal.ofReal_add hr hs]
  exact (measure_union_le _ _).trans (add_le_add p p')

theorem Likely.pull (h : Likely P r F) {v : ShellSequence d → ShellSequence d}
    (hv : MeasurePreserving v P.toMeasure P.toMeasure) :
    Likely P r (fun j => F (v j)) := by
  obtain ⟨E,m,p,g⟩ := h
  refine ⟨v ⁻¹' E,m.preimage hv.measurable, ?_, fun j hj => g _ hj⟩
  rw [← preimage_compl, hv.measure_preimage m.compl.nullMeasurableSet]
  exact p

theorem likely_of_bad (h : P.toMeasure {j | ¬ F j} ≤ ENNReal.ofReal r) : Likely P r F := by
  let S := {j | ¬ F j}
  refine ⟨(toMeasurable P.toMeasure S)ᶜ, (measurableSet_toMeasurable ..).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    exact h
  · intro j hj
    exact of_not_not fun h' => hj (subset_toMeasurable _ S (show j ∈ S from h'))

theorem Likely.with_ae (h : Likely P r F) (k : ∀ᵐ j ∂P.toMeasure, H j) :
    Likely P r (fun j => F j ∧ H j) := by
  obtain ⟨E,m,p,g⟩ := h
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp k)
  refine ⟨E ∩ Nᶜ,m.inter hNm.compl,?_,fun j hj => ⟨g j hj.1,of_not_not fun h' => hj.2 (hN h')⟩⟩
  rw [compl_inter, compl_compl]
  exact (measure_union_le _ _).trans (by rwa [hN0, add_zero])

private theorem exp_ten (hg : 0 < γ ∧ γ ≤ 1/32) :
    Real.exp (-(10 * gaussianLogScale γ)) ≤ γ ^ 4 := by
  have hn := Real.log_neg hg.1 (by linarith [hg.2])
  unfold gaussianLogScale
  rw [abs_of_neg hn]
  calc
    _ ≤ Real.exp (4 * Real.log γ) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hg.1]

/-- The factor in the Green operator bound after the moment and scale estimates. -/
@[expose] def noise (γ : ℝ) : ℝ :=
  Real.sqrt γ * gaussianLogScale γ ^ 3 * Real.sqrt (gaussianLogScale γ) * gaussianLogScale γ

theorem noise_nn (γ : ℝ) : 0 ≤ noise γ := by
  have := gaussianLogScale_pos γ
  unfold noise
  positivity

theorem noise_sq (hg : 0 < γ) : noise γ ^ 2 = γ * gaussianLogScale γ ^ 9 := by
  unfold noise
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hg.le, Real.sq_sqrt (gaussianLogScale_pos γ).le]
  ring

/-- A common threshold makes the amplitude moment admissible and bounds
the tail of the exit threshold at its onset. -/
theorem small_parameters (hB : 0 < B) (hb : 0 < b) {u : ℝ} (hu : 0 < u) :
    ∃ g : Ioc (0 : ℝ) (1/32), ∀ γ : ℝ, 0 < γ → γ ≤ g.1 →
      10 * gaussianLogScale γ ≤ B⁻¹ * γ⁻¹ * |Real.log γ|⁻¹ ∧
      Real.exp (-(b * γ⁻¹ * gaussianLogScale γ ^ (-6 : ℤ) * u)) ≤ γ^4 := by
  obtain ⟨g,hg⟩ := logarithmic_threshold B 1 hB one_pos
  have ht : Tendsto (fun γ : ℝ => γ * gaussianLogScale γ ^ 7) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, Real.rpow_natCast] using gaussian_rpow_logScale_tendsto_zero
      (a := 1) (b := (7 : ℕ)) (by norm_num) (by norm_num)
  obtain ⟨g',hp,_,h⟩ := gaussian_exists_gamma_threshold
    (ht.eventually_lt_const (show 0 < b*u/10 by positivity))
  refine ⟨⟨min g.1 g',lt_min g.2.1 hp,(min_le_left _ _).trans g.2.2⟩, ?_⟩
  intro γ hγ hsmall
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hsmall
  have h32 := h₁.trans g.2.2
  have hl := gaussianLogScale_pos γ
  refine ⟨(hg γ hγ h₁).2.2.1.trans ?_, le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    (exp_ten ⟨hγ,h32⟩)⟩
  · have hn := abs_pos.mpr (Real.log_neg hγ (by linarith : γ < 1)).ne
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hn (le_add_of_nonneg_left one_pos.le))
      (by positivity)
  · have he := h γ hγ h₂
    rw [zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) by decide, zpow_natCast]
    field_simp
    linarith

/-- Dimensionless constant multiplying the amplitude on the good event. -/
@[expose] def ampFactor (B : ℝ) : ℝ := Real.exp 1 * (2 * B * Real.sqrt 11)

theorem ampFactor_pos (hB : 0 < B) : 0 < ampFactor B := by unfold ampFactor; positivity

theorem likely_amplitude (hg : 0 < γ ∧ γ ≤ 1/32) (hB : 0 < B)
    (hq : 10 * gaussianLogScale γ ≤ B⁻¹ * γ⁻¹ * |Real.log γ|⁻¹)
    {E : ShellSequence d → ℝ} (hE : amplitude P γ B E) :
    Likely P (γ^4) (fun j => E j ≤ ampFactor B * eta γ) := by
  let q := 10 * gaussianLogScale γ
  let a := 2 * B * Real.sqrt 11 * eta γ
  have hℓ := gaussianLogScale_pos γ
  have hγ := hg.1
  have ha : 0 < a := by unfold a eta; positivity
  have h1 : 1 ≤ q := by unfold q; linarith [gaussianLogScale_ge_one γ]
  have hm : (∫⁻ j, ENNReal.ofReal (E j) ^ q ∂P.toMeasure) ^ q⁻¹ ≤ ENNReal.ofReal a := by
    refine (hE.2.2 q h1 hq).trans (ENNReal.ofReal_le_ofReal ?_)
    have h := mul_le_mul_of_nonneg_left (comparison_moment_bound hγ h1) hB.le
    rw [show errorScale γ q = _ from errorScale_ten γ hγ] at h
    unfold a
    linarith only [h]
  have ht := gaussian_measure_error_gt P.toMeasure hE.2.1
    (mul_pos (Real.exp_pos 1) ha) (zero_lt_one.trans_le h1) ha.le hm
  have he : a / (Real.exp 1 * a) = Real.exp (-1) := by rw [Real.exp_neg]; field_simp
  rw [he, ← Real.exp_mul, neg_one_mul] at ht
  apply likely_of_bad
  simp only [not_le, ampFactor, mul_assoc]
  simpa only [a,mul_assoc] using ht.trans (ENNReal.ofReal_le_ofReal (exp_ten hg))

end SpontaneousStochasticity.PathResults.LocalizedResponse

end
