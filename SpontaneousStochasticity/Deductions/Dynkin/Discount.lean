module

public import SpontaneousStochasticity.Deductions.Dynkin.Generator
public import SpontaneousStochasticity.Deductions.Dynkin.Expectations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The discounted one-step identity and deterministic restart -/

public section

namespace SpontaneousStochasticity.Deductions.Dynkin

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set TopologicalSpace Yaglom
open scoped Distributions ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}
local notation "W" => ContinuousPath (Vec d)
local notation "Test" => 𝓓((⊤ : Opens (Vec d)), ℝ)

variable {h : SmoothStream d} {ν : Ioi (0 : ℝ)} {L : Family d}
variable {X : ContinuousPath (Vec d) → ContinuousPath (Vec d)}

/-- The discounted generator tested on the spatial function. -/
@[expose] def discountedGenerator (h : SmoothStream d) (ν : Ioi (0 : ℝ)) (a : ℝ) (f : Test)
    (x : Vec d) : ℝ := generator h ν f x - a * f x

theorem discount_continuous (h : SmoothStream d) (ν : Ioi (0 : ℝ)) (a : ℝ) (f : Test) :
    Continuous (discountedGenerator h ν a f) :=
  (generator_continuous h ν f).sub (continuous_const.mul f.contDiff.continuous)

theorem discount_bounded (h : SmoothStream d) (ν : Ioi (0 : ℝ)) (a : ℝ) (f : Test) :
    ∃ B : ℝ, ∀ x, ‖discountedGenerator h ν a f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := generator_bounded h ν f
  obtain ⟨M, hM⟩ := f.contDiff.continuous.bounded_above_of_compact_support f.hasCompactSupport
  refine ⟨B + ‖a‖ * M, fun x => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hB x) (by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)))

/-- The constant and linear terms of the exponential discount give the
additional multiplication term in the generator. -/
theorem discounted_step (H : Solution h ν L X) (f : Test) {a ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ∀ x,
      ‖Real.exp (-a * (t : ℝ)) * expect L f x t - f x -
        (t : ℝ) * discountedGenerator h ν a f x‖ ≤ ε * t := by
  obtain ⟨B, hB⟩ := generator_bounded h ν f
  obtain ⟨M, hM⟩ := f.contDiff.continuous.bounded_above_of_compact_support f.hasCompactSupport
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let δ := ε / (3 * (1 + B + M))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδB : δ * B ≤ ε / 3 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div₀]
    apply (div_le_iff₀ (show 0 < 3 * (1 + B + M) by positivity)).mpr
    nlinarith [mul_nonneg hε.le hM0]
  have hδM : δ * M ≤ ε / 3 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div₀]
    apply (div_le_iff₀ (show 0 < 3 * (1 + B + M) by positivity)).mpr
    nlinarith [mul_nonneg hε.le hB0]
  have hd : HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (-a) 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (-a * 0)).comp 0 ((hasDerivAt_id 0).const_mul (-a))
  have hlim : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.continuousWithinAt
  have hE := hlim.eventually ((hasDerivAt_iff_isLittleO_nhds_zero.mp hd).bound hδ)
  have hC : Continuous (fun t : ℝ≥0 => ‖Real.exp (-a * (t : ℝ)) - 1‖) := by fun_prop
  have hL : Tendsto (fun t : ℝ≥0 => ‖Real.exp (-a * (t : ℝ)) - 1‖) (𝓝[>] 0) (𝓝 0) := by
    have hw : ContinuousWithinAt (fun t : ℝ≥0 => ‖Real.exp (-a * (t : ℝ)) - 1‖) (Ioi 0) 0 :=
      hC.continuousAt.continuousWithinAt
    change Tendsto (fun t : ℝ≥0 => ‖Real.exp (-a * (t : ℝ)) - 1‖) (𝓝[>] 0)
      (𝓝 (‖Real.exp (-a * ((0 : ℝ≥0) : ℝ)) - 1‖)) at hw
    have hz : ‖Real.exp (-a * ((0 : ℝ≥0) : ℝ)) - 1‖ = 0 := by simp
    rw [hz] at hw
    exact hw
  filter_upwards [generator_step H f (show 0 < ε / 3 by positivity), hE, hL.eventually_lt_const hδ]
    with t ht he hc
  intro x
  let e := Real.exp (-a * (t : ℝ))
  have he' : ‖e - 1 + a * (t : ℝ)‖ ≤ δ * t := by
    simpa [e, smul_eq_mul, mul_comm, sub_neg_eq_add, Real.norm_of_nonneg t.coe_nonneg] using he
  have he0 : 0 ≤ e := Real.exp_nonneg _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) t.coe_nonneg)
  let A := expect L f x t
  let G := generator h ν f x
  change ‖e * A - f x - (t : ℝ) * (G - a * f x)‖ ≤ _
  rw [show e * A - f x - (t : ℝ) * (G - a * f x) =
    e * (A - f x - (t : ℝ) * G) + (e - 1) * ((t : ℝ) * G) + (e - 1 + a * (t : ℝ)) * f x by ring]
  rw [show ε * (t : ℝ) = ε / 3 * (t : ℝ) + ε / 3 * (t : ℝ) + ε / 3 * (t : ℝ) by ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, Real.norm_of_nonneg he0]
    calc
      _ ≤ 1 * ‖A - f x - (t : ℝ) * G‖ := mul_le_mul_of_nonneg_right he1 (norm_nonneg _)
      _ ≤ ε / 3 * t := by simpa [A, G, expect] using ht x
  · rw [norm_mul, norm_mul, Real.norm_of_nonneg t.coe_nonneg]
    calc
      _ ≤ δ * ((t : ℝ) * B) := mul_le_mul hc.le (mul_le_mul_of_nonneg_left (hB x) t.coe_nonneg)
        (mul_nonneg t.coe_nonneg (norm_nonneg _)) hδ.le
      _ = (δ * B) * t := by ring
      _ ≤ ε / 3 * t := mul_le_mul_of_nonneg_right hδB t.coe_nonneg
  · rw [norm_mul]
    calc
      _ ≤ (δ * (t : ℝ)) * M := mul_le_mul he' (hM x) (norm_nonneg _) (mul_nonneg hδ.le t.coe_nonneg)
      _ = (δ * M) * t := by ring
      _ ≤ ε / 3 * t := mul_le_mul_of_nonneg_right hδM t.coe_nonneg

/-- The uniform one-step estimate may be used after every deterministic
restart, at the random spatial point occupied at that time. -/
theorem discounted_increment (H : Solution h ν L X) (hL : markovFamily L)
    (f : Test) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (x : Vec d) :
    ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ∀ s : ℝ≥0,
      ‖Real.exp (-a * ((s + t : ℝ≥0) : ℝ)) * expect L f x (s + t) -
        Real.exp (-a * (s : ℝ)) * expect L f x s -
        (t : ℝ) * (Real.exp (-a * (s : ℝ)) *
          expect L (discountedGenerator h ν a f) x s)‖ ≤ ε * (t : ℝ) := by
  obtain ⟨B, hB⟩ := f.contDiff.continuous.bounded_above_of_compact_support f.hasCompactSupport
  let g := discountedGenerator h ν a f
  obtain ⟨M, hM⟩ := discount_bounded h ν a f
  have hf := f.contDiff.continuous.measurable
  have hg := (discount_continuous h ν a f).measurable
  filter_upwards [discounted_step H f ha hε] with t ht
  intro s
  let μ := (L x).toMeasure
  let e := Real.exp (-a * (s : ℝ))
  let p := Real.exp (-a * (t : ℝ))
  let R (w : W) := p * expect L f (w s) t - f (w s) - (t : ℝ) * g (w s)
  have he : 0 ≤ e := Real.exp_nonneg _
  have he' : e ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) s.coe_nonneg)
  have hI : Integrable (fun w : W => expect L f (w s) t) μ :=
    Integrable.of_bound ((expect_measurable hL hf t).comp
      (ContinuousPath.continuous_eval s).measurable).aestronglyMeasurable B
      (ae_of_all _ fun w => expect_norm L hf hB (w s) t)
  have hIf := expect_integrable L hf hB x s
  have hIg := expect_integrable L hg hM x s
  have hR : ‖∫ w, R w ∂μ‖ ≤ ε * (t : ℝ) := by
    have hh := norm_integral_le_of_norm_le (integrable_const (μ := μ) (ε * (t : ℝ)))
      (ae_of_all μ fun w : W => ht (w s))
    simpa only [integral_const, probReal_univ, one_smul, R] using hh
  have hE : (∫ w, R w ∂μ) =
      p * expect L f x (s + t) - expect L f x s - (t : ℝ) * expect L g x s := by
    have hfirst := integral_sub (hI.const_mul p) hIf
    have hsecond := integral_sub ((hI.const_mul p).sub hIf) (hIg.const_mul (t : ℝ))
    simp only [Pi.sub_apply] at hsecond
    dsimp only [R]
    rw [hsecond, hfirst, integral_const_mul, integral_const_mul,
      ← expect_restart hL hf hB x s t]
    rfl
  change ‖Real.exp (-a * ((s + t : ℝ≥0) : ℝ)) * expect L f x (s + t) -
    e * expect L f x s - (t : ℝ) * (e * expect L g x s)‖ ≤ _
  rw [NNReal.coe_add, mul_add, Real.exp_add]
  change ‖e * p * expect L f x (s + t) - e * expect L f x s -
    (t : ℝ) * (e * expect L g x s)‖ ≤ _
  rw [show e * p * expect L f x (s + t) - e * expect L f x s -
    (t : ℝ) * (e * expect L g x s) =
      e * (p * expect L f x (s + t) - expect L f x s - (t : ℝ) * expect L g x s) by ring,
    ← hE, norm_mul, Real.norm_of_nonneg he]
  exact (mul_le_mul_of_nonneg_right he' (norm_nonneg _)).trans (by simpa only [one_mul] using hR)

end

end SpontaneousStochasticity.Deductions.Dynkin
