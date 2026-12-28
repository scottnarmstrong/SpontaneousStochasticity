module

public import SpontaneousStochasticity.BlockExpansion.FluxTest.Interface
import SpontaneousStochasticity.BlockExpansion.FluxTest.Approximation
import SpontaneousStochasticity.BlockExpansion.FluxTest.Joint
import SpontaneousStochasticity.BlockExpansion.FluxTest.Sobolev

/-! # Mean square estimate for centered potentials -/

public section

namespace SpontaneousStochasticity.BlockExpansion.FluxTest

open MeasureTheory Homogenization Filter Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace Topology Pointwise NNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

local notation "Q" => openCube (0 : Vec d) 1
local notation "ν₀" => volumeMeasureOn (openCube (0 : Vec d) 1)
local instance : IsProbabilityMeasure ν₀ := unit_prob

private theorem average_sub (w v : H1Function Q) :
    integralAverage Q (w + -v : H1Function Q) =
      integralAverage Q w - integralAverage Q v := by
  have he : (w + -v : H1Function Q).toFun = w.toFun - v.toFun := by
    funext x
    change w x + (-1 : ℝ) * v x = w x - v x
    rw [neg_one_mul, sub_eq_add_neg]
  unfold integralAverage
  rw [he, integral_sub' (w.memL2.integrable (by norm_num)) (v.memL2.integrable (by norm_num)),
    mul_sub]

private theorem centered_bound (v : H1Function Q) {D : ℝ} (hv : ∀ x, ‖v x‖ ≤ D) (s : ℝ≥0∞) :
    eLpNorm (fun x => v x - integralAverage Q v) s ν₀ ≤ ENNReal.ofReal (2 * D) := by
  have hm : ‖integralAverage Q v‖ ≤ D := by
    have hvol : volume Q = 1 := by
      simpa only [volumeMeasureOn, Measure.restrict_apply_univ] using (show ν₀ Set.univ = 1 by simp)
    rw [integralAverage, hvol, ENNReal.toReal_one, inv_one, one_mul]
    simpa using norm_integral_le_of_norm_le_const (μ := ν₀) (Eventually.of_forall hv)
  have he (x) : ‖v x - integralAverage Q v‖ ≤ 2 * D := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hv x) hm)
  have h := eLpNorm_le_of_ae_bound (p := s) (μ := ν₀)
    (v.memL2.aestronglyMeasurable.sub aestronglyMeasurable_const) (Eventually.of_forall he)
  rw [MeasureTheory.measure_univ, ENNReal.one_rpow, one_mul] at h
  exact h

private theorem sq_pair (a b : ℝ≥0∞) :
    (a + b) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 := by
  calc
    _ ≤ (2 * max a b) ^ 2 := by
      rw [two_mul]
      exact pow_le_pow_left' (add_le_add (le_max_left _ _) (le_max_right _ _)) _
    _ = 4 * (max a b) ^ 2 := by rw [mul_pow]; norm_num
    _ ≤ _ := by
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact le_add_self
      · rw [max_eq_left h]; exact le_self_add

private theorem compare_centered (w v : H1Function Q) {D : ℝ} (hv : ∀ x, ‖v x‖ ≤ D)
    {s : ℝ≥0∞} (hs : 1 ≤ s) :
    eLpNorm (fun x => w x - integralAverage Q w) s ν₀ ≤
      eLpNorm (fun x => (w + -v : H1Function Q) x - integralAverage Q (w + -v : H1Function Q))
        s ν₀ + ENNReal.ofReal (2 * D) := by
  let z := w + -v
  have he : (fun x => w x - integralAverage Q w) =
      (fun x => z x - integralAverage Q z) + (fun x => v x - integralAverage Q v) := by
    funext x
    rw [Pi.add_apply, show integralAverage Q z = _ from average_sub w v]
    change _ = w x + (-1 : ℝ) * v x - _ + _
    ring
  rw [he]
  exact (eLpNorm_add_le hs).trans (add_le_add le_rfl (centered_bound v hv s))

theorem conjugate_gt {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) :=
  (lt_div_iff₀ (by linarith)).2 (by linarith)

private theorem error_identity (hP : ShellLaw d γ cstar P) (F G : ShellGradientL2 P)
    (R : ℝ) :
    (∫⁻ ω, ∫⁻ x, ‖F (shiftR R (ω,x)) - G (shiftR R (ω,x))‖ₑ ^ 2 ∂ν₀ ∂P.toMeasure) =
      edist F G ^ 2 := by
  have hm := (((Lp.stronglyMeasurable F).measurable.sub
    (Lp.stronglyMeasurable G).measurable).enorm.pow_const (2 : ℕ))
  rw [Lp.edist_def, square_norm ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
  exact (lintegral_prod _ (hm.comp (preserves hP R).measurable).aemeasurable).symm.trans
    ((preserves hP R).lintegral_comp hm)

/-- The expected squared error has a radius-independent gradient term and a decaying term. -/
theorem estimate (hd : 2 ≤ d) (hP : ShellLaw d γ cstar P)
    {p : ℝ} (hp : 2 * d / ((d : ℝ) + 2) < p) (hp' : p < 2)
    {F : ShellGradientL2 P} {u : ShellSequence d → Vec d → ℝ} (hu : IsPotential F u) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ G ∈ Submodule.span ℝ
      (shellPotentialGenerators P ⟨MeasurableSpace.pi, le_rfl⟩),
      ∃ B : ℝ, ∀ R : ℝ, 0 < R →
        (∫⁻ ω, centeredSize p R (u ω) ^ 2 ∂P.toMeasure) ≤
          C * edist F G ^ 2 + 4 * ENNReal.ofReal (2 * (R⁻¹ * B)) ^ 2 := by
  obtain ⟨K, hK⟩ := sobolev hd hp hp'
  let C := 4 * (K : ℝ≥0∞) ^ 2
  have hc : C ≠ ∞ := by unfold C; finiteness
  refine ⟨C, hc, fun G hG => ?_⟩
  obtain ⟨B, hB⟩ := bounded_span hP hG
  refine ⟨B, fun R hR => ?_⟩
  let e (ω : ShellSequence d) := ∫⁻ x, ‖F (shiftR R (ω,x)) - G (shiftR R (ω,x))‖ₑ ^ 2 ∂ν₀
  let b := ENNReal.ofReal (2 * (R⁻¹ * B))
  calc
    _ ≤ ∫⁻ ω, C * e ω + 4 * b ^ 2 ∂P.toMeasure := by
      apply lintegral_mono_ae
      filter_upwards [rescaled hu, hB R hR] with ω hw hv
      obtain ⟨w, hw, he⟩ := hw R hR
      obtain ⟨v, hv, hg⟩ := hv
      let z := w + -v
      have hz : hilbertifyVecField z.grad =ᵐ[ν₀]
          fun x => F (shiftR R (ω,x)) - G (shiftR R (ω,x)) := by
        filter_upwards [hg] with x hx
        rw [← hw x, ← hx, sub_eq_add_neg, ← neg_one_smul ℝ]
        rfl
      have hm := (memHilbertVectorL2_hilbertifyVecField z.grad_memVectorL2).aestronglyMeasurable
      have hsq : eLpNorm (hilbertifyVecField z.grad) 2 ν₀ ^ 2 = e ω := by
        rw [eLpNorm_congr_ae hz, square_norm (hm.congr hz)]
      have hs : 1 ≤ ENNReal.ofReal (p / (p - 1)) := by
        simpa using (conjugate_gt (lower hd hp)).le
      rw [he p]
      refine (pow_le_pow_left' ((compare_centered w v hv hs).trans
        (add_le_add (hK z) le_rfl)) 2).trans ((sq_pair _ _).trans ?_)
      rw [mul_pow, hsq, ← mul_assoc]
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ hc,
        lintegral_const, MeasureTheory.measure_univ, mul_one]
      rw [show (∫⁻ ω, e ω ∂P.toMeasure) = _ from error_identity hP F G R]

theorem measurable_size {F : ShellGradientL2 P} {u : ShellSequence d → Vec d → ℝ}
    (hu : IsPotential F u) {p : ℝ} (hp : 1 < p) (R : ℝ) :
    Measurable (fun ω => centeredSize p R (u ω)) := by
  let s := ENNReal.ofReal (p / (p - 1))
  have hs : s ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans (conjugate_gt hp))).ne'
  let a (ω : ShellSequence d) := integralAverage (openCube 0 R) (u ω)
  have ha : Measurable a := measurable_const.mul
    (hu.1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (openCube 0 R))).measurable
  let f (ω : ShellSequence d) (x : Vec d) := R⁻¹ * (u ω (R • x) - a ω)
  have hf : Measurable (Function.uncurry f) := measurable_const.mul
    ((hu.1.comp (measurable_fst.prodMk
      ((continuous_const_smul R : Continuous (fun x : Vec d => R • x)).measurable.comp
        measurable_snd))).sub (ha.comp measurable_fst))
  have he (ω) : centeredSize p R (u ω) =
      (∫⁻ x, ‖f ω x‖ₑ ^ s.toReal ∂ν₀) ^ (1 / s.toReal) :=
    eLpNorm_eq_lintegral_rpow_enorm_toReal hs ENNReal.ofReal_ne_top
      (hf.comp (measurable_prodMk_left : Measurable (Prod.mk ω : Vec d → _))).aestronglyMeasurable
  simp_rw [he]
  exact (hf.enorm.pow_const _).lintegral_prod_right'.pow_const _

private theorem decay (B : ℝ) (a : ℝ≥0∞) :
    Tendsto (fun R : ℝ => a + 4 * ENNReal.ofReal (2 * (R⁻¹ * B)) ^ 2) atTop (𝓝 a) := by
  have ht : Tendsto (fun R : ℝ => ENNReal.ofReal (2 * (R⁻¹ * B))) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal
      ((tendsto_inv_atTop_zero.mul_const B).const_mul 2))
  have h := ENNReal.Tendsto.const_mul (a := 4) (ENNReal.Tendsto.pow (n := 2) ht)
    (Or.inr (by norm_num))
  simpa using h.const_add a

/-- Lemma 4.1(i). The expected square of the conjugate norm tends to zero
along all positive real dilations. -/
theorem sublinear (hd : 2 ≤ d) (hP : ShellLaw d γ cstar P)
    {p : ℝ} (hp : 2 * d / ((d : ℝ) + 2) < p) (hp' : p < 2)
    {F : ShellGradientL2 P} (hF : F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    {u : ShellSequence d → Vec d → ℝ} (hu : IsPotential F u) :
    (∀ R : ℝ, 0 < R →
      AEMeasurable (fun ω => centeredSize p R (u ω)) P.toMeasure ∧
      (∫⁻ ω, (centeredSize p R (u ω)) ^ 2 ∂P.toMeasure) < ∞) ∧
    Tendsto (fun R : ℝ => ∫⁻ ω, (centeredSize p R (u ω)) ^ 2 ∂P.toMeasure)
      atTop (𝓝 0) := by
  obtain ⟨C, hc, h⟩ := estimate hd hP hp hp' hu
  constructor
  · intro R hR
    obtain ⟨B, hB⟩ := h 0 (Submodule.zero_mem _)
    refine ⟨(measurable_size hu (lower hd hp) R).aemeasurable, (hB R hR).trans_lt ?_⟩
    finiteness
  · have hcl : F ∈ closure (Submodule.span ℝ
        (shellPotentialGenerators P ⟨MeasurableSpace.pi, le_rfl⟩) : Set _) := hF
    obtain ⟨G, hG, ht⟩ := mem_closure_iff_seq_limit.mp hcl
    have hl : Tendsto (fun n => C * edist F (G n) ^ 2) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := C)
        (ENNReal.Tendsto.pow (n := 2) (tendsto_const_nhds.edist (a := F) ht)) (Or.inr hc)
    refine tendsto_order.2 ⟨fun b hb => (not_lt_of_ge bot_le hb).elim, fun b hb => ?_⟩
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hl).2 b hb).exists
    obtain ⟨B, hB⟩ := h (G n) (hG n)
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 (decay B _)).2 b hn] with R hR hsmall
    exact (hB R hR).trans_lt hsmall

end SpontaneousStochasticity.BlockExpansion.FluxTest
