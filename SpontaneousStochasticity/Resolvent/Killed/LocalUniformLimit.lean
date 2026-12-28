module

public import SpontaneousStochasticity.Resolvent.Killed.Representative
import SpontaneousStochasticity.Resolvent.Energy
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Point evaluation under local uniform continuity bounds

On an open domain, L² convergence and a uniform local modulus of continuity
give convergence of point evaluations, including at the boundary.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Homogenization MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {Q : Set (Vec d)}

private theorem killed_point_of_small_L2 (hQ : IsOpenBoundedConvexDomain Q)
    {E : Set (Vec d)} (hEQ : E ⊆ Q) (hE : IsOpen E) (hne : E.Nonempty)
    {a : ScalarL2 Q} {t : ℝ} (ht : 0 < t)
    (hsmall : ‖a‖ < Real.sqrt (volume E).toReal * t)
    {P : Vec d → Prop} (hP : ∀ᵐ y ∂volume.restrict Q, P y) :
    ∃ y ∈ E, P y ∧ |a y| < t := by
  by_contra! h
  have hnonzero : volume E ≠ 0 := (hE.measure_pos volume hne).ne'
  have hfinite : volume E ≠ ⊤ := ((measure_mono hEQ).trans_lt hQ.volume_lt_top).ne
  have hmass : 0 < (volume E).toReal := ENNReal.toReal_pos hnonzero hfinite
  let : IsFiniteMeasure (volume.restrict E) := ⟨by
    simpa only [Measure.restrict_apply_univ] using lt_top_iff_ne_top.2 hfinite⟩
  have ha : IntegrableOn (fun y => (a y) ^ 2) Q := by
    have ha := (Lp.memLp a).integrable_mul (Lp.memLp a)
    change Integrable (fun y => a y * a y) (volumeMeasureOn Q) at ha
    change Integrable (fun y => (a y) ^ 2) (volumeMeasureOn Q)
    rwa [show (fun y => (a y) ^ 2) = (fun y => a y * a y) from funext fun _ => pow_two _]
  have he : ∀ᵐ y ∂volume.restrict E, t ^ 2 ≤ (a y) ^ 2 := by
    filter_upwards [ae_restrict_mem hE.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hEQ hP] with y hy hpy
    have hh := (sq_le_sq₀ ht.le (abs_nonneg (a y))).2 (h y hy hpy)
    simpa only [sq_abs] using hh
  have hsum : (volume E).toReal * t ^ 2 ≤
      ∫ y in Q, (a y) ^ 2 := by
    have hi := integral_mono_ae (integrable_const (μ := volume.restrict E) (t ^ 2))
      (ha.mono_set hEQ) he
    rw [setIntegral_const, smul_eq_mul] at hi
    exact hi.trans (setIntegral_mono_set ha (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hEQ))
  have hnorm : ‖a‖ ^ 2 = ∫ y in Q, (a y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, scalarInner_eq_integral]
    simp only [pow_two]
  have hlt := (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ht.le)).2 hsmall
  rw [mul_pow, Real.sq_sqrt hmass.le, hnorm] at hlt
  exact (not_lt_of_ge hsum) hlt

/-- Turn L² convergence and locally uniform continuity of continuous
representatives into joint continuity at a parameter and a point. -/
theorem killed_continuousAt_rep_eval {P : Type*} [TopologicalSpace P]
    (hQ : IsOpenBoundedConvexDomain Q)
    {f : P → ScalarL2 Q} {v : P → C(closure Q, ℝ)}
    (hae : ∀ p, ∀ᵐ y ∂volume.restrict Q, ∀ hy : y ∈ closure Q, f p y = v p ⟨y, hy⟩)
    (p : P) (x : closure Q) (hf : ContinuousAt f p)
    (hmod : ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ q in 𝓝 p,
      ∀ y : closure Q, dist (y : Vec d) x < r → |v q y - v q x| < ε) :
    ContinuousAt (fun q : P × closure Q => v q.1 q.2) (p, x) := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let t := ε / 4
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨r, hr, hmodr⟩ := hmod t ht
  have hp0 : ∀ᶠ y : closure Q in 𝓝 x, |v p y - v p x| < t := by
    have h := (Metric.tendsto_nhds.1 ((v p).continuous.continuousAt (x := x))) t ht
    simpa only [Real.dist_eq] using h
  obtain ⟨s, hs, hs0⟩ := Metric.eventually_nhds_iff.1 hp0
  let E := Metric.ball (x : Vec d) (min r s) ∩ Q
  have hE : IsOpen E := Metric.isOpen_ball.inter hQ.isOpen
  have hne : E.Nonempty := (mem_closure_iff.1 x.property) _
    Metric.isOpen_ball (Metric.mem_ball_self (lt_min hr hs))
  have hEQ : E ⊆ Q := fun _ hy => hy.2
  have hmass : 0 < (volume E).toReal := ENNReal.toReal_pos (hE.measure_pos volume hne).ne'
    ((measure_mono hEQ).trans_lt hQ.volume_lt_top).ne
  have hsmall : ∀ᶠ q in 𝓝 p, ‖f q - f p‖ < Real.sqrt (volume E).toReal * t := by
    have h := (Metric.tendsto_nhds.1 hf) _ (mul_pos (Real.sqrt_pos.2 hmass) ht)
    simpa only [dist_eq_norm] using h
  have hlocal : ∀ᶠ y : closure Q in 𝓝 x, dist (y : Vec d) x < r := by
    refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun y hy => ?_⟩
    exact hy
  rw [nhds_prod_eq]
  filter_upwards [(hmodr.and hsmall).prod_mk hlocal] with a ha
  obtain ⟨hg, hsmall'⟩ := ha.1
  let P' (y : Vec d) := ∀ hy : y ∈ closure Q,
    (f a.1 - f p) y = v a.1 ⟨y, hy⟩ - v p ⟨y, hy⟩
  have hAE : ∀ᵐ y ∂volume.restrict Q, P' y := by
    filter_upwards [hae a.1, hae p, Lp.coeFn_sub (f a.1) (f p)] with y hq hp hsub hy
    rw [hsub, Pi.sub_apply, hq hy, hp hy]
  obtain ⟨y, hyE, hyEq, hyNorm⟩ := killed_point_of_small_L2 hQ hEQ hE hne ht hsmall' hAE
  let Y : closure Q := ⟨y, subset_closure hyE.2⟩
  have hy_r : dist (Y : Vec d) x < r := hyE.1.trans_le (min_le_left r s)
  have hy_s : Y ∈ Metric.ball x s := hyE.1.trans_le (min_le_right r s)
  have h₁ := hg a.2 ha.2
  have h₂ : |v a.1 x - v a.1 Y| < t := by rw [abs_sub_comm]; exact hg Y hy_r
  have h₃ : |v a.1 Y - v p Y| < t := by rwa [hyEq Y.property] at hyNorm
  have h₄ := hs0 hy_s
  have hid : v a.1 a.2 - v p x =
      (v a.1 a.2 - v a.1 x) + ((v a.1 x - v a.1 Y) + ((v a.1 Y - v p Y) + (v p Y - v p x))) := by
    ring
  rw [Real.dist_eq, hid]
  linarith only [abs_add_le (v a.1 a.2 - v a.1 x)
      ((v a.1 x - v a.1 Y) + ((v a.1 Y - v p Y) + (v p Y - v p x))),
    abs_add_le (v a.1 x - v a.1 Y) ((v a.1 Y - v p Y) + (v p Y - v p x)),
    abs_add_le (v a.1 Y - v p Y) (v p Y - v p x), h₁, h₂, h₃, h₄,
    show 4 * t = ε by dsimp [t]; ring]

end SpontaneousStochasticity.Resolvent
