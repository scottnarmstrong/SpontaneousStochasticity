module

public import SpontaneousStochasticity.Interfaces.Scalar
import SpontaneousStochasticity.Deductions.Compact.Dense
import all SpontaneousStochasticity.Scalar.StrongLimit
import Mathlib.MeasureTheory.Integral.CompactlySupported

/-! # Strong convergence by preservation of the mass of a nonnegative datum -/

public section

namespace SpontaneousStochasticity.Deductions.Compact

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess
open MarkovProcess.Semigroup MeasureTheory Set TopologicalSpace
open Interfaces.Invariance Scalar
open scoped ENNReal NNReal Topology

private theorem mean_mass {d : ℕ} {L : Vec d → PathLaw d}
    (hm : Measurable (fun x => (L x).toMeasure)) (hInv : hasDissipationLebesgueInvariance L)
    (T : ℝ≥0) {g : Vec d → ℝ} (hg : Measurable g) (hi : Integrable g volume)
    (h₀ : ∀ x, 0 ≤ g x) :
    let q := fun x => ∫ w, g (w T) ∂(L x).toMeasure
    Integrable q volume ∧ (∫ x, q x) = ∫ x, g x := by
  intro q
  let mass := fun x => ∫⁻ w, ENNReal.ofReal (g (w T)) ∂(L x).toMeasure
  have hsample : Measurable (fun w : ContinuousPath (Vec d) => g (w T)) :=
    hg.comp (ContinuousPath.continuous_eval T).measurable
  have hmassM : Measurable mass := (Measure.measurable_lintegral hsample.ennreal_ofReal).comp hm
  have hmass : (∫⁻ x, mass x) = ∫⁻ x, ENNReal.ofReal (g x) :=
    hInv T _ hg.ennreal_ofReal
  have hfin : (∫⁻ x, mass x) ≠ ∞ := by
    rw [hmass, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h₀)]
    exact ENNReal.ofReal_ne_top
  have hq : q = fun x => (mass x).toReal := by
    funext x
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun w => h₀ (w T))
      hsample.aestronglyMeasurable
  rw [hq]
  refine ⟨integrable_toReal_of_lintegral_ne_top hmassM.aemeasurable hfin, ?_⟩
  rw [integral_toReal hmassM.aemeasurable (ae_lt_top hmassM hfin), hmass]
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall h₀) hg.aestronglyMeasurable).symm

section FixedTime

variable {d : ℕ} {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
variable {L : Vec d → PathLaw d} {L' : ι → Vec d → PathLaw d}
variable {S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d)))}
variable {S' : ι → StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d)))}

variable (hm : Measurable (fun x => (L x).toMeasure))
variable (hm' : ∀ i, Measurable (fun x => (L' i x).toMeasure))
variable (hInv : hasDissipationLebesgueInvariance L)
variable (hInv' : ∀ i, hasDissipationLebesgueInvariance (L' i))
variable (hL : ∀ x, Tendsto (fun i => L' i x) l (𝓝 (L x)))
variable (hS : isWholeSpacePathSemigroup L S)
variable (hS' : ∀ i, isWholeSpacePathSemigroup (L' i) (S' i))
variable (T : ℝ≥0)

include hm hm' hInv hInv' hL hS hS'

private theorem nonnegative_compact_strong_limit
    (f : ScalarL2 (Set.univ : Set (Vec d))) (g : CompactlySupportedContinuousMap (Vec d) ℝ)
    (hgf : (⇑g) =ᵐ[volume] f) (hg₀ : ∀ x, 0 ≤ g x) :
    Tendsto (fun i => S' i T f) l (𝓝 (S T f)) := by
  let b := g.toBoundedContinuousFunction
  let q := fun x => ∫ w, g (w T) ∂(L x).toMeasure
  let q' := fun i x => ∫ w, g (w T) ∂(L' i x).toMeasure
  have hq := mean_mass hm hInv T g.continuous.measurable
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport) hg₀
  have hq' i := mean_mass (hm' i) (hInv' i) T g.continuous.measurable
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport) hg₀
  have hbound (p : PathLaw d) :
      (∫ w, g (w T) ∂p.toMeasure) ∈ Icc 0 ‖b‖ := by
    refine ⟨integral_nonneg (fun w => hg₀ (w T)), ?_⟩
    exact le_trans (le_abs_self _) (by
      rw [← Real.norm_eq_abs]
      change ‖∫ w, b (w T) ∂p.toMeasure‖ ≤ ‖b‖
      exact (norm_integral_le_of_norm_le_const
        (.of_forall fun w : ContinuousPath (Vec d) => b.norm_coe_le_norm (w T))).trans_eq (by simp))
  have hL1 : Tendsto (fun i => ∫ x, |q' i x - q x|) l (𝓝 0) :=
    scalar_square_mass_tendsto hq.1 (fun x => (hbound (L x)).1)
      (fun i => (hq' i).1) (fun i x => (hbound (L' i x)).1)
      (fun i => (hq' i).2.trans hq.2.symm) (scalar_weak_eval hL T b)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_zero_of_nonneg_sq_le (fun _ => norm_nonneg _)
    (r := fun i => ‖b‖ * ∫ x, |q' i x - q x|)
  · intro i
    have hsub := ae_mono (le_of_eq Measure.restrict_univ.symm) (Lp.coeFn_sub (S' i T f) (S T f))
    have hsq : (fun x => (S' i T f - S T f) x ^ 2) =ᵐ[volume]
        fun x => (q' i x - q x) ^ 2 := by
      filter_upwards [hsub, (hS' i f).2 g g.continuous.measurable hgf T,
        (hS f).2 g g.continuous.measurable hgf T] with x hs hx' hx
      rw [hs, Pi.sub_apply, hx'.2, hx.2]
    have hd := (hq' i).1.sub hq.1
    rw [← scalar_integral_sq_eq, integral_congr_ae hsq, ← integral_const_mul]
    refine integral_mono ?_ (hd.abs.const_mul ‖b‖) fun x => ?_
    · have hLp := ((Lp.memLp (S' i T f - S T f)).integrable_sq).mono_measure
        (le_of_eq Measure.restrict_univ.symm)
      exact hLp.congr hsq
    · have ha := hbound (L' i x)
      have hb := hbound (L x)
      change q' i x ∈ Icc 0 ‖b‖ at ha
      change q x ∈ Icc 0 ‖b‖ at hb
      have hdiff : |q' i x - q x| ≤ ‖b‖ :=
        abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      calc
        (q' i x - q x) ^ 2 = |q' i x - q x| * |q' i x - q x| := by
          rw [← sq, sq_abs]
        _ ≤ ‖b‖ * |q' i x - q x| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
  · simpa only [mul_zero] using hL1.const_mul ‖b‖

private theorem signed_compact_strong_limit
    (f : ScalarL2 (Set.univ : Set (Vec d))) (g : CompactlySupportedContinuousMap (Vec d) ℝ)
    (hgf : (⇑g) =ᵐ[volume] f) :
    Tendsto (fun i => S' i T f) l (𝓝 (S T f)) := by
  let gp : CompactlySupportedContinuousMap (Vec d) ℝ :=
    ⟨⟨fun x => max (g x) 0, g.continuous.max continuous_const⟩,
      g.hasCompactSupport.comp_left (g := fun r : ℝ => max r 0) (max_self 0)⟩
  let gm : CompactlySupportedContinuousMap (Vec d) ℝ :=
    ⟨⟨fun x => max (-g x) 0, g.continuous.neg.max continuous_const⟩,
      g.hasCompactSupport.comp_left (g := fun r : ℝ => max (-r) 0) (by simp)⟩
  let hp := gp.continuous.memLp_of_hasCompactSupport
    (μ := volume.restrict (Set.univ : Set (Vec d))) (p := 2) gp.hasCompactSupport
  let hn := gm.continuous.memLp_of_hasCompactSupport
    (μ := volume.restrict (Set.univ : Set (Vec d))) (p := 2) gm.hasCompactSupport
  let u := hp.toLp gp
  let v := hn.toLp gm
  have hu : (⇑gp) =ᵐ[volume] u := by
    change (⇑gp.toContinuousMap) =ᵐ[volume] u
    exact ae_mono (le_of_eq Measure.restrict_univ.symm) hp.coeFn_toLp.symm
  have hv : (⇑gm) =ᵐ[volume] v := by
    change (⇑gm.toContinuousMap) =ᵐ[volume] v
    exact ae_mono (le_of_eq Measure.restrict_univ.symm) hn.coeFn_toLp.symm
  have hsplit : f = u - v := by
    apply Lp.ext
    apply ae_mono Measure.restrict_le_self
    have hsub := ae_mono (le_of_eq Measure.restrict_univ.symm) (Lp.coeFn_sub u v)
    filter_upwards [hgf, hu, hv, hsub] with x hx hux hvx hs
    rw [hs, Pi.sub_apply, ← hux, ← hvx, ← hx]
    change g x = max (g x) 0 - max (-g x) 0
    rcases le_total 0 (g x) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hplus := nonnegative_compact_strong_limit hm hm' hInv hInv' hL hS hS' T u gp hu
    (fun x => le_max_right (g x) 0)
  have hminus := nonnegative_compact_strong_limit hm hm' hInv hInv' hL hS hS' T v gm hv
    (fun x => le_max_right (-g x) 0)
  simpa only [hsplit, map_sub] using hplus.sub hminus

private theorem strong_limit (f : ScalarL2 (Set.univ : Set (Vec d))) :
    Tendsto (fun i => S' i T f) l (𝓝 (S T f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨u, ⟨g, hgu⟩, hdu⟩ := Metric.mem_closure_iff.mp
    (continuous_compact_data_dense d f) (ε / 4) hδ
  have hlimit := signed_compact_strong_limit hm hm' hInv hInv' hL hS hS' T u g hgu
  filter_upwards [Metric.tendsto_nhds.mp hlimit (ε / 4) hδ] with i hi
  have h₁ := (S' i).dist_apply_le T f u
  have h₂ := S.dist_apply_le T u f
  rw [dist_comm u f] at h₂
  exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)

end FixedTime

/-- Proposition 2.17(ii). The viscous scalar converges strongly at each fixed time,
and the limiting loss of scalar energy is the integrated conditional variance. -/
theorem dissipationIi (h_invariance : dissInvarianceIiStmt) :
    Interfaces.Scalar.dissipationIiStmt := by
  unfold Interfaces.Scalar.dissipationIiStmt
  dsimp only
  intro d hd gamma hg P A hreg L hL j f T _ theta htheta
  let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  let V := Viscous.livePathLawFor hd hg
  have hV : ∀ s nu, IsViscousPathFamily hg s nu (V s nu) :=
    Viscous.livePathLawFor_isViscousPathFamily hd hg
  have hLaw := LimitSelection.isSelectedPathLaw_of_isInviscidLimitFamily hd hg hV hL j
  have hm := scalar_measure_of_weakBorel
    ((LimitSelection.measurable_isInviscidLimitFamily hd hg hV hL).comp
      (measurable_const.prodMk measurable_id : Measurable (fun x : Vec d => (j, x))))
  have hmV (nu : Ioi (0 : ℝ)) : Measurable (fun x => (V sample nu x).toMeasure) := by
    obtain ⟨K, hK⟩ := (hV sample nu).1
    exact measurable_subtype_coe.comp hK.1
  obtain ⟨hInvV, hInv⟩ := h_invariance.1 d hd gamma hg
  obtain ⟨hSV, hS⟩ := h_invariance.2 d hd gamma hg
  obtain ⟨S, hS, _⟩ := hS P A hreg L hL j
  have hthetaS : theta = fun t => S t f := scalar_pathOrbit_unique htheta (hS f).1
  subst theta
  constructor
  · intro thetaNu hthetaNu
    classical
    let S' (nu : Ioi (0 : ℝ)) := (hSV sample nu).exists.choose
    have hS' (nu : Ioi (0 : ℝ)) : isWholeSpacePathSemigroup (V sample nu) (S' nu) :=
      (hSV sample nu).exists.choose_spec
    have he (nu : Ioi (0 : ℝ)) : thetaNu nu = fun t => S' nu t f :=
      scalar_pathOrbit_unique (hthetaNu nu) (hS' nu f).1
    have hh := Filter.comap.isCountablyGenerated (𝓝[>] (0 : ℝ))
      (Subtype.val : Ioi (0 : ℝ) → ℝ)
    exact (@strong_limit d _ _ hh _ _ S S' hm hmV (hInv P A hreg L hL j)
      (hInvV sample) hLaw hS hS' T f).congr (fun nu => congrFun (he nu).symm T)
  · intro g hg' hgf
    exact scalar_variance hm (hInv P A hreg L hL j) S hS f T g hg' hgf

end SpontaneousStochasticity.Deductions.Compact
