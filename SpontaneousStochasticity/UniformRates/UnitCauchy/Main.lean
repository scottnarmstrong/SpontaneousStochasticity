module

public import SpontaneousStochasticity.UniformRates.Interfaces.Closed
import SpontaneousStochasticity.UniformRates.UnitCauchy.Dyadic
import SpontaneousStochasticity.Smoothrate.ViscousAdjoint
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Model.OmegaReg.Measurable
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! # Almost sure operator estimates at unit discount on the side-three cube -/

public section

namespace SpontaneousStochasticity.UniformRates

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set Smoothrate
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

namespace UnitCauchy

variable {d : ℕ} [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)

private abbrev cube (d : ℕ) := openCube (0 : Vec d) 3

private noncomputable abbrev rep (w : OmegaReg d γ) (ν : Ioi (0 : ℝ))
    (f : KilledBoundedLoad (cube d)) :=
  killedResolventRep hd hg w 0 zero_lt_three ν.2 zero_le_one f.1 f.2

private noncomputable abbrev solution (w : OmegaReg d γ) (ν : Ioi (0 : ℝ))
    (f : ScalarL2 (cube d)) :=
  toL2 (killedResolvent hg w 0 3 ν.2 zero_le_one f)

private noncomputable def difference (w : OmegaReg d γ) (μ ν : Ioi (0 : ℝ)) :
    ScalarL2 (cube d) →L[ℝ] ScalarL2 (cube d) :=
  smoothrateViscousOperator hg w 0 3 μ ⟨1, zero_lt_one⟩ -
    smoothrateViscousOperator hg w 0 3 ν ⟨1, zero_lt_one⟩

private lemma difference_apply (w : OmegaReg d γ) (μ ν : Ioi (0 : ℝ))
    (f : ScalarL2 (cube d)) :
    difference hg w μ ν f = solution hg w μ f - solution hg w ν f := by
  simp only [difference, sub_apply, smoothrateViscousOperator_apply, solution]

private lemma difference_adjoint (j : OmegaReg d γ) (μ ν : Ioi (0 : ℝ))
    (f g : ScalarL2 (cube d)) :
    inner ℝ (difference hg j μ ν f) g =
      inner ℝ f (difference hg (killedNegateSample j) μ ν g) := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  simp only [difference, map_sub, adjoint_smoothrateViscousOperator]

/-- A bound for the continuous representatives controls the essential
supremum of the same difference in the Hilbert space realization. -/
private lemma difference_linf (w : OmegaReg d γ) (μ ν : Ioi (0 : ℝ))
    (f : UnitLoad (cube d)) {K : ℝ}
    (h : ∀ x, ENNReal.ofReal |rep hd hg w μ f.1 x - rep hd hg w ν f.1 x| ≤
      ENNReal.ofReal K) :
    eLpNorm (difference hg w μ ν f.1.1) ∞ (volume.restrict (cube d)) ≤ ENNReal.ofReal K := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _), difference_apply]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  have he (t : Ioi (0 : ℝ)) := ((killedResolventRep_spec hd hg w 0 zero_lt_three t.2
    zero_le_one f.1.1 f.1.2 (rep hd hg w t f.1)).mpr rfl).2
  filter_upwards [Lp.coeFn_sub (solution hg w μ f.1.1) (solution hg w ν f.1.1),
    he μ, he ν, ae_restrict_mem (killed_openCube_domain (0 : Vec d) 3).isOpen.measurableSet]
    with x hx hμ hν hxQ
  rw [← ofReal_norm, Real.norm_eq_abs, hx, Pi.sub_apply]
  have hxcl := subset_closure hxQ
  unfold solution
  rw [hμ hxcl, hν hxcl]
  exact h ⟨x, hxcl⟩

/-- Apply the endpoint interpolation estimate to the two signs together.
Each of the two norms then costs at most K. -/
private lemma distance_le (hint : interpolationStmt) (j : OmegaReg d γ)
    (μ ν : Ioi (0 : ℝ)) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (b : Bool) (f : UnitLoad (cube d)) (x : closure (cube d)),
      let w := if b then killedNegateSample j else j
      ENNReal.ofReal |rep hd hg w μ f.1 x - rep hd hg w ν f.1 x| ≤ ENNReal.ofReal K)
    (b : Bool) :
    let w := if b then killedNegateSample j else j
    operatorDistance (rep hd hg w μ) (rep hd hg w ν) (solution hg w μ) (solution hg w ν) ≤
      ENNReal.ofReal (K + K) := by
  let T (a : Bool) := difference hg (if a then killedNegateSample j else j) μ ν
  have hT : ‖T b‖ ≤ K :=
    hint d 0 3 zero_lt_three T K hK (difference_adjoint hg j μ ν)
      (fun a f => difference_linf hd hg _ μ ν f (h a f)) b
  intro w
  rw [operatorDistance, ENNReal.ofReal_add hK hK]
  refine add_le_add (iSup_le fun f => iSup_le (h b f)) (iSup_le fun f => iSup_le fun hf => ?_)
  rw [← difference_apply]
  apply ENNReal.ofReal_le_ofReal
  exact ((T b).le_of_opNorm_le hT f).trans (mul_le_of_le_one_right hK hf)

private noncomputable abbrev series (p : ℝ) (j : ShellSequence d) :=
  ∑' n, weighted p (fun k => dyadicOscillation hd hg (endpoint k) j) n

/-- On a regular sample, the oscillation on each dyadic interval controls
every evaluation of either signed representative. -/
private lemma rep_oscillation (j : OmegaReg d γ) (b : Bool) (f : UnitLoad (cube d))
    (x : closure (cube d)) (n : ℕ) (μ ν : Ioi (0 : ℝ))
    (hμ : μ.1 ∈ Icc (endpoint (n+1)).1 (endpoint n).1)
    (hν : ν.1 ∈ Icc (endpoint (n+1)).1 (endpoint n).1) :
    let w := if b then killedNegateSample j else j
    ENNReal.ofReal |rep hd hg w μ f.1 x - rep hd hg w ν f.1 x| ≤
      dyadicOscillation hd hg (endpoint n) j.1 := by
  rw [endpoint_succ] at hμ hν
  intro w
  unfold dyadicOscillation
  refine le_iSup_of_le μ (le_iSup_of_le ν (le_iSup_of_le hμ (le_iSup_of_le hν
    (le_iSup_of_le b (le_iSup_of_le f (le_iSup_of_le x ?_))))))
  simp only [unitRep, killedExtendRegular, dite_eq_left j.2, w, rep, le_refl]

/-- Finiteness of the weighted series on a regular sample gives a single
constant for all pairs of viscosities, both signs and both operator norms. -/
private theorem cauchy_of_finite (hint : interpolationStmt) (j : OmegaReg d γ)
    {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hj : series hd hg p j.1 ≠ ⊤) :
    cubeCauchy hd hg j 0 zero_lt_three ⟨1, zero_lt_one⟩ p := by
  let X := (series hd hg p j.1).toReal
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  refine ⟨1 + 4 * X, by positivity, ?_⟩
  intro b μ ν hμν hν
  have hv := Real.rpow_pos_of_pos (show 0 < ν.1 from ν.2) p
  let K := 2 * ν.1 ^ p * X
  have hK : 0 ≤ K := by unfold K; positivity
  refine (distance_le hd hg hint j μ ν hK ?_ b).trans ?_
  · intro a f x w
    have hu := oscillation_le hp hp₁ (fun t => rep hd hg w t f.1 x)
      (fun k => dyadicOscillation hd hg (endpoint k) j.1)
      (rep_oscillation hd hg j a f x) μ ν hμν hν
    unfold K X
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ν.1 ^ p), ENNReal.ofReal_toReal hj]
    exact hu
  · apply ENNReal.ofReal_le_ofReal
    unfold K
    linarith only [hv]

omit [NeZero d] in
private lemma exponents {κ : ℝ} (hdim : 2 ≤ d) (hk : 0 < κ) (hk₁ : κ < 1) :
    0 < κ / (4 * (d : ℝ)) ∧ κ / (4 * (d : ℝ)) < 1 ∧
      κ / (4 * (d : ℝ)) < 3 * κ / (8 * (d : ℝ) + 3) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hdim
  have hden : 0 < 4 * (d : ℝ) := by linarith
  refine ⟨div_pos hk hden, (div_lt_iff₀ hden).mpr (by linarith), ?_⟩
  rw [div_lt_div_iff₀ hden (by positivity)]
  have hgap : 0 < 4 * (d : ℝ) - 3 := by linarith
  linarith only [mul_pos hk hgap]

end UnitCauchy

open UnitCauchy

/-- Proposition 7.3, Step 4. At unit discount on the side-three cube,
the two signed resolvents satisfy the almost sure two-viscosity estimate
in both operator norms with exponent κ divided by four times the dimension. -/
theorem unitCauchy (hmeas : supremaMeasurableStmt) (hrate : dyadicRateStmt)
    (hint : interpolationStmt) : unitCauchyStmt := by
  intro d _ hd cstar hc κ hk
  obtain ⟨hp, hp₁, hpq⟩ := exponents hd hk.1 hk.2.1
  obtain ⟨γ₀, hg₀, hcap, hdy⟩ := hrate d hd cstar hc κ hk
  refine ⟨γ₀, hg₀, hcap, ?_⟩
  intro γ hg hs P hP
  have hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32 := ⟨hg, hs.trans hcap⟩
  obtain ⟨C, hC, hbound⟩ := hdy γ hg hs
  obtain ⟨E, hE, hprob, hfinite⟩ := weighted_event P.toMeasure
    (fun n => dyadicOscillation hd hγ (endpoint n))
    (fun n => (hmeas d hd γ hγ).2.2 (endpoint n)) hpq hC
    (fun n => hbound P hP (endpoint n) (endpoint_le_one n))
  have hreg : MeasurableSet (OmegaReg d γ) := Model.omegaReg_measurableSet γ
  refine ⟨OmegaReg d γ ∩ E, hreg.inter hE, ?_, inter_subset_left, ?_⟩
  · exact (mem_ae_iff_prob_eq_one (hreg.inter hE)).mp (Filter.inter_mem
      ((mem_ae_iff_prob_eq_one hreg).mpr (Model.omegaReg_measure_eq_one P hP))
      ((mem_ae_iff_prob_eq_one hE).mpr hprob))
  · intro j hj
    exact cauchy_of_finite hd hγ hint j hp hp₁ (hfinite j.1 hj.2)

end SpontaneousStochasticity.UniformRates
