module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
import SpontaneousStochasticity.UniformRates.FixedData
public import SpontaneousStochasticity.Deductions.Local.Loads
import SpontaneousStochasticity.UniformRates.Suprema.Pairings
import all SpontaneousStochasticity.Resolvent.Killed.BoundedCoefficient
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.Killed.ContinuousClass
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SpontaneousStochasticity.Bilinear.PowerIntegral
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Mathlib.MeasureTheory.Measure.Prod

/-! # Integration of the gradient estimate in Proposition 2.5 -/

public section

namespace SpontaneousStochasticity.Deductions.Local

open UniformRates Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set Topology Filter
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal Interval Matrix.Norms.Elementwise

/-- Two-viscosity identity from Lemma 3.4. -/
@[expose] def TwoViscosity : Prop :=
  ∀ {d : ℕ} {Q : Set (Vec d)} {k : CoeffField d} {nu lam : ℝ}
    [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    {mu : ℝ} (hnu : 0 < nu) (hmu : 0 < mu) (hlam : 0 ≤ lam)
    (hk : MemLp k ∞ (volume.restrict Q))
    (_hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (f g : ScalarL2 Q),
    inner ℝ g (killedSkewResolventL2 hQ hnu hlam hk f - killedSkewResolventL2 hQ hmu hlam hk f) =
      -(nu - mu) * inner ℝ (gradient (killedSkewResolventLinear hQ hmu hlam hk.neg g))
        (gradient (killedSkewResolventLinear hQ hnu hlam hk f))

variable {d : ℕ} [NeZero d] {γ : ℝ}

private theorem pairing_sub (htwo : TwoViscosity)
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : OmegaReg d γ) (z : Vec d) (r : ℝ)
    {nu mu : ℝ} (hnu : 0 < nu) (hmu : 0 < mu)
    {lam : ℝ} (hlam : 0 ≤ lam) (f g : ScalarL2 (openCube z r)) :
    inner ℝ g (toL2 (killedResolvent hg j z r hnu hlam f)) -
        inner ℝ g (toL2 (killedResolvent hg j z r hmu hlam f)) =
      -(nu - mu) *
        inner ℝ (gradient (killedResolvent hg (killedNegateSample j) z r hmu hlam g))
          (gradient (killedResolvent hg j z r hnu hlam f)) := by
  let Q := openCube z r
  let hQ := killed_openCube_domain z r
  have hk : MemLp (anchoredStream hg j) ∞ (volume.restrict Q) := by
    have hc := killed_anchoredStream_continuous hg j
    obtain ⟨B, hB⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
      hc.continuousOn
    apply memLp_top_of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    exact hB x (subset_closure hx)
  have hs := Eventually.of_forall (f := ae (volume.restrict Q)) (killed_anchoredStream_skew hg j)
  have he {t : ℝ} (ht : 0 < t) :
      killedResolvent hg j z r ht hlam f = killedSkewResolventLinear hQ ht hlam hk f :=
    (killedSkewResolventLinear_weak_iff hQ ht hlam hk hs f _).mp
      ((killedResolvent_weak_iff hg j z r ht hlam f _).mpr rfl)
  have ht : killedResolvent hg (killedNegateSample j) z r hmu hlam g =
      killedSkewResolventLinear hQ hmu hlam hk.neg g := by
    apply (killedSkewResolventLinear_weak_iff hQ hmu hlam hk.neg _ g _).mp
    · simpa only [Pi.neg_apply, sub_eq_add_neg] using killedResolvent_negate_weak hg j z r hmu hlam g
    · filter_upwards [hs] with x hx
      simp only [Pi.neg_apply, matTranspose, Matrix.transpose_neg, show (anchoredStream hg j x).transpose =
        -anchoredStream hg j x from hx]
  rw [he hnu, he hmu, ht, ← inner_sub_right]
  exact htwo hQ hnu hmu hlam hk hs f g

private theorem anchored_gradient_continuous (hgamma : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : OmegaReg d γ)
    (z : Vec d) (r : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : ScalarL2 (openCube z r)) :
    Continuous (fun nu : Ioi (0 : ℝ) =>
      gradient (killedResolvent hgamma j z r nu.property hlam f)) := by
  let Q := openCube z r
  let P := Ioi (0 : ℝ)
  let V (p : P × ScalarL2 Q) : ZeroTraceSobolev Q :=
    killedResolvent hgamma j z r p.1.property hlam p.2
  have hV : Continuous V := killedResolvent_continuous_class hgamma j z r hlam
  have hp : Continuous (fun nu : P => (nu, f)) := continuous_id.prodMk continuous_const
  have hU : Continuous (fun nu : P => V (nu, f)) := hV.comp' hp
  change Continuous (fun nu : P => gradient (V (nu, f)))
  exact (gradient (U := Q)).continuous.comp' hU

/-- On the regularity event the resolvent difference is bounded by the
positive-viscosity integral of the absolute gradient pairing. The interval
integral is finite on every compact subinterval of positive viscosities. -/
private theorem integral_bound (htwo : TwoViscosity)
    (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (lam : Ioi (0 : ℝ)) (f g : ScalarL2 (openCube z r)) (j : OmegaReg d γ)
    (μ ν : Ioi (0 : ℝ)) (hμν : (μ : ℝ) ≤ ν) :
    let R := fun (t : Ioi (0 : ℝ)) =>
      killedResolvent hγ j z r t.property lam.property.le f
    let D := fun t : ℝ => if ht : 0 < t then
      inner ℝ
        (gradient (killedResolvent hγ (killedNegateSample j) z r ht lam.property.le g))
        (gradient (R ⟨t, ht⟩))
      else 0
    IntervalIntegrable (fun t => |D t|) volume μ ν ∧
      |inner ℝ g (toL2 (R μ) - toL2 (R ν))| ≤ ∫ t in (μ : ℝ)..(ν : ℝ), |D t| := by
  intro R D
  let F (t : ℝ) := if ht : 0 < t then inner ℝ g (toL2 (R ⟨t, ht⟩)) else 0
  let G (nu : Ioi (0 : ℝ)) := gradient (killedResolvent hγ j z r nu.property lam.2.le f)
  let H (nu : Ioi (0 : ℝ)) :=
    gradient (killedResolvent hγ (killedNegateSample j) z r nu.property lam.2.le g)
  have hG : Continuous G := anchored_gradient_continuous hγ j z r lam.2.le f
  have hH : Continuous H :=
    anchored_gradient_continuous hγ (killedNegateSample j) z r lam.2.le g
  have hD (nu : ℝ) (hnu : 0 < nu) :
      HasDerivAt F (-inner ℝ (H ⟨nu, hnu⟩) (G ⟨nu, hnu⟩)) nu := by
    apply hasDerivAt_iff_tendsto_slope.2
    let D (x : ℝ) := if hx : 0 < x then -inner ℝ (H ⟨nu, hnu⟩) (G ⟨x, hx⟩) else 0
    have hcont : ContinuousOn D (Ioi 0) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous (fun x => -inner ℝ (H ⟨nu, hnu⟩) (G x)) :=
        (continuous_const.inner (𝕜 := ℝ) hG).neg
      convert hc using 1
      funext x
      exact dite_eq_left x.property
    have hAt := (hcont nu hnu).continuousAt (isOpen_Ioi.mem_nhds hnu)
    have hsub : Tendsto D (𝓝[≠] nu) (𝓝 (-inner ℝ (H ⟨nu, hnu⟩) (G ⟨nu, hnu⟩))) := by
      simpa only [D, dite_eq_left hnu] using hAt.tendsto.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ x in 𝓝[≠] nu, 0 < x :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hnu)
    apply hsub.congr'
    filter_upwards [hpos, self_mem_nhdsWithin] with x hx hne
    have hxn : x - nu ≠ 0 := sub_ne_zero.mpr (fun he => hne (Set.mem_singleton_iff.mpr he))
    change (if h : 0 < x then -inner ℝ (H ⟨nu, hnu⟩) (G ⟨x, h⟩) else 0) = slope F nu x
    rw [dite_eq_left hx, slope_def_field]
    dsimp only [F, R]
    rw [dite_eq_left hx, dite_eq_left hnu, pairing_sub htwo hγ j z r hx hnu lam.2.le f g, neg_mul, neg_div,
      mul_div_cancel_left₀ _ hxn]
  have hpos : [[(μ : ℝ), (ν : ℝ)]] ⊆ Ioi 0 := by
    rw [uIcc_of_le hμν]
    exact fun _ ht => μ.property.trans_le ht.1
  have hdAt (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt F (-D t) t := by
    have ht' : 0 < t := ht
    simpa only [D, dite_eq_left ht'] using hD t ht'
  have hc : ContinuousOn (fun t => -D t) (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous (fun t => -inner ℝ (H t) (G t)) := (hH.inner hG).neg
    convert hcont using 1
    funext t
    change -D t.1 = _
    dsimp only [D]
    rw [dite_eq_left (show 0 < t.1 from t.property)]
  have hi : IntervalIntegrable (fun t => -D t) volume μ ν :=
    (hc.mono hpos).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hdAt t (hpos ht)) hi
  have hbound := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun t => -D t) hμν
  rw [hFTC] at hbound
  simp only [Real.norm_eq_abs, abs_neg] at hbound
  refine ⟨?_, ?_⟩
  · simpa only [Real.norm_eq_abs, abs_neg] using hi.norm
  · have hμ : 0 < (μ : ℝ) := μ.property
    have hν : 0 < (ν : ℝ) := ν.property
    rw [inner_sub_right, abs_sub_comm]
    simpa only [F, dite_eq_left hμ, dite_eq_left hν] using hbound

private noncomputable def density (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (M : ℕ+) (lam : Ioi (0 : ℝ)) (j : ShellSequence d) (t : ℝ) : ℝ≥0∞ :=
  if ht : 0 < t then ENNReal.ofReal t⁻¹ * gradientSup hg M lam ⟨t, ht⟩ j else 0

private theorem density_measurable
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (M : ℕ+) (lam : Ioi (0 : ℝ)) :
    Measurable (Function.uncurry (density (d := d) hg M lam)) := by
  let S : Set (ShellSequence d × ℝ) := Prod.snd ⁻¹' Ioi 0
  let _ : DecidablePred (· ∈ S) := by
    change DecidablePred (fun p : ShellSequence d × ℝ => 0 < p.2)
    infer_instance
  let t (p : S) : Ioi (0 : ℝ) := ⟨p.1.2, p.2⟩
  have ht : Measurable t := (measurable_snd.comp measurable_subtype_coe).subtype_mk
  have hj : Measurable (fun p : S => p.1.1) := measurable_fst.comp measurable_subtype_coe
  have h := (Suprema.gradientSup_measurable hg M lam).comp (hj.prodMk ht)
  have hi : Measurable (fun p : S => ENNReal.ofReal p.1.2⁻¹) :=
    ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_subtype_coe).inv
  exact Measurable.dite (hi.mul h) measurable_const (show MeasurableSet S from
    measurable_snd measurableSet_Ioi)

private theorem pair_le_integral (htwo : TwoViscosity) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (M : ℕ+) (lam : Ioi (0 : ℝ)) (j : OmegaReg d γ)
    (a b : Ioi (0 : ℝ)) (hab : a ≤ b) :
    let r := (3 : ℝ) ^ (M : ℕ)
    let Q := openCube (0 : Vec d) r
    ∀ f g : UnitLoad Q,
      let R (t : Ioi (0 : ℝ)) :=
        killedResolventOnSamples hg j.1 0 r t.2 lam.2.le f.1.1
      ENNReal.ofReal |inner ℝ g.1.1 (toL2 (R a) - toL2 (R b))| ≤
        ∫⁻ t in Ioc a.1 b.1, density hg M lam j.1 t := by
  intro r Q f g R
  let U (t : Ioi (0 : ℝ)) := killedResolvent hg j 0 r t.2 lam.2.le f.1.1
  let V (t : Ioi (0 : ℝ)) := killedResolvent hg (killedNegateSample j) 0 r t.2 lam.2.le g.1.1
  let D (t : ℝ) := if ht : 0 < t then
    inner ℝ (gradient (V ⟨t, ht⟩)) (gradient (U ⟨t, ht⟩)) else 0
  have he (t : Ioi (0 : ℝ)) : R t = U t := by
    simp only [R, U, killedResolventOnSamples, dite_eq_left j.2]
  rw [he, he]
  have hi := integral_bound htwo hg 0 r lam f.1.1 g.1.1 j a b hab
  refine (ENNReal.ofReal_le_ofReal hi.2).trans ?_
  have hle : a.1 ≤ b.1 := hab
  rw [intervalIntegral.integral_of_le hle, ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hi.1)
    (Filter.Eventually.of_forall fun t => abs_nonneg (D t))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht₀ := a.2.trans ht.1
  let v : Ioi (0 : ℝ) := ⟨t, ht₀⟩
  have hneg : ShellField.negateSequence j.1 ∈ OmegaReg d γ := (killedNegateSample j).2
  have hpair : ENNReal.ofReal |t * D t| ≤ gradientSup hg M lam v j.1 := by
    unfold gradientSup
    refine le_iSup_of_le f (le_iSup_of_le g ?_)
    simp only [D, U, V, v, dite_eq_left ht₀, killedResolventOnSamples, dite_eq_left j.2,
      dite_eq_left hneg, killedNegateSample]
    exact le_rfl
  change ENNReal.ofReal |D t| ≤ density hg M lam j.1 t
  rw [density, dite_eq_left ht₀]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hpair (ENNReal.ofReal t⁻¹))
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht₀.le), abs_mul, abs_of_pos ht₀,
    ← mul_assoc, inv_mul_cancel₀ ht₀.ne', one_mul]

private theorem oscillation_le_integral (htwo : TwoViscosity) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (M : ℕ+) (lam ν : Ioi (0 : ℝ)) (j : OmegaReg d γ) :
    resolventSup hg M lam ν j.1 ≤ ∫⁻ t in Ioc 0 ν.1, density hg M lam j.1 t := by
  let r := (3 : ℝ) ^ (M : ℕ)
  let Q := openCube (0 : Vec d) r
  let : IsFiniteMeasure (volume.restrict Q) :=
    (killed_openCube_domain (0 : Vec d) r).isFiniteMeasure_restrict_volume
  unfold resolventSup
  refine iSup_le fun a => iSup_le fun b => iSup_le fun ha => iSup_le fun hb =>
    iSup_le fun f => ?_
  rw [l1_eq_sup_inner]
  apply iSup_le
  intro g
  rcases le_total a b with h | h
  · exact (pair_le_integral htwo hg M lam j a b h f g).trans
      (lintegral_mono_set (Ioc_subset_Ioc a.2.le hb))
  · rw [← neg_sub, inner_neg_right, abs_neg]
    exact (pair_le_integral htwo hg M lam j b a h f g).trans
      (lintegral_mono_set (Ioc_subset_Ioc b.2.le ha))

/-- Proposition 2.5, last estimate. First dominate every data and viscosity
pair by one pathwise integral. Tonelli and the exact power integral then
give the factor reciprocal to the sensitivity exponent. -/
theorem viscosityRate (htwo : TwoViscosity) : viscosityRateStmt := by
  intro d _ hd γ cstar hg P hP M lam κ K hk hK hp ν hν
  have hfull : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).mpr
      (Model.omegaReg_measure_eq_one P hP)
  have hdom : (∫⁻ j, resolventSup hg M lam ν j ∂P.toMeasure) ≤
      ∫⁻ j, ∫⁻ t in Ioc 0 ν.1, density hg M lam j t ∂volume ∂P.toMeasure := by
    apply lintegral_mono_ae
    filter_upwards [hfull] with j hj
    exact oscillation_le_integral htwo hg M lam ν ⟨j, hj⟩
  refine hdom.trans ?_
  rw [lintegral_lintegral_swap (μ := P.toMeasure) (ν := volume.restrict (Ioc 0 ν.1))
    (density_measurable hg M lam).aemeasurable, div_eq_mul_inv, mul_assoc]
  refine le_trans ?_ (Bilinear.bilinear_power_lintegral_le hk le_rfl ν.2 hK.le)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [density, dite_eq_left ht.1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hp ⟨t, ht.1⟩ (ht.2.trans hν)) (ENNReal.ofReal t⁻¹)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le), Real.rpow_sub ht.1, Real.rpow_one]
  change ENNReal.ofReal (t⁻¹ * (K * t ^ κ)) = ENNReal.ofReal (K * (t ^ κ / t))
  congr 1
  ring

end SpontaneousStochasticity.Deductions.Local
