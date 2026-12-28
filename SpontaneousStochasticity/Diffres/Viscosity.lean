module

public import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
import SpontaneousStochasticity.Resolvent.Killed.Operator
import SpontaneousStochasticity.Resolvent.Killed.ContinuousClass
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.Analysis.Calculus.Deriv.Slope
import SpontaneousStochasticity.Model.OmegaReg.Properties

/-!
# Differentiating the killed resolvent in viscosity

The class continuity comes from the two-viscosity energy comparison.
The difference quotient pairs the gradient at the moving viscosity with
the reversed-stream gradient at the reference viscosity.
-/

public section

namespace SpontaneousStochasticity.Diffres

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent Set Topology Filter
open ZeroTraceSobolev
open scoped ContDiff ENNReal Matrix.Norms.Elementwise RealInnerProductSpace

variable {d : ℕ} [NeZero d] {gamma lam : ℝ}
variable (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
variable (z : Vec d) (r : ℝ)

omit [NeZero d] in
private theorem anchored_elliptic {nu : ℝ} (hnu : 0 < nu) :
    ∃ B, IsEllipticFieldOn nu B (openCube z r)
      (fun x => nu • (1 : Mat d) + anchoredStream hgamma j x) :=
  killed_exists_viscous_ellipticity (killed_openCube_domain z r) hnu
    (killed_anchoredStream_skew hgamma j) (killed_anchoredStream_continuous hgamma j).continuousOn

private theorem anchored_eq_linear {nu B : ℝ} (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hEll : IsEllipticFieldOn nu B (openCube z r)
      (fun x => nu • (1 : Mat d) + anchoredStream hgamma j x))
    (f : ScalarL2 (openCube z r)) :
    killedResolvent hgamma j z r hnu hlam f =
      killedResolventLinear (killed_openCube_domain z r) hnu hlam hEll f :=
  (killedResolventLinear_weak_iff (killed_openCube_domain z r) hnu hlam hEll f _).1
    ((killedResolvent_weak_iff hgamma j z r hnu hlam f _).2 rfl)

private theorem reversed_eq_linear {nu B : ℝ} (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hEll : IsEllipticFieldOn nu B (openCube z r)
      (fun x => nu • (1 : Mat d) - anchoredStream hgamma j x))
    (g : ScalarL2 (openCube z r)) :
    killedResolvent hgamma (killedNegateSample j) z r hnu hlam g =
      killedResolventLinear (killed_openCube_domain z r) hnu hlam hEll g :=
  (killedResolventLinear_weak_iff (killed_openCube_domain z r) hnu hlam hEll g _).1
    (killedResolvent_negate_weak hgamma j z r hnu hlam g)

private theorem anchored_gradient_continuous (hlam : 0 ≤ lam)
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

/-- On each triadic cube, both killed gradients are continuous in positive viscosity. -/
theorem killedResolvent_gradient_continuous (M : ℕ) (hlam : 0 < lam) :
    let r := (3 : ℝ) ^ M
    ∀ f g : ScalarL2 (openCube (0 : Vec d) r),
      Continuous (fun nu : Ioi (0 : ℝ) =>
        gradient (killedResolvent hgamma j 0 r nu.property hlam.le f)) ∧
      Continuous (fun nu : Ioi (0 : ℝ) =>
        gradient (killedResolvent hgamma (killedNegateSample j) 0 r nu.property hlam.le g)) := by
  intro r f g
  exact ⟨anchored_gradient_continuous hgamma j 0 r hlam.le f,
    anchored_gradient_continuous hgamma (killedNegateSample j) 0 r hlam.le g⟩

private theorem anchored_pairing_sub {nu mu : ℝ} (hnu : 0 < nu) (hmu : 0 < mu)
    (hlam : 0 ≤ lam) (f g : ScalarL2 (openCube z r)) :
    inner ℝ g (toL2 (killedResolvent hgamma j z r hnu hlam f)) -
        inner ℝ g (toL2 (killedResolvent hgamma j z r hmu hlam f)) =
      -(nu - mu) *
        inner ℝ (gradient (killedResolvent hgamma (killedNegateSample j) z r hmu hlam g))
          (gradient (killedResolvent hgamma j z r hnu hlam f)) := by
  obtain ⟨_, hNu⟩ := anchored_elliptic hgamma j z r hnu
  obtain ⟨_, hMu⟩ := anchored_elliptic hgamma j z r hmu
  obtain ⟨B, hT⟩ := anchored_elliptic hgamma (killedNegateSample j) z r hmu
  have hMuT : IsEllipticFieldOn mu B (openCube z r)
      (fun x => mu • (1 : Mat d) - anchoredStream hgamma j x) := by
    simpa only [killed_anchoredStream_negate, sub_eq_add_neg] using hT
  rw [anchored_eq_linear hgamma j z r hnu hlam hNu,
    anchored_eq_linear hgamma j z r hmu hlam hMu,
    reversed_eq_linear hgamma j z r hmu hlam hMuT, ← inner_sub_right]
  exact killedResolventL2_twoViscosity (killed_openCube_domain z r) hnu hmu hlam
    (Eventually.of_forall (killed_anchoredStream_skew hgamma j)) hNu hMu hMuT f g

/-- The signed pairing is continuously differentiable in positive viscosity, with the
reversed-stream gradient in the derivative and the sharp energy bound. The scalar extension
by zero is used only to state ordinary real differentiability on the open interval. -/
theorem killedResolvent_viscosity (hlam : 0 < lam) (f g : ScalarL2 (openCube z r)) :
    let F (nu : ℝ) := if hnu : 0 < nu then
      inner ℝ g (toL2 (killedResolvent hgamma j z r hnu hlam.le f)) else 0
    ContDiffOn ℝ 1 F (Ioi 0) ∧ ∀ (nu : ℝ) (hnu : 0 < nu),
      HasDerivAt F
        (-inner ℝ (gradient (killedResolvent hgamma (killedNegateSample j) z r hnu hlam.le g))
          (gradient (killedResolvent hgamma j z r hnu hlam.le f))) nu ∧
      nu * ‖gradient (killedResolvent hgamma j z r hnu hlam.le f)‖ ^ 2 ≤ ‖f‖ ^ 2 / (4 * lam) := by
  classical
  intro F
  let G (nu : Ioi (0 : ℝ)) := gradient (killedResolvent hgamma j z r nu.property hlam.le f)
  let H (nu : Ioi (0 : ℝ)) :=
    gradient (killedResolvent hgamma (killedNegateSample j) z r nu.property hlam.le g)
  have hG : Continuous G := anchored_gradient_continuous hgamma j z r hlam.le f
  have hH : Continuous H :=
    anchored_gradient_continuous hgamma (killedNegateSample j) z r hlam.le g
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
    dsimp only [F]
    rw [dite_eq_left hx, dite_eq_left hnu, anchored_pairing_sub, neg_mul, neg_div,
      mul_div_cancel_left₀ _ hxn]
  refine ⟨?_, fun nu hnu => ⟨hD nu hnu, ?_⟩⟩
  · rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun nu hn => (hD nu hn).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero, continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun nu => -inner ℝ (H nu) (G nu)) := (hH.inner hG).neg
    convert hc using 1
    funext nu
    exact (hD nu nu.property).deriv
  · obtain ⟨_, hEll⟩ := anchored_elliptic hgamma j z r hnu
    rw [anchored_eq_linear hgamma j z r hnu hlam.le hEll]
    rw [div_eq_inv_mul]
    exact (killedResolventL2_energy (killed_openCube_domain z r) hnu hlam
      (Eventually.of_forall (killed_anchoredStream_skew hgamma j)) hEll f).2

omit [NeZero d] in
private theorem gradient_inner_eq_integral {Q : Set (Vec d)} (u v : ZeroTraceSobolev Q) :
    inner ℝ (gradient u) (gradient v) =
      ∫ x in Q, vecDot ((gradient u) x).toVec ((gradient v) x).toVec := by
  simp only [MeasureTheory.L2.inner_def, HilbertVec.inner_def]

/-- On the common full-measure regularity event, the signed pairing is continuously
differentiable for every triadic cube, positive discount and pair of real L² loads. -/
theorem killedResolvent_viscosity_on_OmegaReg {cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P) :
    MeasurableSet (OmegaReg d gamma) ∧ P.toMeasure (OmegaReg d gamma) = 1 ∧
    ∀ (j : OmegaReg d gamma) (M : ℕ) (lam : ℝ) (hlam : 0 < lam),
      let r := (3 : ℝ) ^ M
      let Q := openCube (0 : Vec d) r
      ∀ f g : ScalarL2 Q,
        let F (nu : ℝ) := if hnu : 0 < nu then
          inner ℝ g (toL2 (killedResolvent hgamma j 0 r hnu hlam.le f)) else 0
        ContDiffOn ℝ 1 F (Ioi 0) ∧ ∀ (nu : ℝ) (hnu : 0 < nu),
          let u := gradient (killedResolvent hgamma j 0 r hnu hlam.le f)
          let v := gradient (killedResolvent hgamma (killedNegateSample j) 0 r hnu hlam.le g)
          HasDerivAt F (-(∫ x in Q, vecDot (v x).toVec (u x).toVec)) nu ∧
            nu * ‖u‖ ^ 2 ≤ ‖f‖ ^ 2 / (4 * lam) := by
  obtain ⟨hm, hp, _⟩ := Model.omegaReg_properties P hP
  refine ⟨hm, hp, fun j M lam hlam f g => ?_⟩
  obtain ⟨hC, hD⟩ := killedResolvent_viscosity hgamma j 0 ((3 : ℝ) ^ M) hlam f g
  refine ⟨hC, fun nu hnu => ?_⟩
  simpa only [gradient_inner_eq_integral] using hD nu hnu

/-- The derivative and energy clauses of the killed-resolvent proposition. -/
theorem killedResolvent_viscosity_formula {cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P) :
    MeasurableSet (OmegaReg d gamma) ∧ P.toMeasure (OmegaReg d gamma) = 1 ∧
    ∀ (j : OmegaReg d gamma) (M : ℕ) (lam : ℝ) (hlam : 0 < lam),
      let r := (3 : ℝ) ^ M
      let Q := openCube (0 : Vec d) r
      ∀ (f g : ScalarL2 Q) (nu : ℝ) (hnu : 0 < nu),
        let F (mu : ℝ) := if hmu : 0 < mu then
          inner ℝ g (toL2 (killedResolvent hgamma j 0 r hmu hlam.le f)) else 0
        let u := gradient (killedResolvent hgamma j 0 r hnu hlam.le f)
        let v := gradient (killedResolvent hgamma (killedNegateSample j) 0 r hnu hlam.le g)
        deriv F nu = -(∫ x in Q, vecDot (v x).toVec (u x).toVec) ∧
          nu * ‖u‖ ^ 2 ≤ ‖f‖ ^ 2 / (4 * lam) := by
  obtain ⟨hm, hp, h⟩ := killedResolvent_viscosity_on_OmegaReg hgamma P hP
  refine ⟨hm, hp, fun j M lam hlam f g nu hnu => ?_⟩
  obtain ⟨hD, hE⟩ := (h j M lam hlam f g).2 nu hnu
  exact ⟨hD.deriv, hE⟩

end SpontaneousStochasticity.Diffres
