module

public import SpontaneousStochasticity.Closed.BoundedIterate
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.AlphaShiftedWeakSolution

/-!
# Uniform stability in the discount and load

The positive-shift resolvent identity applies in the scalar L² carrier.
The essential-supremum contraction gives a perturbation estimate uniform
in viscosity.
-/

public section

namespace SpontaneousStochasticity.Closed

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent Set
open ZeroTraceSobolev
open scoped ENNReal

/-- The two-discount resolvent identity for the sample-indexed L² classes. -/
theorem closedCube_discountIdentity {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam lam' : Ioi (0 : ℝ)) (f : ScalarL2 (openCube z r)) :
    let R (l : Ioi (0 : ℝ)) (g : ScalarL2 (openCube z r)) :=
      toL2 (killedResolvent hg j z r nu.property l.property.le g)
    R lam f - R lam' f = ((lam' : ℝ) - lam) • R lam (R lam' f) := by
  intro R
  let Q := openCube z r
  let A (x : Vec d) := (nu : ℝ) • (1 : Mat d) + anchoredStream hg j x
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity (killed_openCube_domain z r)
    nu.property (killed_anchoredStream_skew hg j)
    (killed_anchoredStream_continuous hg j).continuousOn
  have he (l : Ioi (0 : ℝ)) (g : ScalarL2 Q) :
      R l g = alphaShiftedResolvent A l.property nu.property hEll g := by
    apply congrArg toL2
    exact (isAlphaShiftedWeakSolution_iff_eq A l.property nu.property hEll g _).1
      ((killedResolvent_weak_iff hg j z r nu.property l.property.le g _).2 rfl)
  have h := alphaShiftedResolvent_resolvent_identity A lam.property lam'.property nu.property hEll
  have hf := congrArg (fun T : ScalarL2 Q →L[ℝ] ScalarL2 Q => T f) h
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply] at hf
  simpa only [he] using hf

private theorem closedCube_boundedResolvent_sub {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam : Ioi (0 : ℝ)) (f g : KilledBoundedLoad (openCube z r)) :
    let diff : KilledBoundedLoad (openCube z r) :=
      ⟨f.1 - g.1, (f.2.sub g.2).ae_eq (Lp.coeFn_sub f.1 g.1).symm⟩
    (killedBoundedResolvent hg j z r nu lam f).1 -
      (killedBoundedResolvent hg j z r nu lam g).1 =
      (killedBoundedResolvent hg j z r nu lam diff).1 := by
  intro diff
  let Q := openCube z r
  let A (x : Vec d) := (nu : ℝ) • (1 : Mat d) + anchoredStream hg j x
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity (killed_openCube_domain z r)
    nu.property (killed_anchoredStream_skew hg j)
    (killed_anchoredStream_continuous hg j).continuousOn
  let T : ScalarL2 Q →L[ℝ] ScalarL2 Q :=
    alphaShiftedResolvent A lam.property nu.property hEll
  have he (F : KilledBoundedLoad Q) : (killedBoundedResolvent hg j z r nu lam F).1 = T F.1 := by
    apply congrArg toL2
    exact (isAlphaShiftedWeakSolution_iff_eq A lam.property nu.property hEll F.1 _).1
      ((killedResolvent_weak_iff hg j z r nu.property lam.property.le F.1 _).2 rfl)
  rw [he, he, he]
  exact (T.map_sub f.1 g.1).symm

/-- A single positive-viscosity resolvent changes by at most the sum of the
load error divided by the first discount and the discount error times the
second load bound divided by both discounts. -/
theorem closedCube_boundedResolvent_stability {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam lam' : Ioi (0 : ℝ)) (f g : KilledBoundedLoad (openCube z r))
    {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hgD : ∀ᵐ x ∂volume.restrict (openCube z r), |g.1 x| ≤ D)
    (hfg : ∀ᵐ x ∂volume.restrict (openCube z r), |f.1 x - g.1 x| ≤ δ) :
    ∀ᵐ x ∂volume.restrict (openCube z r),
      |(killedBoundedResolvent hg j z r nu lam f).1 x -
        (killedBoundedResolvent hg j z r nu lam' g).1 x| ≤
      (lam : ℝ)⁻¹ * δ + |(lam' : ℝ) - lam| * ((lam : ℝ)⁻¹ * ((lam' : ℝ)⁻¹ * D)) := by
  let Q := openCube z r
  let μ := volume.restrict Q
  let R (l : Ioi (0 : ℝ)) := killedBoundedResolvent hg j z r nu l
  let F : KilledBoundedLoad Q :=
    ⟨f.1 - g.1, (f.2.sub g.2).ae_eq (Lp.coeFn_sub f.1 g.1).symm⟩
  let u := R lam f
  let v := R lam' g
  let w := R lam v
  let b := ((lam' : ℝ) - lam)
  have hF : ∀ᵐ x ∂μ, |F.1 x| ≤ δ := by
    filter_upwards [hfg, Lp.coeFn_sub f.1 g.1] with x hx he
    change |(f.1 - g.1) x| ≤ δ
    rw [he]
    exact hx
  have hw := closed_boundedResolvent_ae_abs_le hg j z r nu lam v
    (mul_nonneg (inv_nonneg.mpr lam'.property.le) hD)
    (closed_boundedResolvent_ae_abs_le hg j z r nu lam' g hD hgD)
  have hRF := closed_boundedResolvent_ae_abs_le hg j z r nu lam F hδ hF
  have hclass : u.1 - v.1 = (R lam F).1 + b • w.1 := by
    calc
      _ = (u.1 - (R lam g).1) + ((R lam g).1 - v.1) := by abel
      _ = _ := congrArg₂ (· + ·) (closedCube_boundedResolvent_sub hg j z r nu lam f g)
        (closedCube_discountIdentity hg j z r nu lam lam' g.1)
  have hae : (fun x => u.1 x - v.1 x) =ᵐ[μ] (fun x => (R lam F).1 x + b * w.1 x) := by
    filter_upwards [Lp.coeFn_sub u.1 v.1, Lp.coeFn_add (R lam F).1 (b • w.1),
      Lp.coeFn_smul b w.1] with x hx hs hb
    rw [← Pi.sub_apply, ← hx, hclass, hs, Pi.add_apply, hb, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hae, hRF, hw] with x hx hf' hw'
  change |u.1 x - v.1 x| ≤ _
  rw [hx]
  exact (abs_add_le ..).trans (add_le_add hf'
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw' (abs_nonneg _)))

end SpontaneousStochasticity.Closed
