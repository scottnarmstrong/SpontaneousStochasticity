module

public import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Resolvent.Killed.Operator
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationCarrier

/-!
# Continuity in viscosity and load on the Sobolev carrier

Subtracting the weak forms and testing with the difference gives a local
norm estimate in the value-gradient Hilbert space, also at zero discount.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization
open ZeroTraceSobolev
open scoped RealInnerProductSpace

variable {d : ℕ} [NeZero d] {gamma : ℝ} {Q : Set (Vec d)} {lam : ℝ}

private theorem killed_gradient_difference (hQ : IsOpenBoundedConvexDomain Q)
    {k : CoeffField d} {nu mu A B : ℝ} (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hNu : IsEllipticFieldOn nu A Q (fun x => nu • (1 : Mat d) + k x))
    (hMu : IsEllipticFieldOn mu B Q (fun x => mu • (1 : Mat d) + k x))
    {u v : ZeroTraceSobolev Q} {f g : ScalarL2 Q}
    (hu : IsAlphaShiftedWeakSolution (fun x => nu • (1 : Mat d) + k x) Q lam f u)
    (hv : IsAlphaShiftedWeakSolution (fun x => mu • (1 : Mat d) + k x) Q lam g v)
    {C : ℝ} (hC : 0 ≤ C) (hP : ∀ w : ZeroTraceSobolev Q, ‖toL2 w‖ ≤ C * ‖gradient w‖) :
    ‖gradient (u - v)‖ ≤
      (C * ‖f - g‖ + |nu - mu| * ‖gradient v‖) / nu := by
  let w := u - v
  have hd : shiftedBilin hNu lam v w - shiftedBilin hMu lam v w =
      (nu - mu) * inner ℝ (gradient w) (gradient v) := by
    obtain ⟨v', hv'⟩ := killed_exists_h10_lift hQ v
    obtain ⟨w', hw'⟩ := killed_exists_h10_lift hQ w
    rw [shiftedBilin_apply, shiftedBilin_apply, add_sub_add_left_eq_sub, ← hv', ← hw',
      killed_coefficientPairing_lifts, killed_coefficientPairing_lifts,
      gradient_ofH10Function, gradient_ofH10Function]
    exact killed_flux_difference hNu hMu
  have htest : shiftedBilin hNu lam w w =
      inner ℝ (f - g) (toL2 w) - (nu - mu) * inner ℝ (gradient w) (gradient v) := by
    have h₁ : shiftedBilin hNu lam u w = inner ℝ f (toL2 w) := by
      rw [shiftedBilin_apply]
      exact hu w
    have h₂ : shiftedBilin hMu lam v w = inner ℝ g (toL2 w) := by
      rw [shiftedBilin_apply]
      exact hv w
    change shiftedBilin hNu lam (u - v) w = _
    rw [show shiftedBilin hNu lam (u - v) = shiftedBilin hNu lam u - shiftedBilin hNu lam v
      from map_sub (shiftedBilin hNu lam) u v, sub_apply, h₁, inner_sub_left]
    linarith only [hd, h₂]
  have hco : nu * ‖gradient w‖ ^ 2 ≤ shiftedBilin hNu lam w w := by
    rw [shiftedBilin_apply, real_inner_self_eq_norm_sq]
    exact (mul_norm_gradient_sq_le_coefficientPairing hNu w).trans
      (le_add_of_nonneg_left (mul_nonneg hlam (sq_nonneg _)))
  have hi : inner ℝ (f - g) (toL2 w) ≤ C * ‖f - g‖ * ‖gradient w‖ := by
    calc
      _ ≤ ‖f - g‖ * ‖toL2 w‖ := real_inner_le_norm _ _
      _ ≤ ‖f - g‖ * (C * ‖gradient w‖) := mul_le_mul_of_nonneg_left (hP w) (norm_nonneg _)
      _ = _ := by ring
  have hdiff : -((nu - mu) * inner ℝ (gradient w) (gradient v)) ≤
      |nu - mu| * ‖gradient v‖ * ‖gradient w‖ := by
    calc
      _ ≤ |(nu - mu) * inner ℝ (gradient w) (gradient v)| := neg_le_abs _
      _ = |nu - mu| * |inner ℝ (gradient w) (gradient v)| := abs_mul _ _
      _ ≤ |nu - mu| * (‖gradient w‖ * ‖gradient v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = _ := by ring
  change ‖gradient w‖ ≤ _
  rcases (norm_nonneg (gradient w)).eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  · have henergy : nu * ‖gradient w‖ ^ 2 ≤
        (C * ‖f - g‖ + |nu - mu| * ‖gradient v‖) * ‖gradient w‖ := by
      rw [htest] at hco
      linarith only [hco, hi, hdiff, add_mul (C * ‖f - g‖) (|nu - mu| * ‖gradient v‖) ‖gradient w‖]
    apply (le_div_iff₀ hnu).2
    apply (mul_le_mul_iff_right₀ hz).1
    calc
      ‖gradient w‖ * (‖gradient w‖ * nu) = nu * ‖gradient w‖ ^ 2 := by ring
      _ ≤ (C * ‖f - g‖ + |nu - mu| * ‖gradient v‖) * ‖gradient w‖ := henergy
      _ = _ := mul_comm _ _

omit [NeZero d] in
private theorem killed_sobolev_norm_le {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ w : ZeroTraceSobolev Q, ‖toL2 w‖ ≤ C * ‖gradient w‖)
    (w : ZeroTraceSobolev Q) : ‖w‖ ≤ (C + 1) * ‖gradient w‖ := by
  have h₁ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 (hP w)
  have h₂ : ‖w‖ ^ 2 ≤ ((C + 1) * ‖gradient w‖) ^ 2 := by
    rw [norm_sq_eq, mul_pow]
    rw [mul_pow] at h₁
    have h₃ : 0 ≤ C * ‖gradient w‖ ^ 2 := mul_nonneg hC (sq_nonneg _)
    nlinarith only [h₁, h₃]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).1 h₂

/-- The weak solution family is jointly continuous in positive viscosity and load. -/
theorem killed_weakFamily_continuous_class (hQ : IsOpenBoundedConvexDomain Q)
    (hlam : 0 ≤ lam) {k : CoeffField d}
    (hEll : ∀ nu > 0, ∃ upper, IsEllipticFieldOn nu upper Q (fun x => nu • (1 : Mat d) + k x))
    (F : Set.Ioi (0 : ℝ) × ScalarL2 Q → ZeroTraceSobolev Q)
    (hF : ∀ p : Set.Ioi (0 : ℝ) × ScalarL2 Q,
      IsAlphaShiftedWeakSolution (fun x => (p.1 : ℝ) • (1 : Mat d) + k x) Q lam p.2 (F p)) :
    Continuous F := by
  obtain ⟨C, hC, hP⟩ := exists_poincare_constant hQ
  rw [continuous_iff_continuousAt]
  intro p
  change ContinuousAt F p
  apply tendsto_iff_norm_sub_tendsto_zero.2
  let b (q : Set.Ioi (0 : ℝ) × ScalarL2 Q) :=
    (C + 1) * ((C * ‖q.2 - p.2‖ + |(q.1 : ℝ) - p.1| * ‖gradient (F p)‖) / q.1)
  have hb (q : Set.Ioi (0 : ℝ) × ScalarL2 Q) : ‖F q - F p‖ ≤ b q := by
    obtain ⟨_, hNu⟩ := hEll q.1 q.1.property
    obtain ⟨_, hMu⟩ := hEll p.1 p.1.property
    exact (killed_sobolev_norm_le hC hP _).trans
      (mul_le_mul_of_nonneg_left (killed_gradient_difference hQ q.1.property hlam hNu hMu
        (hF q) (hF p) hC hP) (by positivity))
  have hnum : Continuous (fun q : Set.Ioi (0 : ℝ) × ScalarL2 Q =>
      C * ‖q.2 - p.2‖ + |(q.1 : ℝ) - p.1| * ‖gradient (F p)‖) :=
    (continuous_const.mul (continuous_snd.sub continuous_const).norm).add
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).abs.mul continuous_const)
  have hden : Continuous (fun q : Set.Ioi (0 : ℝ) × ScalarL2 Q => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hbc : ContinuousAt b p := continuous_const.continuousAt.mul
    (hnum.continuousAt.div hden.continuousAt p.1.property.ne')
  have hbzero : b p = 0 := by simp only [b, sub_self, norm_zero, abs_zero, mul_zero,
    zero_mul, add_zero, zero_div]
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  change Filter.Tendsto b _ (nhds (b p)) at hbc
  simpa only [hbzero] using hbc

/-- At fixed sample and discount the solution class is jointly continuous in
positive viscosity and the scalar L² load. -/
theorem killedResolvent_continuous_class (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (z : Vec d) (r : ℝ) (hlam : 0 ≤ lam) :
    Continuous (fun p : Set.Ioi (0 : ℝ) × ScalarL2 (openCube z r) =>
      killedResolvent hgamma j z r p.1.property hlam p.2) := by
  let hQ := killed_openCube_domain z r
  apply killed_weakFamily_continuous_class hQ hlam (k := anchoredStream hgamma j)
  · intro nu hn
    exact killed_exists_viscous_ellipticity hQ hn (killed_anchoredStream_skew hgamma j)
      (killed_anchoredStream_continuous hgamma j).continuousOn
  · intro p
    exact (killedResolvent_weak_iff hgamma j z r p.1.property hlam p.2 _).2 rfl

end SpontaneousStochasticity.Resolvent
