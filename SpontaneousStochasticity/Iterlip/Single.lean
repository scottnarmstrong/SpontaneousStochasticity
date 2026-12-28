module

public import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Resolvent.Killed.Operator
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # The single killed resolvent estimate in viscosity -/

public section

namespace SpontaneousStochasticity.Resolvent

open Homogenization MeasureTheory DivergenceFormProcess.Form ZeroTraceSobolev
open scoped RealInnerProductSpace

variable {d : ℕ} [NeZero d] {gamma : ℝ} {Q : Set (Vec d)}

private theorem gradient_norm_le_of_energy {nu lam G F : ℝ}
    (hnu : 0 < nu) (hlam : 0 < lam) (hG : 0 ≤ G) (hF : 0 ≤ F)
    (h : nu * G ^ 2 ≤ (4 * lam)⁻¹ * F ^ 2) :
    G ≤ F / Real.sqrt (4 * lam * nu) := by
  have hp : 0 < 4 * lam * nu := by positivity
  have hh : 4 * lam * (nu * G ^ 2) ≤ 4 * lam * ((4 * lam)⁻¹ * F ^ 2) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have he : 4 * lam * ((4 * lam)⁻¹ * F ^ 2) = F ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [he] at hh
  apply (le_div_iff₀ (Real.sqrt_pos.2 hp)).2
  rw [← Real.sqrt_sq hF]
  apply (Real.le_sqrt (by positivity) (sq_nonneg F)).2
  rw [mul_pow, Real.sq_sqrt hp.le]
  convert hh using 1
  ring

private theorem gradient_denominator (nu mu lam : ℝ)
    (hmu : 0 < mu) (hlam : 0 < lam) :
    Real.sqrt (4 * lam * mu) * Real.sqrt (4 * lam * nu) =
      4 * lam * Real.sqrt (nu * mu) := by
  rw [← Real.sqrt_mul (show 0 ≤ 4 * lam * mu by positivity)]
  have he : 4 * lam * mu * (4 * lam * nu) = (4 * lam) ^ 2 * (nu * mu) := by ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private theorem killedResolvent_eq_linear
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) {nu lam A : ℝ} (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hEll : IsEllipticFieldOn nu A (openCube z r)
      (fun x => nu • (1 : Mat d) + anchoredStream hgamma j x))
    (f : ScalarL2 (openCube z r)) :
    killedResolvent hgamma j z r hnu hlam f =
      killedResolventLinear (killed_openCube_domain z r) hnu hlam hEll f := by
  apply (killedResolventLinear_weak_iff (killed_openCube_domain z r) hnu hlam hEll f _).1
  exact (killedResolvent_weak_iff hgamma j z r hnu hlam f _).2 rfl

/-- The sample resolvent is linear and contracts scaled by the reciprocal discount. -/
theorem killedResolvent_sub_norm_le
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) {nu lam : ℝ} (hnu : 0 < nu) (hlam : 0 < lam)
    (f g : ScalarL2 (openCube z r)) :
    ‖toL2 (killedResolvent hgamma j z r hnu hlam.le f) -
      toL2 (killedResolvent hgamma j z r hnu hlam.le g)‖ ≤ lam⁻¹ * ‖f - g‖ := by
  let hQ := killed_openCube_domain z r
  have hk := killed_anchoredStream_skew hgamma j
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hQ hnu hk
    (killed_anchoredStream_continuous hgamma j).continuousOn
  rw [killedResolvent_eq_linear hgamma j z r hnu hlam.le hEll f,
    killedResolvent_eq_linear hgamma j z r hnu hlam.le hEll g]
  change ‖killedResolventL2 hQ hnu hlam.le hEll f -
    killedResolventL2 hQ hnu hlam.le hEll g‖ ≤ _
  rw [← map_sub]
  exact (killedResolventL2_energy hQ hnu hlam (Filter.Eventually.of_forall hk) hEll (f - g)).1

/-- The single-resolvent viscosity difference estimate. Applying it to
`killedNegateSample j` gives the reversed sign. -/
theorem killedResolvent_viscosity_difference
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) {nu mu lam : ℝ} (hnu : 0 < nu) (hmu : 0 < mu) (hlam : 0 < lam)
    (f : ScalarL2 (openCube z r)) :
    ‖toL2 (killedResolvent hgamma j z r hnu hlam.le f) -
      toL2 (killedResolvent hgamma j z r hmu hlam.le f)‖ ≤
      |nu - mu| / (4 * lam * Real.sqrt (nu * mu)) * ‖f‖ := by
  let hQ := killed_openCube_domain z r
  have hk := killed_anchoredStream_skew hgamma j
  have hc := (killed_anchoredStream_continuous hgamma j).continuousOn (s := closure (openCube z r))
  have hkT := killed_anchoredStream_skew hgamma (killedNegateSample j)
  simp only [killed_anchoredStream_negate] at hkT
  obtain ⟨_, hN⟩ := killed_exists_viscous_ellipticity hQ hnu hk hc
  obtain ⟨_, hM⟩ := killed_exists_viscous_ellipticity hQ hmu hk hc
  obtain ⟨D, hT⟩ := killed_exists_viscous_ellipticity hQ hmu hkT hc.neg
  have hT' : IsEllipticFieldOn mu D (openCube z r)
      (fun x => mu • (1 : Mat d) - anchoredStream hgamma j x) := by
    simpa only [sub_eq_add_neg] using hT
  rw [killedResolvent_eq_linear hgamma j z r hnu hlam.le hN f,
    killedResolvent_eq_linear hgamma j z r hmu hlam.le hM f]
  let w := killedResolventL2 hQ hnu hlam.le hN f - killedResolventL2 hQ hmu hlam.le hM f
  change ‖w‖ ≤ _
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    positivity
  have hPair := killedResolventL2_twoViscosity hQ hnu hmu hlam.le
    (Filter.Eventually.of_forall hk) hN hM hT' f w
  have hNbound := gradient_norm_le_of_energy hnu hlam (norm_nonneg _) (norm_nonneg f)
    (killedResolventL2_energy hQ hnu hlam (Filter.Eventually.of_forall hk) hN f).2
  have hTbound := gradient_norm_le_of_energy hmu hlam (norm_nonneg _) (norm_nonneg w)
    (killedResolventL2_energy hQ hmu hlam (Filter.Eventually.of_forall hkT) hT w).2
  have h : ‖w‖ ^ 2 ≤ |nu - mu| *
      ((‖w‖ / Real.sqrt (4 * lam * mu)) * (‖f‖ / Real.sqrt (4 * lam * nu))) := by
    calc
      ‖w‖ ^ 2 = |inner ℝ w w| := by rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
      _ ≤ _ := by
        change inner ℝ w w = _ at hPair
        rw [hPair, abs_mul, abs_neg]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hTbound hNbound
          (norm_nonneg _) (by positivity))
  rw [div_mul_div_comm, gradient_denominator nu mu lam hmu hlam] at h
  apply le_of_mul_le_mul_right _ (norm_pos_iff.2 hw)
  convert h using 1 <;> ring

/-- A common positive viscosity floor also bounds the geometric mean from below. -/
theorem killed_viscosity_floor_le_sqrt {a nu mu : ℝ} (ha : 0 ≤ a)
    (hnu : a ≤ nu) (hmu : a ≤ mu) : a ≤ Real.sqrt (nu * mu) :=
  Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_mul hnu hmu ha (ha.trans hnu))

/-- The single resolvent is Lipschitz in L² on every positive viscosity interval
bounded below by `a`. -/
theorem killedResolvent_viscosity_lipschitz
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) {a nu mu lam : ℝ} (ha : 0 < a) (hnu : a ≤ nu) (hmu : a ≤ mu)
    (hlam : 0 < lam) (f : ScalarL2 (openCube z r)) :
    ‖toL2 (killedResolvent hgamma j z r (ha.trans_le hnu) hlam.le f) -
      toL2 (killedResolvent hgamma j z r (ha.trans_le hmu) hlam.le f)‖ ≤
      |nu - mu| / (4 * lam * a) * ‖f‖ := by
  apply (killedResolvent_viscosity_difference hgamma j z r
    (ha.trans_le hnu) (ha.trans_le hmu) hlam f).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (killed_viscosity_floor_le_sqrt ha.le hnu hmu)
    (by positivity)

end SpontaneousStochasticity.Resolvent
