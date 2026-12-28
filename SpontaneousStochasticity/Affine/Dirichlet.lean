module

public import SpontaneousStochasticity.Resolvent.Killed.Variational
public import Algsuperdiff.Section4.Support.Dirichlet
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderFreezing
import Homogenization.CoarseGraining.ThetaEllipticity

/-!
# Affine boundary values and harmonic replacement

The lifts use the zero-discount Dirichlet solver with the flux of the
prescribed boundary datum as load.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form ZeroTraceSobolev

variable {d : ℕ} [NeZero d] {Q : Set (Vec d)}
  {a : CoeffField d} {nu upper : ℝ}

private theorem lift_flux_equation (hQ : IsOpenBoundedConvexDomain Q) (hnu : 0 < nu)
    (ha : IsEllipticFieldOn nu upper Q a) (h : H1Function Q) :
    ∃ w : H10Function Q,
      ofH10Function w = Resolvent.killedLoadSolution hQ hnu (le_refl 0) ha
        (0, toHilbertVectorL2OfVecField
          (memVectorL2_matVecMul_of_isEllipticFieldOn ha h.grad_memVectorL2)) ∧
      IsDivFormWeakSolutionOn a Q (h + w.toH1Function) 0 := by
  let G := fun x => matVecMul (a x) (h.grad x)
  have hG : MemVectorL2 Q G :=
    memVectorL2_matVecMul_of_isEllipticFieldOn ha h.grad_memVectorL2
  obtain ⟨w, hw⟩ := Resolvent.killed_exists_h10_lift hQ
    (Resolvent.killedLoadSolution hQ hnu (le_refl 0) ha (0, toHilbertVectorL2OfVecField hG))
  refine ⟨w, hw, fun v => ?_⟩
  have hwv := (Resolvent.killedLoadSolution_spec hQ hnu (le_refl 0) ha 0
    (toHilbertVectorL2OfVecField hG) (ofH10Function w)).2 hw (ofH10Function v)
  rw [zero_mul, zero_add, inner_zero_left, zero_sub,
    Resolvent.killed_coefficientPairing_lifts, gradient_ofH10Function] at hwv
  change _ = -inner ℝ (toHilbertVectorL2OfVecField hG)
    (toHilbertVectorL2OfVecField v.toH1Function.grad_memVectorL2) at hwv
  rw [inner_toHilbertVectorL2OfVecField_eq_integral] at hwv
  have hW := memVectorL2_matVecMul_of_isEllipticFieldOn ha
    w.toH1Function.grad_memVectorL2
  simp only [H1Function.add_grad, matVecMul_add, vecDot_add_left, Pi.zero_apply,
    vecDot_zero_left, integral_zero, neg_zero]
  rw [integral_add (integrableOn_vecDot_of_memVectorL2 hG v.toH1Function.grad_memVectorL2)
    (integrableOn_vecDot_of_memVectorL2 hW v.toH1Function.grad_memVectorL2), hwv, add_neg_cancel]

/-- The affine-trace solution is the affine datum plus the killed solution with
zero discount and divergence load `a e`. The latter is specified in the
zero-trace Sobolev space. -/
theorem exists_affine_dirichlet_lift {z : Vec d} {r : ℝ} (hnu : 0 < nu)
    (ha : IsEllipticFieldOn nu upper (openCube z r) a) (e : Vec d) :
    let Q := openCube z r
    let hQ := Resolvent.killed_openCube_domain z r
    letI : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
    let h : H1Function Q := H1Function.affineOnIsSobolevRegularDomain
      hQ.isSobolevRegularDomain e
    ∃ w : H10Function Q,
      ofH10Function w = Resolvent.killedLoadSolution hQ hnu (le_refl 0) ha
        (0, toHilbertVectorL2OfVecField
          (memVectorL2_matVecMul_of_isEllipticFieldOn ha h.grad_memVectorL2)) ∧
      HasZeroTraceDifferenceOn Q (h + w.toH1Function) h ∧
      IsDivFormWeakSolutionOn a Q (h + w.toH1Function) 0 := by
  dsimp only
  let : IsFiniteMeasure (volumeMeasureOn (openCube z r)) :=
    (Resolvent.killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  obtain ⟨w, hw, hu⟩ := lift_flux_equation (Resolvent.killed_openCube_domain z r) hnu ha
    (H1Function.affineOnIsSobolevRegularDomain
      (Resolvent.killed_openCube_domain z r).isSobolevRegularDomain e)
  exact ⟨w, hw, ⟨w, fun _ => rfl, fun _ => rfl⟩, hu⟩

/-- Laplace replacement on the interior cube, with the original trace. -/
theorem exists_inner_harmonic_replacement (z : Vec d) (j : ℤ)
    (u : H1Function (openCube z ((3 : ℝ) ^ (j - 1)))) :
    let Q := openCube z ((3 : ℝ) ^ (j - 1))
    ∃ v : H1Function Q, HasZeroTraceDifferenceOn Q v u ∧ IsWeaklyHarmonicOn Q v := by
  let Q := openCube z ((3 : ℝ) ^ (j - 1))
  have hQ := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (j - 1))
  have hI : IsEllipticFieldOn 1 1 Q (fun _ => (1 : Mat d)) :=
    Algsuperdiff.Section4.Provider.Schauder.isEllipticFieldOn_one hQ.isOpen.measurableSet
  obtain ⟨w, _, hv⟩ := lift_flux_equation hQ zero_lt_one hI u
  refine ⟨u + w.toH1Function, ⟨w, fun _ => rfl, fun _ => rfl⟩, fun φ => ?_⟩
  simpa only [matVecMul_one, Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hv φ

end SpontaneousStochasticity.Affine
