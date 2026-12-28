module

public import SpontaneousStochasticity.Pairing.ObjectiveBound
public import SpontaneousStochasticity.Pairing.Characterization
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationCauchy
import Homogenization.Sobolev.H1.BasicLemmas

/-! # Continuity of the weighted pairing under strong gradient convergence -/

public section

namespace SpontaneousStochasticity.Pairing

open Homogenization MeasureTheory Filter Set
open scoped ENNReal Topology

variable {d : ℕ} {Q U : Set (Vec d)}

private theorem pairing_tendsto_weighted_integral (hQ : MeasurableSet Q)
    {φ : Vec d → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, |φ x| ≤ B)
    (u v : ℕ → H1Function Q) (p q : H1Function Q)
    (hu : Tendsto (fun n => (u n).gradToHilbertVectorL2) atTop (𝓝 p.gradToHilbertVectorL2))
    (hv : Tendsto (fun n => (v n).gradToHilbertVectorL2) atTop (𝓝 q.gradToHilbertVectorL2)) :
    Tendsto (fun n => ∫ x in Q, φ x * vecDot ((u n).grad x) ((v n).grad x)) atTop
      (𝓝 (∫ x in Q, φ x * vecDot (p.grad x) (q.grad x))) := by
  let I := fun (a b : H1Function Q) => ∫ x in Q, φ x * vecDot (a.grad x) (b.grad x)
  have hI (a b : H1Function Q) :
      Integrable (fun x => φ x * vecDot (a.grad x) (b.grad x)) (volume.restrict Q) :=
    (integrableOn_vecDot_of_memVectorL2 a.grad_memVectorL2 b.grad_memVectorL2).bdd_mul
      hφ.aestronglyMeasurable (Eventually.of_forall fun x => (Real.norm_eq_abs (φ x)).symm ▸ hb x)
  have he (n : ℕ) : I (u n) (v n) - I p q = I (u n - p) (v n) + I p (v n - q) := by
    dsimp only [I]
    rw [← integral_sub (hI (u n) (v n)) (hI p q),
      ← integral_add (hI (u n - p) (v n)) (hI p (v n - q))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change φ x * vecDot ((u n).grad x) ((v n).grad x) - φ x * vecDot (p.grad x) (q.grad x) =
        φ x * vecDot ((u n - p).grad x) ((v n).grad x) + φ x * vecDot (p.grad x) ((v n - q).grad x)
      simp only [H1Function.sub_grad, Pi.sub_apply, vecDot, sub_mul, mul_sub, Finset.sum_sub_distrib]
      ring
  have hh (a b : H1Function Q) :
      |I a b| ≤ B * ‖a.gradToHilbertVectorL2‖ * ‖b.gradToHilbertVectorL2‖ :=
    abs_setIntegral_pairing_grad_le hQ Subset.rfl a b hφ hB (fun x _ => hb x)
  have hsu := tendsto_iff_norm_sub_tendsto_zero.mp hu
  have hsv := tendsto_iff_norm_sub_tendsto_zero.mp hv
  have hprod₁ := (hsu.const_mul B).mul hv.norm
  have hprod₂ := hsv.const_mul (B * ‖p.gradToHilbertVectorL2‖)
  have hlim := hprod₁.add hprod₂
  rw [mul_zero, zero_mul, mul_zero, add_zero] at hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (g := fun n =>
    B * ‖(u n).gradToHilbertVectorL2 - p.gradToHilbertVectorL2‖ * ‖(v n).gradToHilbertVectorL2‖ +
      B * ‖p.gradToHilbertVectorL2‖ * ‖(v n).gradToHilbertVectorL2 - q.gradToHilbertVectorL2‖)
    (fun _ => norm_nonneg _) (fun n => ?_) hlim
  change ‖I (u n) (v n) - I p q‖ ≤ _
  rw [Real.norm_eq_abs, he n, ← DivergenceFormProcess.Form.gradToHilbertVectorL2_sub,
    ← DivergenceFormProcess.Form.gradToHilbertVectorL2_sub]
  exact (abs_add_le ..).trans (add_le_add (hh (u n - p) (v n)) (hh p (v n - q)))

/-- Inner L² convergence of the two gradients suffices to pass to the fixed
test objective. -/
theorem tendsto_localPairingObjective_of_inner_grad
    (hQ : IsOpen Q) (hQU : Q ⊆ U) (ν s : ℝ)
    (r : ℤ) (φ : localPairingTests r Q)
    (u v : ℕ → H1Function U) (p q : H1Function U)
    (hu : Tendsto (fun n => ((u n).restrict hQ hQU).gradToHilbertVectorL2) atTop
      (𝓝 ((p.restrict hQ hQU).gradToHilbertVectorL2)))
    (hv : Tendsto (fun n => ((v n).restrict hQ hQU).gradToHilbertVectorL2) atTop
      (𝓝 ((q.restrict hQ hQU).gradToHilbertVectorL2))) :
    Tendsto (fun n => localPairingObjective ν s Q φ.1 (u n) (v n)) atTop
      (𝓝 (localPairingObjective ν s Q φ.1 p q)) := by
  obtain ⟨ψ, hp, he⟩ := φ.2
  have hb (x : Vec d) : |ψ x| ≤ 1 := by
    have h₀ : (⨆ y : Vec d, ENNReal.ofReal |ψ y|) ≤ 1 :=
      (le_add_right (le_refl (_ : ℝ≥0∞))).trans hp.2.2.2
    have hx := (le_iSup (fun y : Vec d => ENNReal.ofReal |ψ y|) x).trans h₀
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hx
  have ht := pairing_tendsto_weighted_integral hQ.measurableSet hp.1.continuous zero_le_one hb
    (fun n => (u n).restrict hQ hQU) (fun n => (v n).restrict hQ hQU)
    (p.restrict hQ hQU) (q.restrict hQ hQU) hu hv
  have hc : Continuous (fun t : ℝ => ENNReal.ofReal ((ν / s) * |(volume Q).toReal⁻¹ * t|)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul continuous_id).abs)
  simp_rw [localPairingObjective_eq_of_test_eqOn hQ.measurableSet ν s φ.1 ψ he]
  exact (hc.tendsto _).comp ht

end SpontaneousStochasticity.Pairing
