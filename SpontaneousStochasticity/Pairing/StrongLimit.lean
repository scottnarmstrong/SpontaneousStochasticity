module

public import SpontaneousStochasticity.Pairing.InteriorEnergy
public import SpontaneousStochasticity.Pairing.WeakEquationLimit
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationCauchy

/-! # Strong inner-gradient convergence for the pairing -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Filter
open scoped ENNReal Topology

variable {d : ℕ}

private theorem pairing_scalarL2_sub {U : Set (Vec d)} (u v : H1Function U) :
    (u - v).toScalarL2 = u.toScalarL2 - v.toScalarL2 := by
  apply Lp.ext
  filter_upwards [(u - v).coeFn_toScalarL2, u.coeFn_toScalarL2, v.coeFn_toScalarL2,
    Lp.coeFn_sub u.toScalarL2 v.toScalarL2] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.sub_apply, h₂, h₃, H1Function.sub_toFun]

/-- At fixed positive viscosity, convergence of the potential in L² and of
the load in L² implies strong interior gradient convergence when the skew
coefficients converge uniformly. -/
theorem tendsto_pairing_inner_gradient (r : ℤ) (z : Vec d) {ν B : ℝ}
    (hν : 0 < ν) (hB₀ : 0 ≤ B) :
    let U := openCube z ((3 : ℝ) ^ (r + 1))
    let Q := openCube z ((3 : ℝ) ^ r)
    ∀ (k : ℕ → CoeffField d) (K : CoeffField d)
      (u : ℕ → H1Function U) (v : H1Function U)
      (F : ℕ → Vec d → Vec d) (G : Vec d → Vec d)
      (hF : ∀ n, MemVectorL2 U (F n)) (hG : MemVectorL2 U G)
      (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) →
      (∀ n, ∀ᵐ x ∂volume.restrict U, matTranspose (k n x) = -k n x) →
      (∀ n, AEStronglyMeasurable (fun x => ν • (1 : Mat d) + k n x) (volume.restrict U)) →
      AEStronglyMeasurable (fun x => ν • (1 : Mat d) + K x) (volume.restrict U) →
      (∀ n, ∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (ν • (1 : Mat d) + k n x)‖ ≤ B) →
      (∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (ν • (1 : Mat d) + K x)‖ ≤ B) →
      (∀ n, ∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (k n x - K x)‖ ≤ δ n) →
      (∀ n, IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + k n x) U (u n) (F n)) →
      IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + K x) U v G →
      Tendsto (fun n => (u n).toScalarL2) atTop (𝓝 v.toScalarL2) →
      Tendsto (fun n => toHilbertVectorL2OfVecField (hF n)) atTop
        (𝓝 (toHilbertVectorL2OfVecField hG)) →
      let hQ := (Trace.trace_openCube_domain z ((3 : ℝ) ^ r)).isOpen
      Tendsto (fun n => ((u n).restrict hQ (localPairing_inner_subset_outer r z)).gradToHilbertVectorL2)
        atTop (𝓝 ((v.restrict hQ (localPairing_inner_subset_outer r z)).gradToHilbertVectorL2 :
          HilbertVectorL2 Q)) := by
  intro U Q k K u v F G hF hG δ hδ hk ha hA hB hAB hδB hu hv hval hload hQ
  let a := fun n x => ν • (1 : Mat d) + k n x
  let A := fun x => ν • (1 : Mat d) + K x
  have hdiff (n : ℕ) (x : Vec d) : a n x - A x = k n x - K x := add_sub_add_left_eq_sub ..
  have hδa (n : ℕ) :
      ∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (a n x - A x)‖ ≤ δ n := by
    simpa only [hdiff] using hδB n
  let E := fun n x => matVecMul (a n x - A x) (v.grad x)
  have hE (n : ℕ) : MemVectorL2 U (E n) :=
    memVectorL2_pairing_flux ((ha n).sub hA) (hδa n) v.grad_memVectorL2
  let D := fun n x => F n x - G x + E n x
  have hD (n : ℕ) : MemVectorL2 U (D n) := ((hF n).sub hG).add (hE n)
  have hd (n : ℕ) : IsDivFormWeakSolutionOn (a n) U (u n - v) (D n) :=
    pairing_difference_equation (hu n) hv (hF n) hG
      (memVectorL2_pairing_flux (ha n) (hB n) (u n).grad_memVectorL2)
      (memVectorL2_pairing_flux (ha n) (hB n) v.grad_memVectorL2)
      (memVectorL2_pairing_flux hA hAB v.grad_memVectorL2)
  have hDb (n : ℕ) : ‖toHilbertVectorL2OfVecField (hD n)‖ ≤
      ‖toHilbertVectorL2OfVecField (hF n) - toHilbertVectorL2OfVecField hG‖ +
        δ n * ‖v.gradToHilbertVectorL2‖ := by
    rw [show toHilbertVectorL2OfVecField (hD n) =
      toHilbertVectorL2OfVecField ((hF n).sub hG) + toHilbertVectorL2OfVecField (hE n) from
        toHilbertVectorL2OfVecField_add ((hF n).sub hG) (hE n),
      toHilbertVectorL2OfVecField_sub (hF n) hG]
    exact (norm_add_le _ _).trans (add_le_add_right
      (norm_pairing_flux_le (hδa n) v.grad_memVectorL2 (hE n)) _)
  have hDt : Tendsto (fun n => ‖toHilbertVectorL2OfVecField (hD n)‖) atTop (𝓝 0) := by
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hload).add
      (hδ.mul tendsto_const_nhds : Tendsto (fun n => δ n * ‖v.gradToHilbertVectorL2‖) atTop
        (𝓝 (0 * ‖v.gradToHilbertVectorL2‖)))
    rw [zero_mul, add_zero] at ht
    exact squeeze_zero (fun _ => norm_nonneg _) hDb ht
  have hvt : Tendsto (fun n => ‖(u n - v).toScalarL2‖) atTop (𝓝 0) := by
    simpa only [pairing_scalarL2_sub] using tendsto_iff_norm_sub_tendsto_zero.mp hval
  obtain ⟨C, _, hI⟩ := exists_pairing_interiorCaccioppoli r z hν hB₀
  let res (p : H1Function U) := p.restrict hQ (localPairing_inner_subset_outer r z)
  have hsub (n : ℕ) :
      (res (u n - v)).gradToHilbertVectorL2 =
        (res (u n)).gradToHilbertVectorL2 - (res v).gradToHilbertVectorL2 := by
    have he := DivergenceFormProcess.Form.gradToHilbertVectorL2_sub (res (u n)) (res v)
    rw [← he]
    apply Lp.ext
    filter_upwards [(res (u n - v)).coeFn_gradToHilbertVectorL2,
      (res (u n) - res v).coeFn_gradToHilbertVectorL2] with x hx hy
    rw [hx, hy, hilbertifyVecField, hilbertifyVecField, H1Function.sub_grad]
    change HilbertVec.ofVec ((u n - v).grad x) = HilbertVec.ofVec ((u n).grad x - v.grad x)
    rw [H1Function.sub_grad]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn := (hvt.add hDt).const_mul C
  simp only [add_zero, mul_zero] at hn
  refine squeeze_zero (g := fun n => C * (‖(u n - v).toScalarL2‖ +
    ‖toHilbertVectorL2OfVecField (hD n)‖)) (fun _ => norm_nonneg _) (fun n => ?_) hn
  rw [← hsub]
  exact hI (hk n) (ha n) (hB n) (hD n) (hd n)

end SpontaneousStochasticity.Pairing
