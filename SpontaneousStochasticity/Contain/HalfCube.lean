module

public import SpontaneousStochasticity.Contain.Layers
import SpontaneousStochasticity.Contain.LayerIteration
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Trace.Density

/-! # The discounted mass bound on the half-size cube -/

public section

namespace SpontaneousStochasticity.Contain

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set
open DivergenceFormProcess.Form
open scoped ENNReal

/-- Iterate the layer loss for the exact number of layers in §7. -/
theorem containment_half_cube_mass {d : ℕ} (z : Vec d) {r nu lam A : ℝ}
    (hr : 0 < r) (hnu : 0 < nu) (hlam : 0 < lam) (hA : 0 < A)
    {a : CoeffField d} {u : H1Function (openCube z r)}
    (hu : IsScalarForcedWeakSolution a (openCube z r) (fun x => -(lam * u.toFun x)) u)
    (hu01 : ∀ᵐ x ∂volume.restrict (openCube z r), 0 ≤ u.toFun x ∧ u.toFun x ≤ 1)
    (ha : ∀ x ∈ openCube z r, matrixOperatorNorm (a x) ≤ A)
    (hquad : ∀ x ∈ openCube z r, ∀ p,
      vecDot (matVecMul (a x) p) p = nu * vecNormSq p) :
    let N := ⌊r * Real.sqrt (nu * lam) / (8 * A)⌋₊
    (∫ x in openCube z (r / 2), u.toFun x ^ 2) ≤ (5 : ℝ)⁻¹ ^ N * r ^ d := by
  intro N
  let E (s : ℝ) := ∫ x in openCube z s, u.toFun x ^ 2
  have hsub {s t : ℝ} (hst : s ≤ t) : openCube z s ⊆ openCube z t := by
    intro x hx
    rw [openCube, Set.mem_pi] at hx ⊢
    intro i hi
    obtain ⟨hl, hu⟩ := hx i hi
    exact ⟨by linarith, by linarith⟩
  have hE : MonotoneOn E (Ioc 0 r) := by
    intro s _ t ht hst
    exact setIntegral_mono_set
      (u.memL2.integrable_sq.mono_measure (Measure.restrict_mono (hsub ht.2) le_rfl))
      (Filter.Eventually.of_forall fun x => sq_nonneg (u.toFun x))
      (Filter.Eventually.of_forall (hsub hst))
  have hEmax : E r ≤ r ^ d := by
    let μ := volume.restrict (openCube z r)
    let hQ := Trace.trace_openCube_domain z r
    let : IsFiniteMeasure μ := hQ.isFiniteMeasure_restrict_volume
    calc
      E r ≤ ∫ x in openCube z r, (1 : ℝ) := by
        apply integral_mono_ae u.memL2.integrable_sq (integrable_const 1)
        filter_upwards [hu01] with x hx
        exact (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (one_pow _)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
          SpontaneousStochasticity.Classical.volume_openCube_side z hr,
          ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hdecay := containment_iterate_layer_loss hr hnu hlam hA hE
    (fun s hs hsr => containment_cube_layer_loss z hs hnu hlam hA hu ha hquad hsr)
  exact hdecay.trans (mul_le_mul_of_nonneg_left hEmax (by positivity))

end SpontaneousStochasticity.Contain
