module

public import SpontaneousStochasticity.Pairing.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.PotentialSolenoidalL2
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Order.IsLUB

/-! # Countable tests for the local supremum -/

public section

namespace SpontaneousStochasticity.Pairing

open Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {Q U : Set (Vec d)}

private theorem measurable_pairingTestExtension (φ : C(closure Q, ℝ)) :
    Measurable (pairingTestExtension φ) := by
  classical
  have hc : ContinuousOn (pairingTestExtension φ) (closure Q) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (closure Q).domRestrict (pairingTestExtension φ) = φ := by
      funext x
      change pairingTestExtension φ x.1 = φ x
      rw [pairingTestExtension, dite_eq_left x.2]
    rw [h]
    exact φ.continuous
  have hm := hc.measurable_piecewise
    (continuousOn_const : ContinuousOn (fun _ : Vec d => (0 : ℝ)) (closure Q)ᶜ)
    isClosed_closure.measurableSet
  convert hm using 1
  funext x
  by_cases hx : x ∈ closure Q <;> simp [hx, pairingTestExtension]

private theorem pairingTestExtension_norm_le [CompactSpace (closure Q)]
    (φ : C(closure Q, ℝ)) (x : Vec d) : ‖pairingTestExtension φ x‖ ≤ ‖φ‖ := by
  classical
  by_cases hx : x ∈ closure Q
  · rw [pairingTestExtension, dite_eq_left hx]
    exact φ.norm_coe_le_norm ⟨x, hx⟩
  · simp [pairingTestExtension, hx]

private theorem continuous_integral_pairingTestExtension [CompactSpace (closure Q)]
    {g : Vec d → ℝ} (hg : Integrable g (volume.restrict Q)) :
    Continuous (fun φ : C(closure Q, ℝ) => ∫ x in Q, pairingTestExtension φ x * g x) := by
  let L : C(closure Q, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ x in Q, pairingTestExtension φ x * g x
      map_add' := by
        intro φ ψ
        have h (f : C(closure Q, ℝ)) :=
          hg.bdd_mul (measurable_pairingTestExtension f).aestronglyMeasurable
            (Filter.Eventually.of_forall (pairingTestExtension_norm_le f))
        rw [← integral_add (h φ) (h ψ)]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          by_cases hx : x ∈ closure Q <;> simp [pairingTestExtension, hx, add_mul]
      map_smul' := by
        intro a φ
        change (∫ x in Q, pairingTestExtension (a • φ) x * g x) =
          a * ∫ x in Q, pairingTestExtension φ x * g x
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          by_cases hx : x ∈ closure Q <;> simp [pairingTestExtension, hx, mul_assoc] }
  have hb (φ : C(closure Q, ℝ)) : ‖L φ‖ ≤ (∫ x in Q, ‖g x‖) * ‖φ‖ := by
    change ‖∫ x in Q, pairingTestExtension φ x * g x‖ ≤ _
    rw [mul_comm, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ (hg.norm.const_mul _) ?_)
    · exact (hg.bdd_mul (measurable_pairingTestExtension φ).aestronglyMeasurable
        (Filter.Eventually.of_forall (pairingTestExtension_norm_le φ))).norm
    · exact Filter.Eventually.of_forall fun x => by
        change ‖pairingTestExtension φ x * g x‖ ≤ ‖φ‖ * ‖g x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (pairingTestExtension_norm_le φ x) (norm_nonneg _)
  exact (L.mkContinuous _ hb).continuous

/-- For fixed gradients the pairing objective is continuous in the uniform test topology. -/
theorem continuous_localPairingObjective [CompactSpace (closure Q)] (hQU : Q ⊆ U)
    (ν s : ℝ) (u v : H1Function U) :
    Continuous (fun φ : C(closure Q, ℝ) => localPairingObjective ν s Q φ u v) := by
  have hi : Integrable (fun x => vecDot (u.grad x) (v.grad x)) (volume.restrict Q) :=
    (integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 v.grad_memVectorL2).mono_set hQU
  have hc := continuous_integral_pairingTestExtension hi
  exact ENNReal.continuous_ofReal.comp
    (continuous_const.mul (continuous_abs.comp (continuous_const.mul hc)))

private theorem pairing_inner_subset_outer (r : ℤ) (z : Vec d) :
    openCube z ((3 : ℝ) ^ r) ⊆ openCube z ((3 : ℝ) ^ (r + 1)) := by
  rw [Classical.openCube_eq_supBall z (by positivity),
    Classical.openCube_eq_supBall z (by positivity)]
  exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))

/-- The same countable dense subset of the test class computes the score for
every continuous skew coefficient. -/
theorem exists_countable_localPairingTests (r : ℤ) (β ν s : ℝ) (z : Vec d) :
    ∃ D : Set (localPairingTests r (openCube z ((3 : ℝ) ^ r))), D.Countable ∧ Dense D ∧
      ∀ k, localPairingScore r β ν s z k =
        ⨆ φ : D, localPairingFixedTest r β ν s z k φ.1.1 := by
  let Q := openCube z ((3 : ℝ) ^ r)
  have hc : IsCompact (closure Q) := by
    rw [Classical.closure_openCube_eq_supClosedBall z (by positivity)]
    exact isCompact_closedBall _ _
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp hc
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (localPairingTests r Q)
  refine ⟨D, hDc, hD, fun k => ?_⟩
  apply le_antisymm
  · refine iSup_le fun φ => iSup_le fun u => iSup_le fun v => ?_
    let f : localPairingTests r Q → ℝ≥0∞ :=
      fun ψ => localPairingObjective ν s Q ψ.1 u.1.1 v.1.1
    have hf : Continuous f :=
      (continuous_localPairingObjective (pairing_inner_subset_outer r z) ν s u.1.1
        v.1.1).comp continuous_subtype_val
    have he := hD.ciSup hf (OrderTop.bddAbove _)
    change f φ ≤ _
    refine (le_iSup f φ).trans ?_
    rw [← he]
    exact iSup_le fun ψ => le_iSup_of_le ψ (le_iSup_of_le u (le_iSup_of_le v le_rfl))
  · exact iSup_le fun φ => le_iSup_of_le φ.1 le_rfl

/-- Borel measurability reduces to upper semicontinuity of the fixed-test scores. -/
theorem measurable_localPairingScore_of_upperSemicontinuous_fixedTest
    (r : ℤ) (β ν s : ℝ) (z : Vec d)
    (h : ∀ φ : localPairingTests r (openCube z ((3 : ℝ) ^ r)),
      UpperSemicontinuous (fun k => localPairingFixedTest r β ν s z k φ.1)) :
    Measurable (localPairingScore r β ν s z) := by
  obtain ⟨D, hDc, _, hD⟩ := exists_countable_localPairingTests r β ν s z
  let : Countable D := hDc.to_subtype
  rw [funext hD]
  exact Measurable.iSup fun φ => (h φ.1).measurable

end SpontaneousStochasticity.Pairing
