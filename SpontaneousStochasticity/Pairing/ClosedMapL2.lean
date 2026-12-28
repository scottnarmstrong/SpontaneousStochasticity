module

public import SpontaneousStochasticity.Pairing.Basic
public import Homogenization.Sobolev.L2Ambient
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! # Restriction from uniform convergence to square integrability -/

public section

namespace SpontaneousStochasticity.Pairing

open Homogenization MeasureTheory Filter Set
open scoped ENNReal

variable {d : ℕ} {U : Set (Vec d)}
variable {E : Type*} [NormedAddCommGroup E]

/-- Extend values off the closed domain. The restriction to the open domain
agrees with the given continuous map. -/
@[expose] noncomputable def pairingClosedMapExtension (g : C(closure U, E)) (x : Vec d) : E := by
  classical
  exact if hx : x ∈ closure U then g ⟨x, hx⟩ else 0

/-- The extension is continuous on its closed carrier. -/
theorem continuousOn_pairingClosedMapExtension (g : C(closure U, E)) :
    ContinuousOn (pairingClosedMapExtension g) (closure U) := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (closure U).domRestrict (pairingClosedMapExtension g) = g := by
    funext x
    change pairingClosedMapExtension g x.1 = g x
    rw [pairingClosedMapExtension, dite_eq_left x.2]
  rw [h]
  exact g.continuous

private theorem pairingClosedMapExtension_norm_le [CompactSpace (closure U)]
    (g : C(closure U, E)) (x : Vec d) : ‖pairingClosedMapExtension g x‖ ≤ ‖g‖ := by
  classical
  by_cases hx : x ∈ closure U
  · rw [pairingClosedMapExtension, dite_eq_left hx]
    exact g.norm_coe_le_norm ⟨x, hx⟩
  · simp [pairingClosedMapExtension, hx]

/-- The closed-domain extension has finite L² norm on a domain of finite measure. -/
theorem memLp_pairingClosedMapExtension [CompactSpace (closure U)]
    [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U) (g : C(closure U, E)) :
    MemLp (pairingClosedMapExtension g) 2 (volume.restrict U) :=
  MemLp.of_bound (((continuousOn_pairingClosedMapExtension g).mono subset_closure).aestronglyMeasurable hU)
    ‖g‖ (Eventually.of_forall (pairingClosedMapExtension_norm_le g))

variable [NormedSpace ℝ E]

/-- Uniform convergence of closed-domain functions yields L² convergence on the domain. -/
noncomputable def pairingClosedMapToL2 [CompactSpace (closure U)]
    [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U) :
    C(closure U, E) →L[ℝ] Lp E 2 (volume.restrict U) := by
  classical
  let L : C(closure U, E) →ₗ[ℝ] Lp E 2 (volume.restrict U) :=
    { toFun := fun g => (memLp_pairingClosedMapExtension hU g).toLp (pairingClosedMapExtension g)
      map_add' := by
        intro g h
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_pairingClosedMapExtension hU (g + h)),
          MemLp.coeFn_toLp (memLp_pairingClosedMapExtension hU g),
          MemLp.coeFn_toLp (memLp_pairingClosedMapExtension hU h), ae_restrict_mem hU,
          Lp.coeFn_add ((memLp_pairingClosedMapExtension hU g).toLp _)
            ((memLp_pairingClosedMapExtension hU h).toLp _)] with x he hg hh hx hadd
        rw [he, hadd, Pi.add_apply, hg, hh]
        simp only [pairingClosedMapExtension, dite_eq_left (subset_closure hx), ContinuousMap.add_apply]
      map_smul' := by
        intro c g
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_pairingClosedMapExtension hU (c • g)),
          MemLp.coeFn_toLp (memLp_pairingClosedMapExtension hU g), ae_restrict_mem hU,
          Lp.coeFn_smul c ((memLp_pairingClosedMapExtension hU g).toLp _)] with x he hg hx hsmul
        change _ = (c • (memLp_pairingClosedMapExtension hU g).toLp _) x
        rw [he, hsmul, Pi.smul_apply, hg]
        simp only [pairingClosedMapExtension, dite_eq_left (subset_closure hx), ContinuousMap.smul_apply] }
  let μ := volume.restrict U
  let C := eLpNorm (fun _ : Vec d => (1 : ℝ)) 2 μ
  have hC : C ≠ ⊤ := (memLp_const (μ := μ) (p := 2) (1 : ℝ)).eLpNorm_ne_top
  refine L.mkContinuous C.toReal fun g => ?_
  have hle : eLpNorm (pairingClosedMapExtension g) 2 μ ≤ ENNReal.ofReal ‖g‖ * C := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (memLp_pairingClosedMapExtension hU g).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [norm_one, mul_one] using pairingClosedMapExtension_norm_le g x
  change ‖(memLp_pairingClosedMapExtension hU g).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) hle
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), mul_comm] using h

/-- The bounded restriction map has the expected representative on the domain. -/
theorem coeFn_pairingClosedMapToL2 [CompactSpace (closure U)]
    [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U) (g : C(closure U, E)) :
    pairingClosedMapToL2 hU g =ᵐ[volume.restrict U] pairingClosedMapExtension g := by
  unfold pairingClosedMapToL2
  exact MemLp.coeFn_toLp (memLp_pairingClosedMapExtension hU g)

end SpontaneousStochasticity.Pairing
