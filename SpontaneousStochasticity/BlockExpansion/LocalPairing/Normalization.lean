module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
import SpontaneousStochasticity.Pairing.HolderBounds
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Blocks.CutoffMoments
import Algsuperdiff.Section5.Support.FieldSolutionMap

/-! # Oscillation and load control for normalized forward and adjoint solutions -/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalPairing

open Homogenization MeasureTheory Pairing Perturb Set
open scoped ENNReal

variable {d : ℕ} {r : ℤ} {z : Vec d} {β s : ℝ}

/-- The pairing cubes are Borel sets. -/
theorem measurable_cube (z : Vec d) (r : ℤ) : MeasurableSet (cube z r) :=
  MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioo

private theorem scale_bound (hd : 2 ≤ d) (r : ℤ) (hβ₀ : 0 ≤ β) :
    ((3 : ℝ) ^ (-β * (r : ℝ)))⁻¹ * ((d : ℝ) * 3 ^ (r + 1)) ^ (1 - β) ≤
      (3 * d : ℝ) * 3 ^ r := by
  have hd' : 1 ≤ (3 * d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h : (3 * d : ℝ) ^ (1 - β) ≤ 3 * d :=
    Real.rpow_le_self_of_one_le hd' (by linarith)
  rw [show (d : ℝ) * 3 ^ (r + 1) = (3 * d : ℝ) * 3 ^ r by
        rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]; ring,
    Real.mul_rpow (by positivity) (by positivity), mul_left_comm]
  have he : ((3 : ℝ) ^ (-β * (r : ℝ)))⁻¹ * ((3 : ℝ) ^ r) ^ (1 - β) = 3 ^ r := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      show -(-β * (r : ℝ)) + (r : ℝ) * (1 - β) = r by ring]
  rw [he]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private theorem centered_bound {U : Set (Vec d)} (hU : MeasurableSet U)
    (hvol : 0 < (volume U).toReal) (u : H1Function U) {B : ℝ}
    (hb : ∀ x ∈ U, ∀ y ∈ U, ‖u.toFun x - u.toFun y‖ ≤ B) :
    spatialL2 U (fun x => u.toFun x - volumeAverage U u.toFun) ≤ ENNReal.ofReal B := by
  have hv := ENNReal.toReal_pos_iff.mp hvol
  let : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hv.2⟩
  have hu : MemLp u.toFun 2 (volume.restrict U) := u.memL2
  have hm := (hu.aestronglyMeasurable.sub
    (aestronglyMeasurable_const (b := volumeAverage U u.toFun))).smul_measure (volume U)⁻¹
  have ha : ∀ᵐ x ∂volume.restrict U, ‖u.toFun x - volumeAverage U u.toFun‖ ≤ B := by
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Real.norm_eq_abs]
    apply perturb_sub_average_le hU hv.2.ne hvol (hu.integrable (by norm_num))
    simpa only [Real.norm_eq_abs] using hb x hx
  have h := eLpNorm_le_of_ae_bound (p := 2) hm (Measure.ae_smul_measure ha _)
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hv.1.ne' hv.2.ne, ENNReal.one_rpow, one_mul] at h
  exact h

/-- At scale r the normalized pair contributes at most 3d from the centered
potential and at most one from the load, uniformly in the Hölder exponent. -/
theorem normalized_data (hd : 2 ≤ d) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1) (hs : 0 < s)
    {ν : ℝ} {k : PairingSkewField (cube z (r + 1))} {u : H1Function (cube z (r + 1))}
    {F : Vec d → Vec d} (hu : IsLocalPairingSolution r β ν s k u F) :
    pairingHolderSeminormOn (closure (cube z (r + 1))) (1 - β) (HilbertVec.ofVec ∘ F) < ∞ ∧
    ENNReal.ofReal ((3 : ℝ) ^ (-r)) *
      spatialL2 (cube z (r + 1)) (fun x => u.toFun x - volumeAverage (cube z (r + 1)) u.toFun) +
      loadSize r β s (cube z (r + 1)) F ≤ ENNReal.ofReal (3 * d + 1) := by
  obtain ⟨hf, hF⟩ := localPairingSolution_holderBounds hβ hs hu
  refine ⟨(perturb_holder_le_of_pairs (f := HilbertVec.ofVec ∘ F) hF).trans_lt
    ENNReal.ofReal_lt_top, ?_⟩
  have hv : 0 < (volume (cube z (r + 1))).toReal := by
    rw [cube, Classical.volume_openCube_side z (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hosc := centered_bound (measurable_cube z (r + 1)) hv u
    (B := (3 * d : ℝ) * 3 ^ r) (by
      intro x hx y hy
      refine (hf x (subset_closure hx) y (subset_closure hy)).trans
        (le_trans ?_ (scale_bound hd r hβ₀))
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (euclideanDist_nonneg _ _)
        (perturb_cube_diameter (by positivity) hx hy) (sub_nonneg.mpr hβ)) (by positivity))
  have hl : loadSize r β s (cube z (r + 1)) F ≤ 1 :=
    (le_add_left (le_refl (_ : ℝ≥0∞))).trans hu.2.2.1
  refine (add_le_add (mul_le_mul_right hosc _) hl).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), zpow_neg,
    mul_left_comm, inv_mul_cancel₀ (by positivity : (3 : ℝ) ^ r ≠ 0), mul_one,
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]

/-- On regular samples the local equation agrees with the physical cutoff
equation throughout the outer cube, for either orientation. -/
theorem physical_equation {γ : ℝ} (hγ : 0 < γ) (ω : OmegaReg d γ)
    (ν : Set.Ioi (0 : ℝ)) (adj : Bool) {u : H1Function (cube z (r + 1))}
    {F : Vec d → Vec d}
    (hu : IsLocalPairingSolution r β ν s
      (if adj then pairingAdjoint (pairingLocalCutoffField r z ω.1)
       else pairingLocalCutoffField r z ω.1) u F) :
    Algsuperdiff.Section4.Support.IsDivFormWeakSolutionOn (coeff ν r adj ω.1) (cube z (r + 1)) u F := by
  refine Algsuperdiff.Section5.Support.isDivFormWeakSolutionOn_congr_coeff
    (measurable_cube z (r + 1)) ?_ hu.2.2.2
  intro x hx
  unfold coeff signedSkew
  rw [pairingSkewExtension, dite_eq_left (subset_closure hx),
    Blocks.retainedShellSum_eq_abk_cutoff hγ ω]
  have hk := pairingLocalCutoffField_apply_omegaReg hγ r z ω ⟨x, subset_closure hx⟩
  cases adj <;> simp [pairingAdjoint, hk]

end SpontaneousStochasticity.BlockExpansion.LocalPairing
