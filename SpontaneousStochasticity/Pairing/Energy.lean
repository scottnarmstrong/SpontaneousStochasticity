module

public import SpontaneousStochasticity.Pairing.HolderBounds
public import SpontaneousStochasticity.Pairing.TraceEnergy
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Trace.Density
import Mathlib.Analysis.Matrix.Normed
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderFreezing
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast

/-! # Gradient bounds for the local pairing class -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Homogenization MeasureTheory Filter Set
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {U : Set (Vec d)}

theorem pairingSkewExtension_skew (k : PairingSkewField U) (x : Vec d) :
    matTranspose (pairingSkewExtension k x) = -pairingSkewExtension k x := by
  classical
  by_cases hx : x ∈ closure U
  · simpa only [pairingSkewExtension, dite_eq_left hx] using k.2 ⟨x, hx⟩
  · simp [pairingSkewExtension, hx, matTranspose]

theorem continuousOn_pairingSkewExtension (k : PairingSkewField U) :
    ContinuousOn (pairingSkewExtension k) (closure U) := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (closure U).domRestrict (pairingSkewExtension k) = k.1 := by
    funext x
    change pairingSkewExtension k x.1 = k.1 x
    rw [pairingSkewExtension, dite_eq_left x.2]
  rw [h]
  exact k.1.continuous

private theorem centeredPairingLoad {r : ℤ} {β ν s : ℝ} (hβ : β ≤ 1) (hs : 0 < s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : Vec d),
      let U := openCube z ((3 : ℝ) ^ (r + 1))
      ∀ {k : PairingSkewField U} {u : H1Function U} {F : Vec d → Vec d},
        IsLocalPairingSolution r β ν s k u F →
        ∃ hF : MemVectorL2 U (fun x => F x - F z),
          ‖toHilbertVectorL2OfVecField hF‖ ≤ B ∧
          IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + pairingSkewExtension k x)
            U u (fun x => F x - F z) := by
  let L : ℝ := (3 : ℝ) ^ (r + 1)
  have hL : 0 < L := by positivity
  let D : ℝ := (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (r : ℝ)))⁻¹ *
    ((d : ℝ) * (L / 2)) ^ (1 - β)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let M := ENNReal.ofReal D * ENNReal.ofReal (L ^ d) ^ (1 / 2 : ℝ)
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
  refine ⟨M.toReal, ENNReal.toReal_nonneg, fun z k u F h => ?_⟩
  let U := openCube z L
  have hU := Trace.trace_openCube_domain z L
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  have hz : z ∈ U := by
    change z ∈ openCube z L
    rw [Classical.openCube_eq_supBall z hL]
    exact Metric.mem_ball_self (half_pos hL)
  have hf := (localPairingSolution_holderBounds hβ hs h).2
  have hb (x : Vec d) (hx : x ∈ U) : ‖HilbertVec.ofVec (F x - F z)‖ ≤ D := by
    have hdist : euclideanDist x z ≤ (d : ℝ) * (L / 2) := by
      have hball : x ∈ Metric.ball z (L / 2) :=
        Classical.openCube_eq_supBall z hL ▸ hx
      rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
      exact (HilbertVec.norm_ofVec_le_mul_norm _).trans
        (mul_le_mul_of_nonneg_left (le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hball))
          (Nat.cast_nonneg _))
    exact (hf x (subset_closure hx) z (subset_closure hz)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (euclideanDist_nonneg _ _) hdist (sub_nonneg.mpr hβ)) (by positivity))
  have hmu : ∀ᵐ x ∂volume.restrict U, x ∈ U := ae_restrict_mem hU.isOpen.measurableSet
  have ha : AEStronglyMeasurable F (volume.restrict U) :=
    (h.2.1.mono (subset_closure : U ⊆ closure U)).aestronglyMeasurable hU.isOpen.measurableSet
  have hFc : MemVectorL2 U (fun x => F x - F z) :=
    MemLp.of_bound (ha.sub aestronglyMeasurable_const) D
      (hmu.mono fun x hx => (HilbertVec.norm_le_norm_ofVec _).trans (hb x hx))
  have hF : MemVectorL2 U F := by
    apply (hFc.add (memLp_const (F z))).ae_eq
    exact Eventually.of_forall fun x => sub_add_cancel (F x) (F z)
  refine ⟨hFc, ?_, isDivFormWeakSolutionOn_sub_const hF (F z) h.2.2.2⟩
  have hE := eLpNorm_mono_ae_real (memHilbertVectorL2_hilbertifyVecField hFc).aestronglyMeasurable
    (hmu.mono hb) (p := 2)
  rw [eLpNorm_const' _ (by norm_num) (by norm_num),
    Measure.restrict_apply_univ, Classical.volume_openCube_side z hL] at hE
  have hh : eLpNorm (hilbertifyVecField (fun x => F x - F z)) 2 (volume.restrict U) ≤ M := by
    simpa only [M, Real.enorm_eq_ofReal_abs, abs_of_nonneg hD, ENNReal.toReal_ofNat] using hE
  change ‖(memHilbertVectorL2_hilbertifyVecField hFc).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_mono hM hh

/-- Uniform in the center and in the admissible data, the raw gradient L²
norm is at most a constant times one plus the skew coefficient bound. -/
theorem exists_localPairing_gradient_bound (r : ℤ) {β ν s : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : β < 1 / 2) (hν : 0 < ν) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d),
      let U := openCube z ((3 : ℝ) ^ (r + 1))
      ∀ (k : PairingSkewField U) (B : ℝ), 0 ≤ B →
        (∀ x : closure U, ‖HilbertVec.applyMat (k.1 x)‖ ≤ B) →
        ∀ {u : H1Function U} {F : Vec d → Vec d},
          IsLocalPairingSolution r β ν s k u F →
          ‖u.gradToHilbertVectorL2‖ ≤ C * (1 + B) := by
  obtain ⟨E, hE, hLift⟩ := exists_localPairing_traceLift (ν := ν) r hβ₀ hβ hs
  obtain ⟨G, hG, hLoad⟩ := centeredPairingLoad (r := r) (ν := ν) (by linarith : β ≤ 1) hs
  let b := ‖HilbertVec.applyMat (ν • (1 : Mat d))‖
  let C := E + (G + (b + 1) * E) / ν
  have hb : 0 ≤ b := norm_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun z k B hB hkb u F hu => ?_⟩
  let U := openCube z ((3 : ℝ) ^ (r + 1))
  have hU := Trace.trace_openCube_domain z ((3 : ℝ) ^ (r + 1))
  obtain ⟨v, _, _, hvg, hv⟩ := hLift z hu
  obtain ⟨hF, hFn, hFe⟩ := hLoad z hu
  have ha : AEStronglyMeasurable (fun x => ν • (1 : Mat d) + pairingSkewExtension k x)
      (volume.restrict U) := by
    have hc : ContinuousOn (fun x => ν • (1 : Mat d) + pairingSkewExtension k x) U :=
      continuousOn_const.add ((continuousOn_pairingSkewExtension k).mono subset_closure)
    let T : Mat d → (Fin d → Fin d → ℝ) := fun A i j => A i j
    have hc' : ContinuousOn (fun x => T (ν • (1 : Mat d) + pairingSkewExtension k x)) U := hc
    exact hc'.aestronglyMeasurable hU.isOpen.measurableSet
  have hA : ∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (ν • (1 : Mat d) + pairingSkewExtension k x)‖ ≤ b + B := by
    classical
    filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
    change ‖matrixToHilbertOperator (ν • (1 : Mat d) + pairingSkewExtension k x)‖ ≤ b + B
    rw [map_add, pairingSkewExtension, dite_eq_left (subset_closure hx)]
    exact (norm_add_le _ _).trans (add_le_add_right (hkb ⟨x, subset_closure hx⟩) b)
  have hskew : ∀ᵐ x ∂volume.restrict U,
      matTranspose (pairingSkewExtension k x) = -pairingSkewExtension k x :=
    Eventually.of_forall (pairingSkewExtension_skew k)
  have hg := pairing_gradient_bound_of_lift hν (add_nonneg hb hB) hU.isOpen hskew ha hA hF hFe hv
  calc
    ‖u.gradToHilbertVectorL2‖ ≤ E + (G + (b + B) * E) / ν := by
      exact hg.trans (by gcongr)
    _ ≤ C * (1 + B) := by
      have h₁ : E ≤ E * (1 + B) := by nlinarith only [hE, hB]
      have h₂ : G ≤ G * (1 + B) := by nlinarith only [hG, hB]
      have h₃ : (b + B) * E ≤ (b + 1) * E * (1 + B) := by
        have h₄ : b + B ≤ (b + 1) * (1 + B) := by nlinarith only [hb, hB]
        simpa only [mul_assoc, mul_comm (1 + B) E] using mul_le_mul_of_nonneg_right h₄ hE
      dsimp [C]
      rw [show (E + (G + (b + 1) * E) / ν) * (1 + B) =
        E * (1 + B) + (G * (1 + B) + (b + 1) * E * (1 + B)) / ν by ring]
      exact add_le_add h₁ (div_le_div_of_nonneg_right (add_le_add h₂ h₃) hν.le)

end SpontaneousStochasticity.Pairing
