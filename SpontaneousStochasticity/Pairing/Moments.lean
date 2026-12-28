module

public import SpontaneousStochasticity.Pairing.RandomScore
public import SpontaneousStochasticity.Pairing.ScoreBound
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.CoarseObservables.Model
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Algsuperdiff.Section3.Cutoff.P4UpperMoments
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast

/-! # Finite moments of the local pairing -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter Set
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem pairing_outerClosure_subset_origin (r : ℤ) (z : Vec d) :
    ∃ ℓ : ℤ, closure (openCube z ((3 : ℝ) ^ (r + 1))) ⊆ openCubeSet (originCube d ℓ) := by
  let R := ((3 : ℝ) ^ (r + 1)) / 2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (‖z‖ + R)) (by norm_num : (1 : ℝ) < 3)
  refine ⟨(n : ℤ), fun x hx => ?_⟩
  rw [Classical.closure_openCube_eq_supClosedBall z (by positivity),
    Metric.mem_closedBall, dist_eq_norm] at hx
  have hn' : 2 * (‖z‖ + R) < (3 : ℝ) ^ (n : ℤ) := by simpa only [zpow_natCast] using hn
  have hxz : ‖x - z‖ ≤ R := hx
  have hxt : ‖x‖ ≤ ‖z‖ + R := by
    calc
      ‖x‖ = ‖z + (x - z)‖ := by congr 1; abel
      _ ≤ ‖z‖ + ‖x - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + R := add_le_add_right hxz _
  refine mem_openCubeSet_originCube_iff.2 fun i => ?_
  have hi := (norm_le_pi_norm x i).trans hxt
  rw [Real.norm_eq_abs, abs_le] at hi
  constructor <;> linarith only [hn', hi.1, hi.2]

private theorem pairing_applyMat_le_matrixOperatorNorm (A : Mat d) :
    ‖HilbertVec.applyMat A‖ ≤ matrixOperatorNorm A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (matrixOperatorNorm_nonneg _) fun x => ?_
  rw [HilbertVec.applyMat_apply]
  have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm A x.toVec
  change ‖HilbertVec.ofVec (matVecMul A x.toVec)‖ ≤ matrixOperatorNorm A * ‖HilbertVec.ofVec x.toVec‖ at h
  simpa only [HilbertVec.ofVec_toVec] using h

private noncomputable def pairingCutoffControl (ℓ r : ℤ) (j : ShellSequence d) : ℝ :=
  ∑' n : ℕ, localCubeControl ℓ (j (r - (n : ℤ)))

private theorem pairingCutoffControl_nonneg (ℓ r : ℤ) (j : ShellSequence d) :
    0 ≤ pairingCutoffControl ℓ r j := tsum_nonneg fun _ => localCubeControl_nonneg _ _

private theorem integrable_pairingControl_pow (hP : ShellLaw d gamma cstar P)
    (ℓ r : ℤ) (n : ℕ) :
    Integrable (fun j => (1 + pairingCutoffControl ℓ r j) ^ n) P.toMeasure := by
  let M := CoarseObservables.cutoffABKModel P hP ⟨1, zero_lt_one⟩
  have h := integrable_one_add_cutoffLocalControl_pow M ℓ r n
  have he : Measure.map (Subtype.val : CutoffSample d → ShellSequence d)
      (cutoffSampleLaw M).toMeasure = P.toMeasure := map_cutoffSampleLaw_val M
  have hm : Measurable (pairingCutoffControl (d := d) ℓ r) :=
    Measurable.tsum fun i => (measurable_localCubeControl ℓ).comp
      (@measurable_pi_apply ℤ (fun _ => ShellField d) _ (r - (i : ℤ)))
  have hm' : AEStronglyMeasurable (fun j => (1 + pairingCutoffControl ℓ r j) ^ n)
      (Measure.map (Subtype.val : CutoffSample d → ShellSequence d) (cutoffSampleLaw M).toMeasure) :=
    ((measurable_const.add hm).pow_const n).aestronglyMeasurable
  rw [← he]
  exact (integrable_map_measure hm' measurable_subtype_coe.aemeasurable).2 h

/-- All natural moments of the everywhere-defined score are finite. The bounds
use the indicated Hölder exponent and the actual effective diffusivity. -/
theorem lintegral_localPairingRandomScore_pow_lt_top (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt gamma)
    (hβ : Creg * Real.sqrt gamma < 1 / 2) (r : ℤ)
    (ν : {v : ℝ // 0 < v}) (z : Vec d) (n : ℕ) :
    (∫⁻ j, localPairingRandomScore hP Creg r ν z j ^ n ∂P.toMeasure) < ⊤ := by
  let s := effectiveDiffusivity P hP r ν
  obtain ⟨C, hC, hE⟩ := exists_localPairing_score_bound (d := d) r hβ₀ hβ ν.2 s.2
  obtain ⟨ℓ, hℓ⟩ := pairing_outerClosure_subset_origin r z
  let K := (d : ℝ) ^ 2
  let C' := C * (1 + K) ^ 2
  have hK : 0 ≤ K := by positivity
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have hγ : 0 < gamma := by
    obtain ⟨hp, _, _, _, _, _⟩ := hP
    exact hp.gamma_pos
  have hreg : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d gamma :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).mpr
      (Model.omegaReg_measure_eq_one P hP)
  have he : ∀ᵐ j ∂P.toMeasure,
      localPairingRandomScore hP Creg r ν z j ^ n ≤
        ENNReal.ofReal (C' ^ n * (1 + pairingCutoffControl ℓ r j) ^ (2 * n)) := by
    filter_upwards [hreg] with j hj
    let ω := Gauge.cutoffSampleOfOmegaReg hγ ⟨j, hj⟩
    let Y := pairingCutoffControl ℓ r j
    have hY : 0 ≤ Y := pairingCutoffControl_nonneg ℓ r j
    have hb (x : closure (openCube z ((3 : ℝ) ^ (r + 1)))) :
        ‖HilbertVec.applyMat ((pairingLocalCutoffField r z j).1 x)‖ ≤ K * Y := by
      rw [pairingLocalCutoffField_apply_omegaReg hγ r z ⟨j, hj⟩ x]
      refine (pairing_applyMat_le_matrixOperatorNorm _).trans ?_
      calc
        matrixOperatorNorm (cutoff r ω x.1) ≤ ∑ i : Fin d, ∑ k : Fin d, |cutoff r ω x.1 i k| := by
          rw [← Finset.sum_product']
          exact matrixOperatorNorm_le_sum_univ_abs_entry _
        _ ≤ ∑ _i : Fin d, ∑ _k : Fin d, Y :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            abs_cutoff_entry_le_cutoffLocalControl ℓ r ω (hℓ x.2) i k
        _ = K * Y := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, K]; ring
    have hs : localPairingRandomScore hP Creg r ν z j ≤ ENNReal.ofReal (C' * (1 + Y) ^ 2) := by
      refine (hE z (pairingLocalCutoffField r z j) (K * Y) (mul_nonneg hK hY) hb).trans ?_
      apply ENNReal.ofReal_le_ofReal
      dsimp [C']
      rw [mul_assoc, ← mul_pow]
      gcongr
      nlinarith only [hK, hY]
    calc
      _ ≤ ENNReal.ofReal (C' * (1 + Y) ^ 2) ^ n := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← pow_mul]
  have hi := (integrable_pairingControl_pow hP ℓ r (2 * n)).const_mul (C' ^ n)
  have hn : ∀ᵐ j ∂P.toMeasure, 0 ≤ C' ^ n * (1 + pairingCutoffControl ℓ r j) ^ (2 * n) :=
    Eventually.of_forall fun j => by have := pairingCutoffControl_nonneg ℓ r j; positivity
  exact (lintegral_mono_ae he).trans_lt
    (lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable hn).2 hi))

/-- The annealed fourth-root moment is finite. -/
theorem localPairingFourthMoment_lt_top (hP : ShellLaw d gamma cstar P) (Creg : ℝ)
    (hβ₀ : 0 ≤ Creg * Real.sqrt gamma) (hβ : Creg * Real.sqrt gamma < 1 / 2)
    (r : ℤ) (ν : {v : ℝ // 0 < v}) :
    localPairingFourthMoment hP Creg r ν < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (lintegral_localPairingRandomScore_pow_lt_top hP Creg hβ₀ hβ r ν 0 4).ne

end SpontaneousStochasticity.Pairing
