module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
public import SpontaneousStochasticity.Cellpair.ProjectionPairing
import SpontaneousStochasticity.CurrentResults.Gradient.Cells

/-! # The norm of the projected gradient at and below unit scale -/

public section

namespace SpontaneousStochasticity.CurrentResults.Gradient

open Cellpair Homogenization MeasureTheory Yaglom
open scoped ENNReal

variable {d : ℕ} {γ K a : ℝ} {M : ℕ+}
  {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32} {k : OmegaReg d γ} {ν : PosReal}

private theorem projection_norm (Q : Homogenization.TriadicCube d) (m : ℕ)
    (F : Vec d → Vec d) :
    ‖toHilbertVectorL2OfVecField (memVectorL2_cellpair_projection Q m F)‖ =
      Real.sqrt (∑ R ∈ descendantsAtDepth Q m, cubeVolume R *
        ‖HilbertVec.ofVec (volumeAverageVec (openCubeSet R) F)‖ ^ 2) := by
  let S := descendantsAtDepth Q m
  let B (x : Vec d) := ‖HilbertVec.ofVec (cubeProjectionVec Q m F x)‖ ^ 2
  let C (R : Homogenization.TriadicCube d) :=
    ‖HilbertVec.ofVec (volumeAverageVec (openCubeSet R) F)‖ ^ 2
  have hd : (S : Set (Homogenization.TriadicCube d)).PairwiseDisjoint openCubeSet :=
    fun R hR T hT hn => (pairwiseDisjoint_descendantsAtDepth Q m hR hT hn).mono
      (openCubeSet_subset_cubeSet R) (openCubeSet_subset_cubeSet T)
  have he (R) (hR : R ∈ S) : Set.EqOn B (fun _ => C R) (openCubeSet R) := by
    intro x hx
    dsimp only [B, C]
    rw [cubeProjectionVec_eq_openCell_average hR F hx]
  have hi (R) (hR : R ∈ S) : IntegrableOn B (openCubeSet R) volume := by
    let : Fact (volume (openCubeSet R) < ⊤) := ⟨volume_openCubeSet_lt_top R⟩
    have hc : IntegrableOn (fun _ => C R) (openCubeSet R) volume := integrable_const _
    exact hc.congr_fun (he R hR).symm (measurableSet_openCubeSet R)
  rw [← Real.sqrt_sq (norm_nonneg _), cellpair_vector_L2_sq_eq,
    setIntegral_congr_set (ae_eq_openCubeSet_iUnion_cellpair_descendants Q m)]
  change Real.sqrt (∫ x in ⋃ R ∈ S, openCubeSet R, B x) = _
  rw [integral_biUnion_finset S (fun R _ => measurableSet_openCubeSet R) hd hi]
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro R hR
  rw [setIntegral_congr_fun (measurableSet_openCubeSet R) (he R hR), integral_const,
    smul_eq_mul, Measure.real, Measure.restrict_apply_univ, volume_openCubeSet_toReal]

private theorem full_measure (d : ℕ) (M : ℕ+) (n : ℕ) :
    volume.restrict (⋃ Q ∈ cellsAt d M n, openCubeSet Q) =
      volume.restrict (triadicCube d M : Set (Vec d)) := by
  rw [triadicCube_eq_cellpair_openCubeSet]
  exact Measure.restrict_congr_set
    (ae_eq_openCubeSet_iUnion_cellpair_descendants (originCube d (M : ℤ)) (M.val + n)).symm

private theorem scale_bound {r E W : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ha' : a ≤ 1 / 2)
    (hK : 0 ≤ K) (hW : 0 ≤ W) :
    Real.sqrt K * r ^ (-a / 2) * E + K * r ^ (1 - a) * W ≤
      (Real.sqrt K * E + K * W) * r ^ (-a / 2) := by
  have h : r ^ (1 - a) ≤ r ^ (-a / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr' (by linarith)
  rw [add_mul, mul_right_comm (Real.sqrt K), mul_right_comm K]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (mul_nonneg hK hW))

/-- The projections grow at most geometrically in the depth below the unit cells.
The prefactor uses the full energy, which is finite even for arbitrary trace. -/
theorem projection_bound [NeZero d] (hK : 1 ≤ K) (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hc : CellControl hg k ν M K a)
    (v : H1Function (triadicCube d M : Set (Vec d))) (j : CurrentWithDivergence (triadicCube d M))
    (n : ℕ) :
    currentEnergy hg k ν v j < ⊤ ∧
    ‖toHilbertVectorL2OfVecField (memVectorL2_cellpair_projection
      (originCube d (M : ℤ)) (M.val + n) v.grad)‖ ≤
      max 1 (Real.sqrt (d : ℝ)) *
        (Real.sqrt K * Real.sqrt (currentEnergy hg k ν v j).toReal + K * ‖j.1.2‖) *
          ((3 : ℝ) ^ (a / 2)) ^ n := by
  obtain ⟨he, _, h⟩ := cell_sum hK ha ha' hc v j n (cellsAt d M n) (fun _ hx => hx)
  have hU : energyOn hg k ν v j (⋃ Q ∈ cellsAt d M n, openCubeSet Q) =
      currentEnergy hg k ν v j := by
    unfold energyOn
    rw [full_measure]
    rfl
  rw [hU] at he h
  rw [full_measure, ← Lp.norm_def] at h
  refine ⟨he, ?_⟩
  rw [projection_norm]
  refine h.trans ?_
  let r := (3 : ℝ) ^ (-(n : ℤ))
  have hr : r ≤ 1 := by
    dsimp only [r]
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hp : ((3 : ℝ) ^ (a / 2)) ^ n = r ^ (-a / 2) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [hp, mul_assoc (max 1 (Real.sqrt (d : ℝ)))]
  exact mul_le_mul_of_nonneg_left (scale_bound (by positivity) hr ha'
    (zero_le_one.trans hK) (norm_nonneg _)) (by positivity)

end SpontaneousStochasticity.CurrentResults.Gradient
