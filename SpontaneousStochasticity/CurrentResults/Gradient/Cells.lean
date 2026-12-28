module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
import SpontaneousStochasticity.CurrentResults.Assembly
import SpontaneousStochasticity.Cellpair.CurrentRestriction
import SpontaneousStochasticity.Cellpair.FiniteMinkowski
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Fractional.BesselNorm
import SpontaneousStochasticity.Viscous.Data.Series
import Homogenization.Besov.Poincare.Projection

/-! # Gradient means over arbitrary unions of cells of side at most one -/

public section

namespace SpontaneousStochasticity.CurrentResults.Gradient

open Cellpair Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped ENNReal

variable {d : ℕ} {γ K a : ℝ} {M : ℕ+} {n : ℕ}
  {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32} {k : OmegaReg d γ} {ν : PosReal}

private theorem cell_subset {Q : Homogenization.TriadicCube d} (hQ : Q ∈ cellsAt d M n) :
    openCubeSet Q ⊆ (triadicCube d M : Set (Vec d)) := by
  rw [triadicCube_eq_cellpair_openCubeSet]
  exact openCubeSet_subset_of_mem_descendantsAtDepth hQ

private theorem cell_scale {Q : Homogenization.TriadicCube d} (hQ : Q ∈ cellsAt d M n) :
    cubeScaleFactor Q = (3 : ℝ) ^ (-(n : ℤ)) := by
  unfold cellsAt at hQ
  unfold cubeScaleFactor
  rw [scale_eq_sub_of_mem_descendantsAtDepth hQ]
  congr 1
  change (M.val : ℤ) - ↑(M.val + n) = _
  omega

private theorem cell_bound [NeZero d] (hK : 1 ≤ K) (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hc : CellControl hg k ν M K a)
    (v : H1Function (triadicCube d M : Set (Vec d))) (j : CurrentWithDivergence (triadicCube d M))
    {Q : Homogenization.TriadicCube d} (hQ : Q ∈ cellsAt d M n) :
    let r := (3 : ℝ) ^ (-(n : ℤ))
    let E := energyOn hg k ν v j (openCubeSet Q)
    let W := eLpNorm (⇑j.1.2) 2 (volume.restrict (openCubeSet Q))
    E < ⊤ ∧ Real.sqrt (cubeVolume Q) *
        ‖HilbertVec.ofVec (volumeAverageVec (openCubeSet Q) v.grad)‖ ≤
      Real.sqrt K * r ^ (-a / 2) * Real.sqrt E.toReal +
        Real.sqrt (d : ℝ) * K * r ^ (1 - a) * W.toReal := by
  let w := v.restrict (isOpen_openCubeSet Q) (cell_subset hQ)
  obtain ⟨q, hq, hw⟩ := exists_cellpair_current_restriction
    (V := ⟨openCubeSet Q, isOpen_openCubeSet Q⟩) (cell_subset hQ) j
  have h := latticeCellEstimate hg k ν Q hK ha ha' (fun l R hR => hc (n + l) R (by
    unfold cellsAt
    rw [← Nat.add_assoc]
    exact mem_descendantsAtDepth_add hQ hR)) w q
  have he : currentEnergy hg k ν w q = energyOn hg k ν v j (openCubeSet Q) := by
    have hr : currentResidual hg k w q =ᵐ[volume.restrict (openCubeSet Q)]
        currentResidual hg k v j := hq.mono fun _ hx => congrArg (· - _) hx
    dsimp only [currentEnergy, energyOn]
    rw [← eLpNorm_congr_ae hr]
    rfl
  have hn : ‖q.1.2‖ = (eLpNorm (⇑j.1.2) 2 (volume.restrict (openCubeSet Q))).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hw]
    rfl
  rw [he, hn, cell_scale hQ] at h
  exact h

private theorem residual_measurable {D : Opens (Vec d)}
    (v : H1Function (D : Set (Vec d))) (j : CurrentWithDivergence D) :
    AEStronglyMeasurable (currentResidual hg k v j) (volume.restrict (D : Set (Vec d))) := by
  let μ := volume.restrict (D : Set (Vec d))
  have hm : AEStronglyMeasurable (fun x => matVecMul (anchoredStream hg k x) (v.grad x)) μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_pi_iff.mpr
    intro i
    change AEMeasurable (fun x => ∑ l : Fin d, anchoredStream hg k x i l * v.grad x l) μ
    have heq : (∑ l : Fin d, fun x => anchoredStream hg k x i l * v.grad x l) =
        (fun x => ∑ l : Fin d, anchoredStream hg k x i l * v.grad x l) := by
      funext x
      exact Finset.sum_apply x _ _
    rw [← heq]
    exact Finset.aemeasurable_sum Finset.univ (f := fun l x =>
      anchoredStream hg k x i l * v.grad x l) (fun l _ =>
      ((Viscous.anchoredStream_continuous hg k).matrix_elem i l).measurable.aemeasurable.mul
        (v.gradMemL2 l).aestronglyMeasurable.aemeasurable)
  exact (Lp.aestronglyMeasurable j.1.1).sub
    ((HilbertVec.ofVecL d).continuous.comp_aestronglyMeasurable hm)

private theorem norm_sq_union {S : Finset (Homogenization.TriadicCube d)}
    (hS : S ⊆ cellsAt d M n) {F : Type*} [NormedAddCommGroup F] {f : Vec d → F}
    (hf : AEStronglyMeasurable f (volume.restrict (triadicCube d M : Set (Vec d)))) :
    eLpNorm f 2 (volume.restrict (⋃ Q ∈ S, openCubeSet Q)) ^ 2 =
      ∑ Q ∈ S, eLpNorm f 2 (volume.restrict (openCubeSet Q)) ^ 2 := by
  have hd : (S : Set (Homogenization.TriadicCube d)).PairwiseDisjoint openCubeSet :=
    fun Q hQ R hR hne => (pairwiseDisjoint_descendantsAtDepth _ _ (hS hQ) (hS hR) hne).mono
      (openCubeSet_subset_cubeSet Q) (openCubeSet_subset_cubeSet R)
  have hU : (⋃ Q ∈ S, openCubeSet Q) ⊆ (triadicCube d M : Set (Vec d)) :=
    Set.iUnion₂_subset fun _ hQ => cell_subset (hS hQ)
  rw [← Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (hf.mono_measure
    (Measure.restrict_mono hU le_rfl)), lintegral_biUnion_finset hd
      (fun Q _ => measurableSet_openCubeSet Q)]
  exact Finset.sum_congr rfl fun _ hQ => Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _
    (hf.mono_measure (Measure.restrict_mono (cell_subset (hS hQ)) le_rfl))

private theorem energy_union (v : H1Function (triadicCube d M : Set (Vec d)))
    (j : CurrentWithDivergence (triadicCube d M)) {S : Finset (Homogenization.TriadicCube d)}
    (hS : S ⊆ cellsAt d M n) :
    energyOn hg k ν v j (⋃ Q ∈ S, openCubeSet Q) =
      ∑ Q ∈ S, energyOn hg k ν v j (openCubeSet Q) := by
  have hp : AEStronglyMeasurable (fun x => WithLp.toLp 2 (v.grad x))
      (volume.restrict (triadicCube d M : Set (Vec d))) :=
    (HilbertVec.ofVecL d).continuous.comp_aestronglyMeasurable v.grad_memVectorL2.aestronglyMeasurable
  unfold energyOn
  rw [norm_sq_union hS hp, norm_sq_union hS (residual_measurable (hg := hg) (k := k) v j),
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

private theorem sum_bound {ι : Type*} (S : Finset ι) (V P : ι → ℝ) (E W : ι → ℝ≥0∞)
    {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hV : ∀ i, 0 ≤ V i) (hP : ∀ i, 0 ≤ P i)
    (he : ∀ i ∈ S, E i < ⊤) (hw : ∀ i ∈ S, W i < ⊤)
    (h : ∀ i ∈ S, Real.sqrt (V i) * P i ≤ c * Real.sqrt (E i).toReal + b * (W i).toReal) :
    Real.sqrt (∑ i ∈ S, V i * P i ^ 2) ≤
      c * Real.sqrt (∑ i ∈ S, E i).toReal + b * Real.sqrt (∑ i ∈ S, W i ^ 2).toReal := by
  have hm := cellpair_sqrt_sum_sq_le S (fun i => Real.sqrt (V i) * P i)
    (fun i => c * Real.sqrt (E i).toReal) (fun i => b * (W i).toReal)
    (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (hP i)) h
  simp only [mul_pow, Real.sq_sqrt (hV _), Real.sq_sqrt ENNReal.toReal_nonneg] at hm
  rw [← Finset.mul_sum, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hc, Real.sqrt_sq hb] at hm
  rw [ENNReal.toReal_sum (fun i hi => (he i hi).ne),
    ENNReal.toReal_sum (fun i hi => ENNReal.pow_ne_top (hw i hi).ne)]
  simp only [ENNReal.toReal_pow]
  exact hm

/-- Proposition 2.13, equation (2.19). The energy and source are restricted to
the selected cells, with no contribution from the rest of the cube. -/
theorem cell_sum [NeZero d] (hK : 1 ≤ K) (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hc : CellControl hg k ν M K a)
    (v : H1Function (triadicCube d M : Set (Vec d))) (j : CurrentWithDivergence (triadicCube d M))
    (n : ℕ) (S : Finset (Homogenization.TriadicCube d)) (hS : S ⊆ cellsAt d M n) :
    let U := ⋃ Q ∈ S, openCubeSet Q
    let r := (3 : ℝ) ^ (-(n : ℤ))
    let E := energyOn hg k ν v j U
    let W := eLpNorm (⇑j.1.2) 2 (volume.restrict U)
    E < ⊤ ∧ W < ⊤ ∧
      Real.sqrt (∑ Q ∈ S, cubeVolume Q *
        ‖HilbertVec.ofVec (volumeAverageVec (openCubeSet Q) v.grad)‖ ^ 2) ≤
        max 1 (Real.sqrt (d : ℝ)) * (Real.sqrt K * r ^ (-a / 2) * Real.sqrt E.toReal +
          K * r ^ (1 - a) * W.toReal) := by
  let U := ⋃ Q ∈ S, openCubeSet Q
  let r := (3 : ℝ) ^ (-(n : ℤ))
  let E := energyOn hg k ν v j
  let W (T : Set (Vec d)) := eLpNorm (⇑j.1.2) 2 (volume.restrict T)
  have he (Q) (hQ : Q ∈ S) := (cell_bound hK ha ha' hc v j (hS hQ)).1
  have hw (T : Set (Vec d)) (hT : T ⊆ (triadicCube d M : Set (Vec d))) : W T < ⊤ :=
    ((Lp.memLp j.1.2).mono_measure (Measure.restrict_mono hT le_rfl)).eLpNorm_lt_top
  have hE : E U = ∑ Q ∈ S, E (openCubeSet Q) := energy_union v j hS
  have hW : W U ^ 2 = ∑ Q ∈ S, W (openCubeSet Q) ^ 2 :=
    norm_sq_union hS (Lp.aestronglyMeasurable j.1.2)
  refine ⟨hE.trans_lt (ENNReal.sum_lt_top.mpr he),
    hw U (Set.iUnion₂_subset fun _ hQ => cell_subset (hS hQ)), ?_⟩
  have hK0 := zero_le_one.trans hK
  have h := sum_bound S cubeVolume
    (fun Q => ‖HilbertVec.ofVec (volumeAverageVec (openCubeSet Q) v.grad)‖)
    (fun Q => E (openCubeSet Q)) (fun Q => W (openCubeSet Q))
    (c := Real.sqrt K * r ^ (-a / 2)) (b := Real.sqrt (d : ℝ) * K * r ^ (1 - a))
    (by positivity) (by positivity) (fun Q => (cubeVolume_pos Q).le) (fun _ => norm_nonneg _)
    he (fun _ hQ => hw _ (cell_subset (hS hQ)))
    (fun _ hQ => (cell_bound hK ha ha' hc v j (hS hQ)).2)
  rw [← hE, ← hW, ENNReal.toReal_pow, Real.sqrt_sq ENNReal.toReal_nonneg] at h
  refine h.trans ?_
  dsimp only
  rw [mul_add, mul_assoc (Real.sqrt (d : ℝ)) K, mul_assoc (Real.sqrt (d : ℝ))]
  exact add_le_add (le_mul_of_one_le_left (by positivity) (le_max_left ..))
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end SpontaneousStochasticity.CurrentResults.Gradient
