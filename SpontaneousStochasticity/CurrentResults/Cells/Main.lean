module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
import SpontaneousStochasticity.CurrentResults.Assembly
import SpontaneousStochasticity.CurrentResults.Cells.Current
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Book.Ch01.Theorems.NormScaling

/-! # The cell estimate for arbitrary real centres -/

public section

namespace SpontaneousStochasticity.CurrentResults

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory TopologicalSpace Yaglom

namespace Cells

variable {d : ℕ} {γ : ℝ}

/-- The cost on each translated subcell is the cost for the translated
sample at the original centre. -/
theorem cellCost_translate (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (ν : PosReal) (z y : Vec d) (m : ℤ) :
    Cellprob.cellCostAt hg (Gauge.translateOmegaReg z k) m y ν =
      Cellprob.cellCostAt hg k m (z + y) ν := by
  have he : Gauge.translateOmegaReg y (Gauge.translateOmegaReg z k) =
      Gauge.translateOmegaReg (z + y) k := by
    apply Subtype.ext
    funext n
    apply ShellField.ext
    intro x
    change ShellField.translateSequence y (ShellField.translateSequence z k.1) n x =
      ShellField.translateSequence (z + y) k.1 n x
    simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc,
      add_comm z y]
  rw [Cellprob.cellCostAt_eq_translatedSample, Cellprob.cellCostAt_eq_translatedSample, he]

/-- Pullback preserves the vector average of the gradient component by component. -/
theorem gradient_average_translate (U : Set (Vec d)) (z : Vec d)
    (v : H1Function (translateSet z U)) :
    volumeAverageVec (translateSet z U) v.grad =
      volumeAverageVec U (H1Function.untranslate z v).grad := by
  funext i
  exact Book.Ch01.volumeAverage_translateSet_eq_comp_addRight z U (fun x => v.grad x i)

end Cells

/-- Lemma 10.1. On every translated cell the energy term has coefficient one
and the divergence term uses the dimensional constant √d. -/
theorem cellEstimate : cellEstimateStmt := by
  intro d hd
  let : NeZero d := ⟨by omega⟩
  refine ⟨Real.sqrt (d : ℝ), Real.sqrt_nonneg _, ?_⟩
  intro γ hg k ν K a hK ha ha' z m hc
  let Q := originCube d m
  let U : Opens (Vec d) := ⟨openCubeSet Q, isOpen_openCubeSet Q⟩
  have hD : cell z m = Cells.translated U z :=
    SetLike.coe_injective (ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube z m)
  have hcost : ∀ n : ℕ, ∀ R ∈ descendantsAtDepth Q n,
      Cellprob.cellCostAt hg (Gauge.translateOmegaReg z k) R.scale (cubeCenter R) ν ≤
        K * cubeScaleFactor R ^ (-a) := by
    intro n R hR
    rw [Cells.cellCost_translate]
    exact hc n R hR
  let : IsFiniteMeasure (volumeMeasureOn (U : Set (Vec d))) :=
    isFiniteMeasure_restrict.mpr (volume_openCubeSet_lt_top Q).ne
  rw [hD]
  intro D r v j
  obtain ⟨J, hE, hW⟩ := Cells.exists_pullback U z hg k ν v j
  have h := latticeCellEstimate hg (Gauge.translateOmegaReg z k) ν Q hK ha ha' hcost
    (H1Function.untranslate z v) J
  have hvol : volume.real (D : Set (Vec d)) = cubeVolume Q := by
    change (volume (translateSet z (openCubeSet Q))).toReal = _
    rw [volume_translateSet_eq, volume_openCubeSet_toReal]
  have hmean : volumeAverageVec D v.grad =
      volumeAverageVec (openCubeSet Q) (H1Function.untranslate z v).grad :=
    Cells.gradient_average_translate (openCubeSet Q) z v
  rw [hvol, hmean, ← hE, ← hW]
  exact h

end SpontaneousStochasticity.CurrentResults
