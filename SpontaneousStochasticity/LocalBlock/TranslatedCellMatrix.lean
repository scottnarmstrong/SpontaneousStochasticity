module

public import SpontaneousStochasticity.LocalBlock.CellMatrix
public import SpontaneousStochasticity.LocalBlock.CellPotentialTranslation
import Homogenization.Book.Ch01.Theorems.NormScaling
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport

/-! # The matrix observable agrees with physical cell potentials -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization ZeroTraceNegativeNorm
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Interfaces.Dirmean

private theorem localBlock_cellPotential_castDomain {d : ℕ} {S T : Set (Vec d)}
    (h : S = T) (A : CoeffField d) (e : Vec d) (u : H1Function S)
    (hu : isDirichletCellPotential S A e u) :
    isDirichletCellPotential T A e (u.castDomain h) := by
  subst T
  exact hu

/-- At every regular sample the translated raw matrix is the paper's
normalized signed gradient product on the physical child cube. -/
theorem localBlock_translatedCellMatrix_agree {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 0 < γ)
    (m k : ℤ) (ν σ : {v : ℝ // 0 < v}) (C : ℝ) (ψ : Vec d → ℝ)
    (hψ : isDirichletCellBump (m + k) C ψ) (ω : OmegaReg d γ) (z : Vec d) :
    let Q := openCube z ((3 : ℝ) ^ (m + k + 2))
    let U := openCube z ((3 : ℝ) ^ (m + k))
    let A : CoeffField d := fun x => ν.1 • (1 : Mat d) + cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x
    ∃ u v : Fin d → H1Function Q,
      (∀ i, isDirichletCellPotential Q A (basisVec i) (u i)) ∧
      (∀ j, isDirichletCellPotential Q (fun x => (A x).transpose) (basisVec j) (v j)) ∧
      ∀ i j, localBlock_cellMatrix m k ν σ C ψ hψ (ShellField.translateSequence z ω.1) i j =
        (ν.1 / σ.1) * volumeAverage U
          (fun x => ψ (x - z) * vecDot ((u i).grad x) ((v j).grad x)) := by
  intro Q U A
  let ω' := Gauge.translateOmegaReg z ω
  obtain ⟨u₀, v₀, hu₀, hv₀, hM⟩ := localBlock_cellMatrix_agree hγ m k ν σ C ψ hψ ω'
  let j := m + k + 2
  have he (r : ℤ) : openCube (0 : Vec d) ((3 : ℝ) ^ r) = openCubeSet (originCube d r) := by
    rw [openCube_eq_translateSet_originCube, translateSet_zero]
  have hA (x : Vec d) : ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω'.1 x = A (x + z) := by
    unfold A
    rw [Blocks.retainedShellSum_eq_abk_cutoff hγ ω', show ω' = Gauge.translateOmegaReg z ω from rfl,
      Gauge.cutoff_translate_omegaReg]
  have hu (i : Fin d) : isDirichletCellPotential (openCubeSet (originCube d j))
      (fun x => A (x + z)) (basisVec i) ((u₀ i).castDomain (he j)) := by
    have hh := localBlock_cellPotential_castDomain (he j) _ _ _ (hu₀ i)
    simpa only [hA] using hh
  have hv (i : Fin d) : isDirichletCellPotential (openCubeSet (originCube d j))
      (fun x => (A (x + z)).transpose) (basisVec i) ((v₀ i).castDomain (he j)) := by
    have hh := localBlock_cellPotential_castDomain (he j) _ _ _ (hv₀ i)
    simpa only [hA] using hh
  choose u huP _ hug using fun i => localBlock_translateCellPotential j z A (basisVec i) _ (hu i)
  choose v hvP _ hvg using fun i => localBlock_translateCellPotential j z (fun x => (A x).transpose)
    (basisVec i) _ (hv i)
  refine ⟨u, v, huP, hvP, fun i l => ?_⟩
  have hU : U = translateSet z (openCube (0 : Vec d) ((3 : ℝ) ^ (m + k))) := by
    rw [he, ← openCube_eq_translateSet_originCube]
  have hmean : volumeAverage U (fun x => ψ (x - z) * vecDot ((u i).grad x) ((v l).grad x)) =
      volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ (m + k)))
        (fun x => ψ x * vecDot ((u₀ i).grad x) ((v₀ l).grad x)) := by
    simp only [hug, hvg, H1Function.grad_castDomain]
    rw [hU]
    exact Homogenization.Book.Ch01.volumeAverage_translateSet_comp_subRight z
      (openCube (0 : Vec d) ((3 : ℝ) ^ (m + k)))
      (fun x => ψ x * vecDot ((u₀ i).grad x) ((v₀ l).grad x))
  rw [hmean]
  exact hM i l

end SpontaneousStochasticity.LocalBlock
