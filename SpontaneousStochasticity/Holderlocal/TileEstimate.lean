module

public import SpontaneousStochasticity.Holderlocal.TileDepth
public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Trace.CubeFaces
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section5.Support.FieldSolutionMap

/-! # The depth estimate on each tile and compatibility across faces -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory CutoffRegularity CoarseObservables
open Algsuperdiff.Section4 Support Provider.ExcessDecay
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The signed local cutoff coefficient, including its constant symmetric part
off the observation window. -/
@[expose] noncomputable def holderlocalSignedCoeff (m j : ℤ) (z : Vec d)
    (ν : ℝ) (sign : Bool) (ω : ShellSequence d) : CoeffField d := by
  classical
  let Q := openCube z ((3 : ℝ) ^ j)
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1
    (localDepth_isCompact_closure j z)
  exact fun x =>
    ν • (1 : Mat d) + if hx : x ∈ closure Q then
      if sign then localCutoff Q m ω ⟨x, hx⟩ else -localCutoff Q m ω ⟨x, hx⟩
    else 0

/-- On the regularity event, all signed local cutoffs agree on overlaps. -/
theorem holderlocalSignedCoeff_eq_on_overlap (hg : 0 < gamma) (ω : OmegaReg d gamma)
    (m j₁ j₂ : ℤ) (z₁ z₂ : Vec d) (ν : ℝ) (sign : Bool) (x : Vec d)
    (h₁ : x ∈ closure (openCube z₁ ((3 : ℝ) ^ j₁)))
    (h₂ : x ∈ closure (openCube z₂ ((3 : ℝ) ^ j₂))) :
    holderlocalSignedCoeff m j₁ z₁ ν sign ω.1 x =
      holderlocalSignedCoeff m j₂ z₂ ν sign ω.1 x := by
  let : CompactSpace (closure (openCube z₁ ((3 : ℝ) ^ j₁))) :=
    isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j₁ z₁)
  let : CompactSpace (closure (openCube z₂ ((3 : ℝ) ^ j₂))) :=
    isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j₂ z₂)
  dsimp only [holderlocalSignedCoeff]
  rw [dite_eq_left h₁, dite_eq_left h₂, localCutoff_eq_tsum_of_omegaReg _ hg,
    localCutoff_eq_tsum_of_omegaReg _ hg]

/-- On a parent where the depth is finite, the restriction of the global
weak solution satisfies the exact local depth test for both signs. -/
theorem holderlocal_depth_on_tile (hP : ShellLaw d gamma cstar P)
    (hg : 0 < gamma) (ω : OmegaReg d gamma) (ν : {v : ℝ // 0 < v})
    (m : ℤ) (z : Vec d) (α Creg : ℝ) (k : HolderTiles d m) (N : ℕ)
    (hN : localCutoffDepth hP ν α Creg m m (holderTileCenter z k) ω.1 = (N : ℕ∞))
    (sign : Bool) (F : Vec d → Vec d)
    (hF : Holdercut.holdercutDataSeminorm
      (openCube (holderTileCenter z k) ((3 : ℝ) ^ m)) F < ⊤)
    (f : H1Function (openCube z ((3 : ℝ) ^ (m + 2))))
    (hf : IsDivFormWeakSolutionOn (holderlocalSignedCoeff m (m + 2) z ν sign ω.1) _ f F) :
    ∃ (v : Vec d → ℝ),
      v =ᵐ[volume.restrict (openCube (holderTileCenter z k) ((3 : ℝ) ^ (m - 1)))] f.toFun ∧
      ∀ x ∈ openCube (holderTileCenter z k) ((3 : ℝ) ^ (m - 1)),
        ∀ w ∈ openCube (holderTileCenter z k) ((3 : ℝ) ^ (m - 1)),
          (3 : ℝ) ^ (α * (m : ℝ)) * |v x - v w| ≤
            Creg * (3 : ℝ) ^ ((1 - α) * (N : ℝ)) *
              Holdercut.holdercutEstimateDatum m (holderTileCenter z k)
                (effectiveDiffusivity P hP m ν) f.toFun F * euclideanDist x w ^ α := by
  classical
  let y := holderTileCenter z k
  let Q := openCube y ((3 : ℝ) ^ m)
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1
    (localDepth_isCompact_closure m y)
  have hopen : IsOpen Q := by
    change IsOpen (openCube y ((3 : ℝ) ^ m))
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball
  let u := f.restrict hopen (holderTile_parent_subset z k)
  have hw := isDivFormWeakSolutionOn_restrict hopen (holderTile_parent_subset z k) hf
  let a : CoeffField d := fun x => ν.1 • (1 : Mat d) +
    if hx : x ∈ Q then
      if sign then localCutoff Q m ω.1 ⟨x, subset_closure hx⟩
      else -localCutoff Q m ω.1 ⟨x, subset_closure hx⟩
    else 0
  have he (x : Vec d) (hx : x ∈ Q) :
      holderlocalSignedCoeff m (m + 2) z ν sign ω.1 x = a x := by
    rw [holderlocalSignedCoeff_eq_on_overlap hg ω m (m + 2) m z y ν sign x
      (subset_closure (holderTile_parent_subset z k hx)) (subset_closure hx)]
    dsimp only [a, holderlocalSignedCoeff]
    rw [dite_eq_left hx, dite_eq_left (subset_closure hx)]
  have hw' : IsDivFormWeakSolutionOn a Q u F :=
    Algsuperdiff.Section5.Support.isDivFormWeakSolutionOn_congr_coeff hopen.measurableSet he hw
  have had := (localCutoffDepth_eq_coe_iff hP ν α Creg m m y ω.1 N).mp hN
  exact (had.2.1.2 sign F hF u hw').1

/-- Adjacent tile representatives of the same Sobolev solution coincide on
their whole common closed face. -/
theorem holderlocal_tile_trace {m : ℤ} {z : Vec d} (k l : HolderTiles d m)
    (i : Fin d)
    (hi : holderTileCenter z k i + (3 : ℝ) ^ (m - 1) / 2 =
      holderTileCenter z l i - (3 : ℝ) ^ (m - 1) / 2)
    (ht : ∀ j, j ≠ i → holderTileCenter z k j = holderTileCenter z l j)
    (f : H1Function (openCube z ((3 : ℝ) ^ (m + 2)))) {v w : Vec d → ℝ}
    (hv : ContinuousOn v (closure (openCube (holderTileCenter z k) ((3 : ℝ) ^ (m - 1)))))
    (hw : ContinuousOn w (closure (openCube (holderTileCenter z l) ((3 : ℝ) ^ (m - 1)))))
    (hev : v =ᵐ[volume.restrict (openCube (holderTileCenter z k) ((3 : ℝ) ^ (m - 1)))] f.toFun)
    (hew : w =ᵐ[volume.restrict (openCube (holderTileCenter z l) ((3 : ℝ) ^ (m - 1)))] f.toFun) :
    Set.EqOn v w (closure (openCube (holderTileCenter z k) ((3 : ℝ) ^ (m - 1))) ∩
      closure (openCube (holderTileCenter z l) ((3 : ℝ) ^ (m - 1)))) := by
  have hsub (y : Vec d) :
      openCube y ((3 : ℝ) ^ (m - 1)) ⊆ openCube y ((3 : ℝ) ^ m) := by
    rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)) (by norm_num))
  exact Trace.eqOn_trace_adjacent_openCubes (by positivity) i hi ht
    ((hsub _).trans (holderTile_parent_subset z k)) ((hsub _).trans (holderTile_parent_subset z l))
    f hv hw hev.symm hew.symm

end SpontaneousStochasticity.Holderlocal
