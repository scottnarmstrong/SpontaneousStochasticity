module

public import SpontaneousStochasticity.Composite.BlockPointwise
public import SpontaneousStochasticity.CoarseObservables.Multiscale
import SpontaneousStochasticity.Composite.DefectTiling
import SpontaneousStochasticity.Tiling.IndexComparison
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.SmallTail

/-! # The whole-block ellipticity majorant -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.BadEvents
open Homogenization Homogenization.Book.Ch02 SpontaneousStochasticity.Blocks
open SpontaneousStochasticity.CoarseObservables

private theorem depth_tiles {d : ℕ} (Q : TriadicCube d) (n : ℕ) :
    descendantsAtScale Q (Q.scale - (n : ℤ)) = descendantsAtDepth Q n := by
  rw [descendantsAtScale_eq_descendantsAtDepth Q (sub_le_self _ (Int.natCast_nonneg n))]
  congr 1
  omega

private theorem block_max_of_depth_loss {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (h : ℕ) (a : TriadicCoeffFamily d) (S : {r : ℝ // 0 < r}) (F : TriadicCube d → ℝ)
    (hF : ∀ W ∈ descendantsAtScale Q (Q.scale - (h : ℤ)), 0 ≤ F W)
    (hlocal : ∀ W ∈ descendantsAtScale Q (Q.scale - (h : ℤ)), ∀ (j : ℕ)
      (U : TriadicCube d), U ∈ descendantsAtScale W (W.scale - (j : ℤ)) →
        normalizedBlockResponseMax U a (scalarMatrix S.1) ≤
          (3 : ℝ) ^ ((j : ℝ) / 128) * F W) (n : ℕ) :
    maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - (n : ℤ)) a (scalarMatrix S.1) ≤
      Real.rpow 3 (2 * (1 / 256 : ℝ) * (n : ℝ)) *
        finsetSupReal (descendantsAtScale Q (Q.scale - (h : ℤ))) F := by
  let T := descendantsAtScale Q (Q.scale - (h : ℤ))
  let M := finsetSupReal T F
  have hn : Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg n)
  have ht := descendantsAtScale_nonempty Q (sub_le_self Q.scale (Int.natCast_nonneg h))
  have hM : 0 ≤ M := finsetSupReal_nonneg T F hF
  have hTW (W : TriadicCube d) (hW : W ∈ T) : F W ≤ M := by
    exact le_csSup ((Set.toFinite _).image F).bddAbove ⟨W, hW, rfl⟩
  have hpow : 1 ≤ Real.rpow 3 (2 * (1 / 256 : ℝ) * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  by_cases hnh : n ≤ h
  · have hdepth : Q.scale - (h : ℤ) ≤ Q.scale - (n : ℤ) := by omega
    refine (maxDescendantNormalizedBlockResponseAtScale_le_of_le Q hdepth hn a _).trans ?_
    apply finsetSupReal_le T ht
    intro W hW
    have hWW : W ∈ descendantsAtScale W (W.scale - ((0 : ℕ) : ℤ)) := by simp
    have h := hlocal W hW 0 W hWW
    norm_num at h
    exact h.trans ((hTW W hW).trans (le_mul_of_one_le_left hM hpow))
  · have hhn : h ≤ n := by omega
    apply finsetSupReal_le _ (descendantsAtScale_nonempty Q hn)
    intro U hU
    rw [depth_tiles, ← Nat.add_sub_of_le hhn] at hU
    obtain ⟨W, hWT, hUW⟩ := smallTail_exists_descendant_ancestor_at_depth h (n - h) hU
    rw [← depth_tiles] at hWT hUW
    have hp : (3 : ℝ) ^ (((n - h : ℕ) : ℝ) / 128) ≤
        Real.rpow 3 (2 * (1 / 256 : ℝ) * (n : ℝ)) := by
      change _ ≤ (3 : ℝ) ^ (2 * (1 / 256 : ℝ) * (n : ℝ))
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hh : ((n - h : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n h
      linarith only [hh]
    exact (hlocal W hWT (n - h) U hUW).trans
      (mul_le_mul hp (hTW W hWT) (hF W hWT) (Real.rpow_nonneg (by norm_num) _))

/-- The neutral coefficient's relative ellipticity on the whole block is
bounded by one plus the maximum of the one-tile majorants. -/
theorem composite_block_ellipticity_majorant {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) {gamma : ℝ} (hg : 0 < gamma)
      (Q : TriadicCube d) (h : ℕ) (h₀ : ℤ) (_hh₀ : 0 ≤ h₀) (_hh : h₀ ≤ (h : ℤ))
      (ω : OmegaReg d gamma),
      let m := Q.scale - (h : ℤ)
      let ω₀ := Gauge.cutoffSampleOfOmegaReg hg ω
      let S := Annealed.sigmaBar M m
      let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m ω₀
      let b := composite_neutralBlockFamily ⟨M.nu, M.nu_pos⟩ m h h₀ ω.1
      let B := ShellField.scale S.1⁻¹ (Algsuperdiff.Section3.Provider.Stream.shellIncrement ω₀.1 (m + h₀) (m + (h : ℤ)))
      let MW := fun W => blockDefectMajorant
        (blockDerivativeSize W.scale (cubeBasePoint W) B) (S.1 * (lambdaSq W (1 / 512) (.finite 2) a)⁻¹)
        (S.1⁻¹ * LambdaSq W (1 / 512) (.finite 2) a) (skewSupNorm (openCubeSet W) B)
      relativeCoarseEllipticity Q b (1 / 64) S ≤
        C * (1 + finsetSupReal (descendantsAtScale Q m) MW) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hbound⟩ := composite_block_defect_majorant hd
  let R := Homogenization.geometricDiscount (1 / 128) 2 /
    Homogenization.geometricDiscount (1 / 128 - 1 / 256) 2
  have hR : 0 ≤ R := div_nonneg
    (Homogenization.geometricDiscount_pos (by norm_num)).le
    (Homogenization.geometricDiscount_pos (by norm_num)).le
  refine ⟨4 + 6 * R * C, by positivity, ?_⟩
  intro M gamma hg Q h h₀ hh₀ hh ω m ω₀ S a b B MW
  let T := descendantsAtScale Q m
  have ht : T.Nonempty := descendantsAtScale_nonempty Q (sub_le_self _ (Int.natCast_nonneg h))
  have hM (W : TriadicCube d) : 0 ≤ MW W := by
    have hH := composite_blockDerivativeSize_nonneg W B
    have hL : 0 ≤ S.1 * (lambdaSq W (1 / 512) (.finite 2) a)⁻¹ :=
      mul_nonneg S.2.le (inv_nonneg.mpr (lambdaSq_nonneg W a (by norm_num) (by norm_num)))
    have hP : 0 ≤ S.1⁻¹ * LambdaSq W (1 / 512) (.finite 2) a :=
      mul_nonneg (inv_nonneg.mpr S.2.le) (LambdaSq_nonneg W a (by norm_num) (by norm_num))
    dsimp only [MW, blockDefectMajorant]
    positivity
  have hlocal (W : TriadicCube d) (hW : W ∈ T) (j : ℕ) (U : TriadicCube d)
      (hU : U ∈ descendantsAtScale W (W.scale - (j : ℤ))) :
      normalizedBlockResponseMax U b (scalarMatrix S.1) ≤
        (3 : ℝ) ^ ((j : ℝ) / 128) * (C * MW W) := by
    have hWm := descendant_scale_eq_of_mem_descendantsAtScale hW
    have h := hbound M hg m h h₀ hh₀ hh W U j hWm hU ω
    exact h.trans_eq (by change C * _ * MW W = _; ring)
  have hdepth := block_max_of_depth_loss Q h b S (fun W => C * MW W)
    (fun W _ => mul_nonneg hC.le (hM W)) hlocal
  have hE := composite_defect_sq_le_of_depth_bound Q b (scalarMatrix S.1)
    (by norm_num : (0 : ℝ) < 1 / 256) (by norm_num : (1 / 256 : ℝ) < 1 / 128) hdepth
  have hmax : finsetSupReal T (fun W => C * MW W) ≤ C * finsetSupReal T MW := by
    refine finsetSupReal_le T ht ?_
    intro W hW
    exact mul_le_mul_of_nonneg_left
      (le_csSup ((Set.toFinite _).image MW).bddAbove ⟨W, hW, rfl⟩) hC.le
  have hE' : (HomogenizationErrorOnCube Q (1 / 128) .infinity (.finite 2) b (scalarMatrix S.1)) ^ 2 ≤
      R * (C * finsetSupReal T MW) := hE.trans (mul_le_mul_of_nonneg_left hmax hR)
  have hZ := Tiling.tiling_index_comparison Q b S (u := 1 / 128) (by norm_num)
  norm_num only [show (2 : ℝ) * (1 / 128) = 1 / 64 by norm_num] at hZ
  refine hZ.trans ?_
  have hF : 0 ≤ finsetSupReal T MW := finsetSupReal_nonneg T MW (fun W _ => hM W)
  change _ ≤ (4 + 6 * R * C) * (1 + finsetSupReal T MW)
  linarith only [hE', hF, show 0 ≤ R * C from mul_nonneg hR hC.le]

end SpontaneousStochasticity.Composite
