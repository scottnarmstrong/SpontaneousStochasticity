module

public import SpontaneousStochasticity.Cellpair.Projection
public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Ambient.HilbertFinite
import SpontaneousStochasticity.Cellpair.CubePoincare
import Homogenization.Besov.Poincare.Projection
import Homogenization.Sobolev.H1.BasicLemmas

/-! # The unnormalized vector Poincaré bound at each triadic depth -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory
open scoped ENNReal

/-- The squared Euclidean projection error is at most `d (r/π)²` times
the squared Frobenius gradient norm, for subcell side `r`. -/
theorem integral_cellpair_projection_error_sq_le {d : ℕ}
    (Q : Homogenization.TriadicCube d) (n : ℕ)
    (u : Fin d → H1Function (openCubeSet Q)) :
    let F (x : Vec d) (i : Fin d) := (u i).toFun x
    (∫ x in openCubeSet Q, ‖HilbertVec.ofVec (F x - cubeProjectionVec Q n F x)‖ ^ 2) ≤
      ((d : ℝ) * ((cubeScaleFactor Q / (3 : ℝ) ^ n) / Real.pi) ^ 2) *
        ∑ i : Fin d, ∑ j : Fin d, ∫ x in openCubeSet Q, ((u i).grad x j) ^ 2 := by
  let F (x : Vec d) (i : Fin d) := (u i).toFun x
  let κ := (d : ℝ) * ((cubeScaleFactor Q / (3 : ℝ) ^ n) / Real.pi) ^ 2
  let S := descendantsAtDepth Q n
  let p (x : Vec d) := ‖HilbertVec.ofVec (F x - cubeProjectionVec Q n F x)‖ ^ 2
  let g (x : Vec d) := ∑ i : Fin d, ∑ j : Fin d, ((u i).grad x j) ^ 2
  have hdis : (S : Set (Homogenization.TriadicCube d)).PairwiseDisjoint openCubeSet :=
    fun R hR T hT hn => (pairwiseDisjoint_descendantsAtDepth Q n hR hT hn).mono
      (openCubeSet_subset_cubeSet R) (openCubeSet_subset_cubeSet T)
  have hg (R : Homogenization.TriadicCube d) (hRQ : openCubeSet R ⊆ openCubeSet Q)
      (i j : Fin d) : IntegrableOn (fun x => ((u i).grad x j) ^ 2) (openCubeSet R) volume :=
    ((u i).gradMemL2 j |>.mono_measure (Measure.restrict_mono hRQ le_rfl)).integrable_sq
  have hg_sum (R : Homogenization.TriadicCube d) (hRQ : openCubeSet R ⊆ openCubeSet Q) :
      IntegrableOn g (openCubeSet R) volume :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hg R hRQ i j))
  have hg_eq (R : Homogenization.TriadicCube d) (hRQ : openCubeSet R ⊆ openCubeSet Q) :
      (∫ x in openCubeSet R, g x) =
        ∑ i : Fin d, ∑ j : Fin d, ∫ x in openCubeSet R, ((u i).grad x j) ^ 2 := by
    unfold g
    rw [integral_finsetSum Finset.univ
      (f := fun i x => ∑ j : Fin d, ((u i).grad x j) ^ 2)
      (fun i _ => integrable_finsetSum _ (fun j _ => hg R hRQ i j))]
    exact Finset.sum_congr rfl fun i _ =>
      integral_finsetSum Finset.univ (f := fun j x => ((u i).grad x j) ^ 2)
        (fun j _ => hg R hRQ i j)
  have hp0 (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      Set.EqOn p (fun x => ∑ i : Fin d, ((u i).toFun x - cubeAverage R (u i).toFun) ^ 2)
        (openCubeSet R) := by
    intro x hx
    dsimp only [p]
    rw [cubeProjectionVec_eq_cubeAverageVec_of_mem_descendantsAtDepth F hR
      (openCubeSet_subset_cubeSet R hx), HilbertVec.norm_sq_eq_sum_sq]
    rfl
  have hpi (R : Homogenization.TriadicCube d) (hR : R ∈ S) (i : Fin d) :
      IntegrableOn (fun x => ((u i).toFun x - cubeAverage R (u i).toFun) ^ 2)
        (openCubeSet R) volume := by
    let : Fact (volume (openCubeSet R) < ⊤) := ⟨volume_openCubeSet_lt_top R⟩
    exact (((u i).memL2.mono_measure (Measure.restrict_mono
      (openCubeSet_subset_of_mem_descendantsAtDepth hR) le_rfl)).sub
        (memLp_const (cubeAverage R (u i).toFun))).integrable_sq
  have hp (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      IntegrableOn p (openCubeSet R) volume :=
    (show IntegrableOn (fun x => ∑ i : Fin d, ((u i).toFun x - cubeAverage R (u i).toFun) ^ 2)
      (openCubeSet R) volume from integrable_finsetSum _ (fun i _ => hpi R hR i)).congr_fun
      (hp0 R hR).symm (measurableSet_openCubeSet R)
  have hcell (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      (∫ x in openCubeSet R, p x) ≤ κ * ∫ x in openCubeSet R, g x := by
    have hRQ := openCubeSet_subset_of_mem_descendantsAtDepth hR
    rw [setIntegral_congr_fun (measurableSet_openCubeSet R) (hp0 R hR),
      integral_finsetSum Finset.univ (f := fun i x =>
        ((u i).toFun x - cubeAverage R (u i).toFun) ^ 2) (fun i _ => hpi R hR i),
      hg_eq R hRQ, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := cellpair_cube_poincare_sq R ((u i).restrict (isOpen_openCubeSet R) hRQ)
    rw [cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR] at h
    exact h
  change (∫ x in openCubeSet Q, p x) ≤ κ *
    ∑ i : Fin d, ∑ j : Fin d, ∫ x in openCubeSet Q, ((u i).grad x j) ^ 2
  rw [← hg_eq Q (fun _ hx => hx)]
  have hpart := ae_eq_openCubeSet_iUnion_cellpair_descendants Q n
  rw [setIntegral_congr_set (f := p) hpart, setIntegral_congr_set (f := g) hpart]
  change (∫ x in ⋃ R ∈ (S : Set (Homogenization.TriadicCube d)), openCubeSet R, p x) ≤
    κ * ∫ x in ⋃ R ∈ (S : Set (Homogenization.TriadicCube d)), openCubeSet R, g x
  simp only [Finset.mem_coe]
  rw [integral_biUnion_finset (μ := volume) (f := p) S
      (fun R _ => measurableSet_openCubeSet R) hdis hp,
    integral_biUnion_finset (μ := volume) (f := g) S
      (fun R _ => measurableSet_openCubeSet R) hdis
        (fun R hR => hg_sum R (openCubeSet_subset_of_mem_descendantsAtDepth hR)),
    Finset.mul_sum]
  exact Finset.sum_le_sum hcell

end SpontaneousStochasticity.Cellpair
