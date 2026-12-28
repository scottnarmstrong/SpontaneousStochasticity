module

public import SpontaneousStochasticity.Cellpair.Telescope
import Homogenization.Besov.Poincare.Projection
import Homogenization.Sobolev.FiniteLpExponent

/-! # Unnormalized telescopes on a union of open triadic subcells -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory Filter
open scoped ENNReal Topology

private theorem cellpair_integral_eq_cubeVolume_mul_cubeAverage {d : ℕ}
    (R : Homogenization.TriadicCube d) (f : Vec d → ℝ) :
    (∫ x in openCubeSet R, f x) = cubeVolume R * cubeAverage R f := by
  rw [← setIntegral_cubeSet_eq_setIntegral_openCubeSet, cubeAverage, ← mul_assoc,
    mul_inv_cancel₀ (cubeVolume_pos R).ne', one_mul]

private theorem cellpair_projection_on_descendant {d : ℕ}
    {Q R : Homogenization.TriadicCube d} {m : ℕ} (hR : R ∈ descendantsAtDepth Q m)
    (F : Vec d → Vec d) (j : ℕ) {x : Vec d} (hx : x ∈ openCubeSet R) :
    cubeProjectionVec Q (m + j) F x = cubeProjectionVec R j F x := by
  funext i
  simp only [cubeProjectionVec_apply]
  exact cubeProjection_add_eq_cubeProjection_of_mem_descendantsAtDepth
    (fun y => F y i) hR (openCubeSet_subset_cubeSet R hx)

private theorem tendsto_cellpair_telescope_on_descendant {d : ℕ}
    {Q R : Homogenization.TriadicCube d} {m : ℕ} (hR : R ∈ descendantsAtDepth Q m)
    {F G : Vec d → Vec d}
    (hF : MemLp F 2 (normalizedCubeMeasure Q))
    (hG : MemLp G 2 (normalizedCubeMeasure Q)) :
    Tendsto (fun N =>
      (∫ x in openCubeSet R, vecDot (cubeProjectionVec Q m F x) (cubeProjectionVec Q m G x)) +
        ∑ j ∈ Finset.range N, ∫ x in openCubeSet R,
          vecDot (cubeProjectionVec Q (m + (j + 1)) F x)
            (cubeProjectionVec Q (m + (j + 1)) G x - cubeProjectionVec Q (m + j) G x)) atTop
      (𝓝 (∫ x in openCubeSet R, vecDot (F x) (G x))) := by
  have hFR : MemLp F 2 (normalizedCubeMeasure R) :=
    MemLp.of_eval fun i => memLp_on_descendant_of_memLp hR (hF.eval i)
  have hGR : MemLp G 2 (normalizedCubeMeasure R) :=
    MemLp.of_eval fun i => memLp_on_descendant_of_memLp hR (hG.eval i)
  have h := (tendsto_cellpair_telescope R hFR hGR).const_mul (cubeVolume R)
  have heq0 (x : Vec d) (hx : x ∈ openCubeSet R) :
      vecDot (cubeProjectionVec Q m F x) (cubeProjectionVec Q m G x) =
        vecDot (cubeProjectionVec R 0 F x) (cubeProjectionVec R 0 G x) := by
    rw [← Nat.add_zero m, cellpair_projection_on_descendant hR F 0 hx,
      cellpair_projection_on_descendant hR G 0 hx]
  have heq1 (j : ℕ) (x : Vec d) (hx : x ∈ openCubeSet R) :
      vecDot (cubeProjectionVec Q (m + (j + 1)) F x)
        (cubeProjectionVec Q (m + (j + 1)) G x - cubeProjectionVec Q (m + j) G x) =
      vecDot (cubeProjectionVec R (j + 1) F x)
        (cubeProjectionVec R (j + 1) G x - cubeProjectionVec R j G x) := by
    rw [cellpair_projection_on_descendant hR F _ hx, cellpair_projection_on_descendant hR G _ hx,
      cellpair_projection_on_descendant hR G j hx]
  rw [cellpair_integral_eq_cubeVolume_mul_cubeAverage R (fun x => vecDot (F x) (G x))]
  apply h.congr
  intro N
  rw [setIntegral_congr_fun (measurableSet_openCubeSet R) heq0, mul_add, Finset.mul_sum,
    cellpair_integral_eq_cubeVolume_mul_cubeAverage]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [setIntegral_congr_fun (measurableSet_openCubeSet R) (heq1 j),
    cellpair_integral_eq_cubeVolume_mul_cubeAverage]

private theorem cellpair_integrableOn_open {d : ℕ} (Q : Homogenization.TriadicCube d)
    {F G : Vec d → Vec d}
    (hF : MemLp F 2 (normalizedCubeMeasure Q))
    (hG : MemLp G 2 (normalizedCubeMeasure Q)) :
    IntegrableOn (fun x => vecDot (F x) (G x)) (openCubeSet Q) volume :=
  integrableOn_cubeSet_iff_integrableOn_openCubeSet.mp
    (integrableOn_of_integrable_normalizedCubeMeasure (Q := Q)
      (integrable_finsetSum _ (fun i _ => (hF.eval i).integrable_mul (hG.eval i))))

/-- The unnormalized pairing on any union of level-`m) cells is the limit
of the finite telescopes using all finer depths. The faces have measure zero. -/
theorem tendsto_cellpair_telescope_on_union {d : ℕ} (Q : Homogenization.TriadicCube d)
    (m : ℕ) (S : Finset (Homogenization.TriadicCube d)) (hS : S ⊆ descendantsAtDepth Q m)
    {F G : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict (openCubeSet Q)))
    (hG : MemLp G 2 (volume.restrict (openCubeSet Q))) :
    let U := ⋃ R ∈ (S : Set (Homogenization.TriadicCube d)), openCubeSet R
    Tendsto (fun N =>
      (∫ x in U, vecDot (cubeProjectionVec Q m F x) (cubeProjectionVec Q m G x)) +
        ∑ j ∈ Finset.range N, ∫ x in U,
          vecDot (cubeProjectionVec Q (m + (j + 1)) F x)
            (cubeProjectionVec Q (m + (j + 1)) G x - cubeProjectionVec Q (m + j) G x)) atTop
      (𝓝 (∫ x in U, vecDot (F x) (G x))) := by
  have hnorm (H : Vec d → Vec d) (hH : MemLp H 2 (volume.restrict (openCubeSet Q))) :
      MemLp H 2 (normalizedCubeMeasure Q) := by
    rw [← cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
    apply (cubeBoundedMeasurableDomain Q).memLp_normalizedVolume_iff 2 H |>.mpr
    rwa [cubeBoundedMeasurableDomain_restrictedVolume_eq_restrict_openCubeSet]
  have hFn := hnorm F hF
  have hGn := hnorm G hG
  have hproj (j : ℕ) (H : Vec d → Vec d) :
      MemLp (cubeProjectionVec Q j H) 2 (normalizedCubeMeasure Q) :=
    MemLp.of_eval (fun i => cubeProjection_memLp Q j 2 (fun x => H x i))
  have hdis : (S : Set (Homogenization.TriadicCube d)).PairwiseDisjoint openCubeSet :=
    fun R hR T hT hRT => (pairwiseDisjoint_descendantsAtDepth Q m (hS hR) (hS hT) hRT).mono
      (openCubeSet_subset_cubeSet R) (openCubeSet_subset_cubeSet T)
  have hsplit {f : Vec d → ℝ} (hf : IntegrableOn f (openCubeSet Q) volume) :
      (∫ x in ⋃ R ∈ (S : Set (Homogenization.TriadicCube d)), openCubeSet R, f x) =
        ∑ R ∈ S, ∫ x in openCubeSet R, f x :=
    integral_biUnion_finset S (fun R _ => measurableSet_openCubeSet R) hdis
      (fun R hR => hf.mono_set (openCubeSet_subset_of_mem_descendantsAtDepth (hS hR)))
  dsimp only
  rw [hsplit (cellpair_integrableOn_open Q hFn hGn)]
  apply (tendsto_finsetSum S (fun R hR =>
    tendsto_cellpair_telescope_on_descendant (hS hR) hFn hGn)).congr
  intro N
  rw [hsplit (cellpair_integrableOn_open Q (hproj m F) (hproj m G)), Finset.sum_add_distrib,
    Finset.sum_comm (s := S) (t := Finset.range N)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact (hsplit (cellpair_integrableOn_open Q (hproj (m + (j + 1)) F)
    ((hproj (m + (j + 1)) G).sub (hproj (m + j) G)))).symm

end SpontaneousStochasticity.Cellpair
