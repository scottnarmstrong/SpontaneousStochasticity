module

public import SpontaneousStochasticity.PathResults.HeatImages.Tiles
import SpontaneousStochasticity.Sharp.Heat.Coordinates

/-! # Commutation of the complex Laplacian with odd reflection -/

public section

namespace SpontaneousStochasticity.PathResults.HeatImages

open Homogenization MeasureTheory Set Filter Sharp
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {z : Vec d} {r : ℝ} {f : Wave d}

theorem test_lap {Q : Set (Vec d)} (hf : smoothTest Q f) : smoothTest Q (lap f) := by
  have hr := contDiff_euclideanCoordLaplacian (Complex.reCLM.contDiff.comp hf.1)
  have hi := contDiff_euclideanCoordLaplacian (Complex.imCLM.contDiff.comp hf.1)
  have hs : tsupport (lap f) ⊆ tsupport f := by
    refine closure_minimal ?_ isClosed_closure
    intro x hx
    by_contra hn
    have hz (L : ℂ →L[ℝ] ℝ) : euclideanCoordLaplacian (L ∘ f) x = 0 := by
      by_contra h
      exact hn (tsupport_comp_subset (map_zero L) f
        (support_euclideanCoordLaplacian_subset_tsupport _ h))
    exact hx (by
      change (euclideanCoordLaplacian (Complex.reCLM ∘ f) x : ℂ) +
        (euclideanCoordLaplacian (Complex.imCLM ∘ f) x : ℂ) * Complex.I = 0
      rw [hz, hz]
      simp)
  exact ⟨(Complex.ofRealCLM.contDiff.comp hr).add
    ((Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const),
    hf.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hf.2.2⟩

theorem lap_apply (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Vec d) :
    lap f x = ∑ i : Fin d, iteratedFDeriv ℝ 2 f x (fun _ => basisVec i) := by
  have h (L : ℂ →L[ℝ] ℝ) :
      euclideanCoordLaplacian (L ∘ f) x =
        L (∑ i : Fin d, iteratedFDeriv ℝ 2 f x (fun _ => basisVec i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Heat.coordSecond_eq_iterated _ (L.contDiff.comp hf),
      L.iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
    rfl
  change (euclideanCoordLaplacian (Complex.reCLM ∘ f) x : ℂ) +
    (euclideanCoordLaplacian (Complex.imCLM ∘ f) x : ℂ) * Complex.I = _
  rw [h, h]
  exact Complex.re_add_im _

private theorem mirror_basis (n : Tile d) (i : Fin d) :
    mirror n (basisVec i) = ((-1 : ℝ) ^ n i) • basisVec i := by
  ext j
  by_cases h : j = i
  · subst j; rfl
  · simp [mirror_apply, basisVec, Pi.single_eq_of_ne h]

private theorem hessian_mirror (T : Vec d [×2]→L[ℝ] ℂ) (n : Tile d) (i : Fin d) :
    T (fun _ => mirror n (basisVec i)) = T (fun _ => basisVec i) := by
  simp only [mirror_basis]
  have h := T.toMultilinearMap.map_smul_univ (fun _ => (-1 : ℝ) ^ n i) (fun _ => basisVec i)
  simpa [neg_one_zpow_eq_ite, apply_ite (fun x : ℝ => x ^ 2)] using h

private theorem lap_piece (z : Vec d) (r : ℝ) (n : Tile d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Vec d) :
    lap (piece z r n f) x = piece z r n (lap f) x := by
  rw [lap_apply (smooth_piece z r n hf), show piece z r n (lap f) x =
    parity n • lap f (fold z r n x) from rfl, lap_apply hf, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let g := fun y => f (z + y)
  let L := (mirror n).toContinuousLinearEquiv.toContinuousLinearMap
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp (contDiff_const.add contDiff_id)
  have hc : ContDiff ℝ 2 (f ∘ fold z r n) :=
    (hf.comp (smooth_fold z r n)).of_le (by simp)
  change iteratedFDeriv ℝ 2 (parity n • (f ∘ fold z r n)) x _ = _
  rw [iteratedFDeriv_const_smul_apply hc.contDiffAt, smul_apply]
  congr 1
  change iteratedFDeriv ℝ 2 (fun y => (g ∘ L) (y + -center z r n)) x _ = _
  rw [iteratedFDeriv_comp_add_right, L.iteratedFDeriv_comp_right hg _ (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold g
  rw [iteratedFDeriv_comp_add_left]
  exact hessian_mirror _ n i

/-- Coordinate reflections preserve the trace of the Hessian on every tile. -/
theorem lap_images (hr : 0 < r) (hf : smoothTest (openCube z r) f) (A : Set (Tile d)) :
    lap (images z r A f) = images z r A (lap f) := by
  funext x
  rw [lap_apply (smooth_images hr hf A),
    ((images_near hr hf A x).iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds,
    (images_near hr (test_lap hf) A x).eq_of_nhds]
  by_cases hm : index z r x ∈ A
  · rw [indicator_of_mem hm, indicator_of_mem hm,
      ← lap_apply (smooth_piece z r _ hf.1), lap_piece z r _ hf.1]
  · simp [indicator_of_notMem hm]

end

end SpontaneousStochasticity.PathResults.HeatImages
