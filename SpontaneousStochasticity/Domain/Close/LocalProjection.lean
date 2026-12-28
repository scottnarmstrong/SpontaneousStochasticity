module

public import SpontaneousStochasticity.Cellpair.ProjectionPairing
import SpontaneousStochasticity.Cellpair.H1Projection
import Homogenization.Besov.Poincare.Projection

/-! # Localizing the cell projections to a union of descendants -/

public section

namespace SpontaneousStochasticity.Domain

open Cellpair Filter Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- A union of cells at depth (m) is, up to null faces, a union of
cells at each finer depth. -/
theorem domain_subcell_union_refine {Q : Homogenization.TriadicCube d} {m : ℕ}
    (S : Finset (Homogenization.TriadicCube d)) (hS : S ⊆ descendantsAtDepth Q m) (n : ℕ) :
    ∃ T : Finset (Homogenization.TriadicCube d), T ⊆ descendantsAtDepth Q (m + n) ∧
      (⋃ R ∈ S, openCubeSet R) =ᵐ[(volume : Measure (Vec d))] ⋃ R ∈ T, openCubeSet R := by
  classical
  let T := S.biUnion (fun R => descendantsAtDepth R n)
  refine ⟨T, fun R hR => ?_, ?_⟩
  · obtain ⟨R₀, hR₀, h⟩ := Finset.mem_biUnion.mp hR
    exact mem_descendantsAtDepth_add (hS hR₀) h
  have hh := ae_all_iff.mpr (fun R : Homogenization.TriadicCube d =>
    ae_eq_openCubeSet_iUnion_cellpair_descendants R n)
  filter_upwards [hh] with x hx
  simp only [Set.mem_iUnion]
  apply propext
  constructor
  · rintro ⟨R, hR, h⟩
    rw [hx R] at h
    obtain ⟨T', hd, hxT'⟩ := Set.mem_iUnion₂.mp h
    exact ⟨T', Finset.mem_biUnion.mpr ⟨R, hR, hd⟩, hxT'⟩
  · rintro ⟨R, hR, h⟩
    obtain ⟨T', hT', hd⟩ := Finset.mem_biUnion.mp hR
    exact ⟨T', hT', (hx T').symm ▸ Set.mem_iUnion₂.mpr ⟨R, hd, h⟩⟩

/-- The projection error on a smaller region is bounded by the parent
Poincaré estimate with the unnormalized gradient norms on the parent. -/
theorem domain_local_projection_error_le {Q : Homogenization.TriadicCube d}
    {U : Set (Vec d)} (hU : U ⊆ openCubeSet Q)
    (u : Fin d → H1Function (openCubeSet Q)) (n : ℕ) :
    let ψ (x : Vec d) (i : Fin d) := u i x
    let r := cubeScaleFactor Q / (3 : ℝ) ^ n
    ∀ hψ : MemVectorL2 U ψ, ∀ hP : MemVectorL2 U (cubeProjectionVec Q n ψ),
      ‖toHilbertVectorL2OfVecField (hψ.sub hP)‖ ≤
        (Real.sqrt (d : ℝ) / Real.pi *
          Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ∫ x in openCubeSet Q, ((u i).grad x j) ^ 2)) * r := by
  intro ψ r hψ hP
  let T := ∑ i : Fin d, ∑ j : Fin d, ∫ x in openCubeSet Q, ((u i).grad x j) ^ 2
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    integral_nonneg fun _ => sq_nonneg _
  have hr : 0 ≤ r := by dsimp [r, cubeScaleFactor]; positivity
  have h := integral_cellpair_projection_error_sq_le Q n u
  change (∫ x in openCubeSet Q, ‖HilbertVec.ofVec (ψ x - cubeProjectionVec Q n ψ x)‖ ^ 2) ≤
    ((d : ℝ) * (r / Real.pi) ^ 2) * T at h
  have hf : MemVectorL2 (openCubeSet Q) ψ :=
    MemLp.of_eval fun i => (u i).memL2
  have hInt : IntegrableOn (fun x => ‖HilbertVec.ofVec (ψ x - cubeProjectionVec Q n ψ x)‖ ^ 2)
      (openCubeSet Q) volume :=
    (memHilbertVectorL2_hilbertifyVecField (hf.sub (memVectorL2_cellpair_projection Q n ψ))).norm.integrable_sq
  have hm := integral_mono_measure (Measure.restrict_mono hU le_rfl)
    (Eventually.of_forall fun x => sq_nonneg ‖HilbertVec.ofVec (ψ x - cubeProjectionVec Q n ψ x)‖)
    hInt
  have hh : (∫ x in U, ‖HilbertVec.ofVec (ψ x - cubeProjectionVec Q n ψ x)‖ ^ 2) =
      ‖toHilbertVectorL2OfVecField (hψ.sub hP)‖ ^ 2 :=
    (cellpair_vector_L2_sq_eq (hψ.sub hP)).symm
  rw [hh] at hm
  have hD₀ : 0 ≤ Real.sqrt (d : ℝ) / Real.pi * Real.sqrt T * r :=
    mul_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le) (Real.sqrt_nonneg _)) hr
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hD₀
  refine (hm.trans h).trans_eq ?_
  simp only [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hT]
  ring

end SpontaneousStochasticity.Domain
