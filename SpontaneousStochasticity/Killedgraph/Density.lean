module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Viscous.Assembly.CubeRepresentative
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Dense compactly supported tests of the killed L² space -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Filter Homogenization MeasureTheory Set TopologicalSpace

/-- The L² classes of continuous functions compactly supported inside an open domain are dense. -/
theorem killedgraph_dense_compact_tests {d : ℕ} (Q : Opens (Vec d)) :
    Dense {f : ScalarL2 (Q : Set (Vec d)) | ∃ g : C(Vec d, ℝ),
      HasCompactSupport g ∧ tsupport (⇑g) ⊆ (Q : Set (Vec d)) ∧
        f =ᵐ[volume.restrict (Q : Set (Vec d))] g} := by
  let U : Set (Vec d) := Q
  let μ : Measure (Vec d) := volume.restrict U
  let ν : Measure U := volume.comap Subtype.val
  let : LocallyCompactSpace U := Q.isOpen.locallyCompactSpace
  let : ν.Regular := Measure.Regular.comap' volume Q.isOpen.isOpenEmbedding_subtypeVal
  have hemb := MeasurableEmbedding.subtype_coe Q.isOpen.measurableSet
  have hmap : ν.map Subtype.val = μ := map_comap_subtype_coe Q.isOpen.measurableSet volume
  rw [Metric.dense_iff]
  intro f ε hε
  have hf : MemLp (fun x : U => f x) 2 ν :=
    hemb.memLp_map_measure_iff.mp (hmap.symm ▸ Lp.memLp f)
  obtain ⟨g, hgK, hdist, hgc, hglp⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (ε / 2)) (by positivity)
  let G : C(Vec d, ℝ) := ⟨Subtype.val.extend g 0, hgK.continuous_extend_zero Q.isOpen hgc⟩
  have hG (x : U) : G x = g x := Subtype.val_injective.extend_apply g 0 x
  have hGmem : MemLp G 2 μ := by
    rw [← hmap]
    exact hemb.memLp_map_measure_iff.mpr (hglp.ae_eq (ae_of_all _ fun x => (hG x).symm))
  let v := hGmem.toLp G
  have hv : v =ᵐ[μ] G := hGmem.coeFn_toLp
  refine ⟨v, ?_, ⟨G, hgK.extend_zero continuous_subtype_val,
    (hgK.tsupport_extend_zero_subset continuous_subtype_val).trans (Subtype.coe_image_subset _ _),
    hv⟩⟩
  have hnorm : eLpNorm (fun x => f x - G x) 2 μ ≤ ENNReal.ofReal (ε / 2) := by
    rw [← hmap, hemb.eLpNorm_map_measure]
    convert hdist using 1
    congr 1
    funext x
    exact congrArg (fun r : ℝ => f x - r) (hG x)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, Lp.norm_def]
  have hae : ((f - v : ScalarL2 U) : Vec d → ℝ) =ᵐ[μ] fun x => f x - G x :=
    (Lp.coeFn_sub f v).trans (EventuallyEq.rfl.sub hv)
  rw [eLpNorm_congr_ae hae]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hnorm).trans_lt (half_lt_self hε)

end SpontaneousStochasticity.Killedgraph
