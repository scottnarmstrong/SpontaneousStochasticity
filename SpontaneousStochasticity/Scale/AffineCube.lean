module

public import SpontaneousStochasticity.Resolvent.Killed.Iterated
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import SpontaneousStochasticity.Scale.WeakTransport
import Mathlib.Topology.Continuous
import Homogenization.Sobolev.H1.Translation
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation

/-! # Affine changes of variables for cube loads and closed-cube representatives -/

public section

namespace SpontaneousStochasticity.Scale

open Homogenization MeasureTheory MeasureTheory.Measure Resolvent
open scoped ENNReal Pointwise

variable {d : ℕ} (z c : Vec d) (r : ℝ) {s : ℝ} (hs : 0 < s)

local notation "Q" => openCube c r
local notation "Q'" => openCube (s⁻¹ • (c - z)) (r / s)

include hs in
theorem affine_mem_openCube_iff (y : Vec d) : z + s • y ∈ Q ↔ y ∈ Q' := by
  rw [openCube_eq_affine_image z c r hs, mem_translateSet_iff_sub_mem,
    add_comm z (s • y), add_sub_cancel_right]
  constructor
  · rintro ⟨x, hx, he⟩
    exact (smul_right_injective (Vec d) hs.ne' he) ▸ hx
  · intro hy
    exact ⟨y, hy, rfl⟩

include hs in
theorem affine_image_openCube : (fun y : Vec d => z + s • y) '' Q' = Q := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (affine_mem_openCube_iff z c r hs y).2 hy
  · intro hx
    let y := s⁻¹ • (x - z)
    have hy : z + s • y = x := by
      rw [show s • y = s • (s⁻¹ • (x - z)) from rfl, smul_smul,
        mul_inv_cancel₀ hs.ne', one_smul, add_comm z (x - z), sub_add_cancel]
    refine ⟨y, (affine_mem_openCube_iff z c r hs y).1 ?_, hy⟩
    rwa [hy]

/-- The spatial affine map restricted to the closed cubes. -/
@[expose] def affineClosedCubeMap : C(closure Q', closure Q) := by
  have hc : Continuous (fun y : Vec d => z + s • y) :=
    continuous_const.add (continuous_const_smul s)
  have hmem (y : closure Q') : z + s • (y : Vec d) ∈ closure Q := by
    rw [← affine_image_openCube z c r hs]
    exact closure_subset_preimage_closure_image hc (s := Q') y.property
  exact ⟨fun y => ⟨z + s • (y : Vec d), hmem y⟩,
    (hc.comp continuous_subtype_val).subtype_mk hmem⟩

include hs in
private theorem map_affine_restrict_openCube :
    Measure.map (fun y : Vec d => z + s • y) (volume.restrict Q') =
      ENNReal.ofReal ((s ^ d)⁻¹) • volume.restrict Q := by
  have ht := measurePreserving_addRight_restrict_translateSet z (s • Q')
  have hz : (fun y : Vec d => z + s • y) = (fun x : Vec d => x + z) ∘ (s • ·) := by
    funext y
    exact add_comm _ _
  rw [hz, ← Measure.map_map ht.measurable (measurable_const_smul s),
    map_smul_volume_restrict hs, Measure.map_smul _ ht.measurable.aemeasurable, ht.map_eq,
    ← openCube_eq_affine_image z c r hs]

include hs in
theorem quasiMeasurePreserving_affine_openCube :
    QuasiMeasurePreserving (fun y : Vec d => z + s • y) (volume.restrict Q') (volume.restrict Q) := by
  refine ⟨(continuous_const.add (continuous_const_smul s)).measurable, ?_⟩
  rw [map_affine_restrict_openCube z c r hs]
  exact Measure.smul_absolutelyContinuous

include hs in
private theorem affine_openCube_memLp {f : Vec d → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p (volume.restrict Q)) :
    MemLp (fun y => f (z + s • y)) p (volume.restrict Q') := by
  apply MemLp.comp_of_map _ (quasiMeasurePreserving_affine_openCube z c r hs).aemeasurable
  rw [map_affine_restrict_openCube z c r hs]
  exact hf.smul_measure ENNReal.ofReal_ne_top

/-- Pull back a bounded load to the inverse-image cube. -/
noncomputable def affineCubePullbackLoad (f : KilledBoundedLoad Q) : KilledBoundedLoad Q' :=
  let h := affine_openCube_memLp z c r hs (Lp.memLp f.1)
  ⟨h.toLp _, (affine_openCube_memLp z c r hs f.2).ae_eq h.coeFn_toLp.symm⟩

theorem affineCubePullbackLoad_ae (f : KilledBoundedLoad Q) :
    (affineCubePullbackLoad z c r hs f).1 =ᵐ[volume.restrict Q'] fun y => f.1 (z + s • y) :=
  (affine_openCube_memLp z c r hs (Lp.memLp f.1)).coeFn_toLp

/-- A scaled almost-everywhere identity determines the corresponding closed-cube identity. -/
theorem affine_closedCube_eq_of_ae
    {v : C(closure Q, ℝ)} {w : C(closure Q', ℝ)} {f g : Vec d → ℝ} {a : ℝ}
    (hv : ∀ x : closure Q, (x : Vec d) ∉ Q → v x = 0)
    (hw : ∀ y : closure Q', (y : Vec d) ∉ Q' → w y = 0)
    (hf : ∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ closure Q, f x = v ⟨x, hx⟩)
    (hg : ∀ᵐ y ∂volume.restrict Q', ∀ hy : y ∈ closure Q', g y = w ⟨y, hy⟩)
    (hfg : (fun y => f (z + s • y)) =ᵐ[volume.restrict Q'] (fun y => a * g y)) :
    ∀ y : closure Q', v (affineClosedCubeMap z c r hs y) = a * w y := by
  let v' := v.comp (affineClosedCubeMap z c r hs)
  let w' := a • w
  have hb (y : closure Q') (hy : (y : Vec d) ∉ Q') : v' y = w' y := by
    change v (affineClosedCubeMap z c r hs y) = a * w y
    rw [hv _ (fun hx => hy ((affine_mem_openCube_iff z c r hs y).1 hx)), hw y hy, mul_zero]
  have hae : ∀ᵐ y ∂volume.restrict Q', ∀ hy : y ∈ closure Q', v' ⟨y, hy⟩ = w' ⟨y, hy⟩ := by
    filter_upwards [(quasiMeasurePreserving_affine_openCube z c r hs).ae hf, hg, hfg]
      with y hfy hgy hxy hy
    change v (affineClosedCubeMap z c r hs ⟨y, hy⟩) = a * w ⟨y, hy⟩
    exact (hfy (affineClosedCubeMap z c r hs ⟨y, hy⟩).property).symm.trans
      (hxy.trans (congrArg (fun x => a * x) (hgy hy)))
  have he := killed_rep_ext (killed_openCube_domain (s⁻¹ • (c - z)) (r / s)).isOpen hb hae
  exact fun y => congrArg (fun u : C(closure Q', ℝ) => u y) he

end SpontaneousStochasticity.Scale
