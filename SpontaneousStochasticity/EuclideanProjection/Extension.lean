module

public import SpontaneousStochasticity.EuclideanProjection.Exhaustion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# L⁶⁴ extension and the spatial action on scalar gradients

The L² projection extends continuously from the dense intersection to L⁶⁴.
The two representatives coincide almost everywhere on the intersection.
-/

public section

namespace SpontaneousStochasticity.EuclideanProjection

open Homogenization MeasureTheory
open scoped ENNReal

noncomputable section

/-- The L⁶⁴ exponent lies in the normed Lᵖ range. -/
scoped instance projectionExponent64Fact : Fact ((1 : ℝ≥0∞) ≤ 64) := ⟨by norm_num⟩

/-- Global L⁶⁴ with the same Euclidean fiber as the spatial L² projection. -/
abbrev SpatialVectorL64 (d : ℕ) :=
  Lp (EuclideanSpace ℝ (Fin d)) 64 (volume : Measure (Vec d))

private def intersection64 (d : ℕ) : Submodule ℝ (SpatialVectorL64 d) where
  carrier := {f | MemLp (⇑f) 2 volume}
  zero_mem' := MemLp.zero.ae_eq ((Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 64 (volume : Measure (Vec d))).symm : (0 : Vec d → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
    ⇑(0 : SpatialVectorL64 d))
  add_mem' hf hg := (MemLp.add hf hg).ae_eq (Lp.coeFn_add _ _).symm
  smul_mem' c _ hf := (MemLp.const_smul hf c).ae_eq (Lp.coeFn_smul _ _).symm

private def inclusion2 (d : ℕ) : intersection64 d →ₗ[ℝ] SpatialVectorL2 d where
  toFun f := (show MemLp (⇑f.val) 2 volume from f.property).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [
      (show MemLp (⇑(f + g).val) 2 volume from (f + g).property).coeFn_toLp,
      (show MemLp (⇑f.val) 2 volume from f.property).coeFn_toLp,
      (show MemLp (⇑g.val) 2 volume from g.property).coeFn_toLp,
      Lp.coeFn_add f.val g.val, Lp.coeFn_add
        ((show MemLp (⇑f.val) 2 volume from f.property).toLp _)
        ((show MemLp (⇑g.val) 2 volume from g.property).toLp _)] with x ha hf hg huv hsum
    exact ha.trans (huv.trans (by rw [hsum]; simp only [Pi.add_apply, hf, hg]))
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [
      (show MemLp (⇑(c • f).val) 2 volume from (c • f).property).coeFn_toLp,
      (show MemLp (⇑f.val) 2 volume from f.property).coeFn_toLp,
      Lp.coeFn_smul c f.val, Lp.coeFn_smul c
        ((show MemLp (⇑f.val) 2 volume from f.property).toLp _)] with x ha hf hcv hsmul
    simp only [RingHom.id_apply]
    exact ha.trans (hcv.trans (by rw [hsmul]; simp only [Pi.smul_apply, hf]))

private theorem coe_inclusion2 {d : ℕ} (f : intersection64 d) :
    inclusion2 d f =ᵐ[volume] ⇑f.val :=
  (show MemLp (⇑f.val) 2 volume from f.property).coeFn_toLp

private theorem intersection64_dense (d : ℕ) :
    DenseRange (intersection64 d).subtype := by
  apply (Lp.simpleFunc.dense (E := EuclideanSpace ℝ (Fin d))
    (p := (64 : ℝ≥0∞)) (μ := (volume : Measure (Vec d))) (by norm_num)).mono
  intro f hf
  let g : Lp.simpleFunc (EuclideanSpace ℝ (Fin d)) 64 (volume : Measure (Vec d)) :=
    ⟨f, hf⟩
  let s := Lp.simpleFunc.toSimpleFunc g
  have hg : MemLp (⇑s) 2 volume :=
    s.memLp_of_finite_measure_preimage 2
      (s.measure_preimage_lt_top_of_memLp (by norm_num) (by norm_num) (Lp.simpleFunc.memLp g))
  exact ⟨⟨f, hg.ae_eq (Lp.simpleFunc.toSimpleFunc_eq_toFun g)⟩, rfl⟩

private def projectIntersection64 {d : ℕ}
    (h : ∀ f : SpatialVectorL2 d, MemLp (⇑f) 64 volume →
      MemLp (⇑(euclideanGradientProjection d f)) 64 volume) :
    intersection64 d →ₗ[ℝ] SpatialVectorL64 d := by
  let L := (euclideanGradientProjection d).toLinearMap.comp (inclusion2 d)
  let hmem (f : intersection64 d) : MemLp (⇑(L f)) 64 volume :=
    h (inclusion2 d f) ((Lp.memLp f.val).ae_eq (coe_inclusion2 f).symm)
  refine { toFun := fun f => (hmem f).toLp _, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    apply Lp.ext
    filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
      Lp.coeFn_add (L f) (L g), Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)]
      with x ha hf hg hL hsum
    rw [ha, map_add, hL, hsum]
    simp only [Pi.add_apply, hf, hg]
  · intro c f
    apply Lp.ext
    filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
      Lp.coeFn_smul c (L f), Lp.coeFn_smul c ((hmem f).toLp _)] with x hc hf hL hsmul
    rw [RingHom.id_apply, hc, map_smul, hL, hsmul]
    simp only [Pi.smul_apply, hf]

private theorem coe_projectIntersection64 {d : ℕ}
    {h : ∀ f : SpatialVectorL2 d, MemLp (⇑f) 64 volume →
      MemLp (⇑(euclideanGradientProjection d f)) 64 volume} (f : intersection64 d) :
    projectIntersection64 h f =ᵐ[volume] euclideanGradientProjection d (inclusion2 d f) :=
  (h _ ((Lp.memLp f.val).ae_eq (coe_inclusion2 f).symm)).coeFn_toLp

private theorem exists_projection64_with_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ P : SpatialVectorL64 d →L[ℝ] SpatialVectorL64 d,
      ‖P‖ ≤ C ∧ ∀ (f : SpatialVectorL64 d) (g : SpatialVectorL2 d),
        f =ᵐ[volume] g → P f =ᵐ[volume] euclideanGradientProjection d g := by
  obtain ⟨C, hCpos, hCfin, hC⟩ := exists_euclideanGradientProjection_eLpNorm_le hd
    (p := 64) (by norm_num) (by norm_num)
  let L := projectIntersection64 (fun f hf => (hC f hf).1)
  have hnorm (f : intersection64 d) : ‖L f‖ ≤ C.toReal * ‖f.val‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coe_projectIntersection64 f)]
    have hf := (Lp.memLp f.val).ae_eq (coe_inclusion2 f).symm
    have hh := (hC (inclusion2 d f) hf).2
    rw [eLpNorm_congr_ae (coe_inclusion2 f)] at hh
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hCfin.ne (Lp.memLp f.val).eLpNorm_ne_top) hh).trans_eq
      ENNReal.toReal_mul
  let P := L.extendOfNorm (intersection64 d).subtype
  refine ⟨C.toReal, ENNReal.toReal_pos hCpos.ne' hCfin.ne, P,
    LinearMap.opNorm_extendOfNorm_le (intersection64_dense d) ENNReal.toReal_nonneg hnorm, ?_⟩
  intro f g hfg
  let a : intersection64 d := ⟨f, (Lp.memLp g).ae_eq hfg.symm⟩
  have ha : inclusion2 d a = g := Lp.ext ((coe_inclusion2 a).trans hfg)
  have hP : P f = L a :=
    LinearMap.extendOfNorm_eq (intersection64_dense d) ⟨C.toReal, hnorm⟩ a
  rw [hP, ← ha]
  exact coe_projectIntersection64 a

private theorem projection64_agreement_unique {d : ℕ}
    (P Q : SpatialVectorL64 d →L[ℝ] SpatialVectorL64 d)
    (hP : ∀ (f : SpatialVectorL64 d) (g : SpatialVectorL2 d),
        f =ᵐ[volume] g → P f =ᵐ[volume] euclideanGradientProjection d g)
    (hQ : ∀ (f : SpatialVectorL64 d) (g : SpatialVectorL2 d),
        f =ᵐ[volume] g → Q f =ᵐ[volume] euclideanGradientProjection d g) :
    P = Q := by
  have hh : (P : SpatialVectorL64 d → SpatialVectorL64 d) =
      (Q : SpatialVectorL64 d → SpatialVectorL64 d) := by
    apply (intersection64_dense d).equalizer P.continuous Q.continuous
    funext a
    exact Lp.ext ((hP a.val (inclusion2 d a) (coe_inclusion2 a).symm).trans
      (hQ a.val (inclusion2 d a) (coe_inclusion2 a).symm).symm)
  exact ContinuousLinearMap.ext fun f => congrFun hh f

private theorem existsUnique_projection64 {d : ℕ} (hd : 2 ≤ d) :
    ∃! P : SpatialVectorL64 d →L[ℝ] SpatialVectorL64 d,
      ∀ (f : SpatialVectorL64 d) (g : SpatialVectorL2 d),
        f =ᵐ[volume] g → P f =ᵐ[volume] euclideanGradientProjection d g := by
  obtain ⟨_, _, P, _, hP⟩ := exists_projection64_with_bound hd
  exact ⟨P, hP, fun Q hQ => projection64_agreement_unique Q P hQ hP⟩

/-- The unique bounded extension of the L² gradient projection to L⁶⁴. -/
def euclideanGradientProjection64 {d : ℕ} (hd : 2 ≤ d) :
    SpatialVectorL64 d →L[ℝ] SpatialVectorL64 d :=
  Classical.choose (existsUnique_projection64 hd).exists

/-- Compatibility of the L⁶⁴ extension and the L² orthogonal projection. -/
theorem euclideanGradientProjection64_ae_eq {d : ℕ} (hd : 2 ≤ d)
    (f : SpatialVectorL64 d) (g : SpatialVectorL2 d) (hfg : f =ᵐ[volume] g) :
    euclideanGradientProjection64 hd f =ᵐ[volume] euclideanGradientProjection d g :=
  Classical.choose_spec (existsUnique_projection64 hd).exists f g hfg

/-- A dimension-only bound for the L⁶⁴ operator norm. -/
theorem euclideanGradientProjection64_opNorm_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ‖euclideanGradientProjection64 hd‖ ≤ C := by
  obtain ⟨C, hC, P, hbound, hP⟩ := exists_projection64_with_bound hd
  refine ⟨C, hC, ?_⟩
  rwa [projection64_agreement_unique (euclideanGradientProjection64 hd) P
    (euclideanGradientProjection64_ae_eq hd) hP]

/-- Apply the spatial L² projection to every time slice of a scalar gradient. -/
@[expose] def projectScalarGradient {d : ℕ} (grad : ScalarGradient d) : ScalarGradient d :=
  ⟨fun t => euclideanGradientProjection d (grad.val t), fun T hT =>
    (euclideanGradientProjection d).comp_memLp' (grad.property T hT)⟩

/-- The projected slice agrees with the L⁶⁴ operator whenever the slice is in L⁶⁴. -/
theorem projectScalarGradient_ae_eq_projection64 {d : ℕ} (hd : 2 ≤ d)
    (grad : ScalarGradient d) (t : ℝ) (f : SpatialVectorL64 d)
    (hf : f =ᵐ[volume] grad.val t) :
    euclideanGradientProjection64 hd f =ᵐ[volume] (projectScalarGradient grad).val t :=
  euclideanGradientProjection64_ae_eq hd f (grad.val t) hf

end

end SpontaneousStochasticity.EuclideanProjection
