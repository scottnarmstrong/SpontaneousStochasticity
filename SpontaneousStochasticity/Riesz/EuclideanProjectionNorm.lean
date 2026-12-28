module

public import SpontaneousStochasticity.Riesz.EuclideanEndpoint
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # The norm of the Euclidean gradient projection on its common L² domain -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection Homogenization
open scoped ENNReal

/-- The best Euclidean Lᵖ constant, given by the supremum of the ratios on
L² ∩ Lᵖ. Zero inputs contribute zero. -/
@[expose] noncomputable def euclideanGradientProjectionLpNorm (d : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ f : {f : SpatialVectorL2 d // MemLp (⇑f) p volume},
    eLpNorm (⇑(euclideanGradientProjection d f.1)) p volume / eLpNorm (⇑f.1) p volume

/-- Any uniform bound on the common domain bounds its optimal constant. -/
theorem euclideanGradientProjectionLpNorm_le {d : ℕ} {p C : ℝ≥0∞}
    (hC : ∀ F : SpatialVectorL2 d, MemLp (⇑F) p volume →
      eLpNorm (⇑(euclideanGradientProjection d F)) p volume ≤ C * eLpNorm (⇑F) p volume) :
    euclideanGradientProjectionLpNorm d p ≤ C := by
  apply iSup_le
  intro F
  have h := hC F.1 F.2
  by_cases hz : eLpNorm (⇑F.1) p volume = 0
  · rw [hz, mul_zero] at h
    rw [hz, le_zero_iff.mp h, ENNReal.zero_div]
    exact zero_le
  · exact (ENNReal.div_le_iff hz F.2.eLpNorm_ne_top).2 h

private theorem euclideanGradientProjectionLpNorm_spec {d : ℕ} (hd : 2 ≤ d) {p : ℝ≥0∞}
    (hp : 1 < p) (hpt : p < ∞) :
    euclideanGradientProjectionLpNorm d p < ∞ ∧
      ∀ F : SpatialVectorL2 d, MemLp (⇑F) p volume →
        MemLp (⇑(euclideanGradientProjection d F)) p volume ∧
          eLpNorm (⇑(euclideanGradientProjection d F)) p volume ≤
            euclideanGradientProjectionLpNorm d p * eLpNorm (⇑F) p volume := by
  obtain ⟨C, _, hCfin, hC⟩ := exists_euclideanGradientProjection_eLpNorm_le hd hp hpt
  refine ⟨(euclideanGradientProjectionLpNorm_le (fun F hF => (hC F hF).2)).trans_lt hCfin, ?_⟩
  intro F hF
  refine ⟨(hC F hF).1, ?_⟩
  by_cases hz : eLpNorm (⇑F) p volume = 0
  · have h := (hC F hF).2
    simpa only [hz, mul_zero] using h
  · apply (ENNReal.div_le_iff hz hF.eLpNorm_ne_top).mp
    exact le_iSup (fun f : {f : SpatialVectorL2 d // MemLp (⇑f) p volume} =>
      eLpNorm (⇑(euclideanGradientProjection d f.1)) p volume / eLpNorm (⇑f.1) p volume) ⟨F, hF⟩

/-- The Euclidean projection has a finite best constant at finite p > 1. -/
theorem euclideanGradientProjectionLpNorm_lt_top {d : ℕ} (hd : 2 ≤ d) {p : ℝ≥0∞}
    (hp : 1 < p) (hpt : p < ∞) : euclideanGradientProjectionLpNorm d p < ∞ :=
  (euclideanGradientProjectionLpNorm_spec hd hp hpt).1

/-- The Euclidean estimate with the best constant at p. -/
theorem euclideanGradientProjection_memLp_eLpNorm_le_LpNorm {d : ℕ} (hd : 2 ≤ d) {p : ℝ≥0∞}
    (hp : 1 < p) (hpt : p < ∞) (F : SpatialVectorL2 d) (hF : MemLp (⇑F) p volume) :
    MemLp (⇑(euclideanGradientProjection d F)) p volume ∧
      eLpNorm (⇑(euclideanGradientProjection d F)) p volume ≤
        euclideanGradientProjectionLpNorm d p * eLpNorm (⇑F) p volume :=
  (euclideanGradientProjectionLpNorm_spec hd hp hpt).2 F hF

/-- At p = 64 the common-domain constant is the operator norm of the
bounded extension on the full Euclidean L⁶⁴ space. -/
theorem euclideanGradientProjectionLpNorm_eq_norm64 {d : ℕ} (hd : 2 ≤ d) :
    euclideanGradientProjectionLpNorm d 64 = ‖euclideanGradientProjection64 hd‖ₑ := by
  apply le_antisymm
  · exact euclideanGradientProjectionLpNorm_le fun F hF =>
      (euclideanGradientProjection_eLpNorm_le_norm64 hd F hF).2
  · let Q := euclideanGradientProjection64 hd
    let C := euclideanGradientProjectionLpNorm d 64
    apply Q.opENorm_le_bound
    intro f
    have hCfin : C ≠ ∞ :=
      (euclideanGradientProjectionLpNorm_lt_top hd (p := 64) (by norm_num) (by norm_num)).ne
    have hc : IsClosed {g : SpatialVectorL64 d | ‖Q g‖ₑ ≤ C * ‖g‖ₑ} :=
      isClosed_le (continuous_enorm.comp Q.continuous) (ENNReal.continuous_const_mul hCfin |>.comp continuous_enorm)
    let D : Set (SpatialVectorL64 d) :=
      Lp.simpleFunc (EuclideanSpace ℝ (Fin d)) 64 (volume : Measure (Vec d))
    have hdense : Dense D := Lp.simpleFunc.dense (by norm_num : (64 : ℝ≥0∞) ≠ ∞)
    have hf : f ∈ closure D := hdense f
    refine closure_minimal (s := D) (t := {g | ‖Q g‖ₑ ≤ C * ‖g‖ₑ}) ?_ hc hf
    intro g hg
    let g₀ : Lp.simpleFunc (EuclideanSpace ℝ (Fin d)) 64 (volume : Measure (Vec d)) := ⟨g, hg⟩
    let u := Lp.simpleFunc.toSimpleFunc g₀
    have hu : MemLp (⇑u) 2 volume :=
      u.memLp_of_finite_measure_preimage 2
        (u.measure_preimage_lt_top_of_memLp (by norm_num) (by norm_num) (Lp.simpleFunc.memLp g₀))
    let F : SpatialVectorL2 d := hu.toLp _
    have hFg : (⇑F) =ᵐ[volume] ⇑g := hu.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun g₀)
    have hF := (memLp_congr_ae hFg).2 (Lp.memLp g)
    have hEq : (⇑(Q g)) =ᵐ[volume] ⇑(euclideanGradientProjection d F) :=
      euclideanGradientProjection64_ae_eq hd g F hFg.symm
    change ‖Q g‖ₑ ≤ C * ‖g‖ₑ
    rw [Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae hEq, ← eLpNorm_congr_ae hFg]
    exact (euclideanGradientProjection_memLp_eLpNorm_le_LpNorm hd (by norm_num) (by norm_num) F hF).2

end SpontaneousStochasticity.Riesz
