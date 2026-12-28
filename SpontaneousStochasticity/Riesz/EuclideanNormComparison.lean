module

public import SpontaneousStochasticity.Riesz.EuclideanProjectionNorm
import SpontaneousStochasticity.Riesz.VectorScalarization
import SpontaneousStochasticity.Riesz.RealThreeLines

/-! # The real Euclidean projection norm through exponent 64 -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection Homogenization
open scoped ENNReal

private theorem euclideanGradientProjection_eLpNorm_le_two (d : ℕ) (F : SpatialVectorL2 d) :
    eLpNorm (⇑(euclideanGradientProjection d F)) 2 volume ≤ eLpNorm (⇑F) 2 volume := by
  rw [← Lp.enorm_def, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Submodule.norm_starProjection_apply_le
    (euclideanGradientSpace d : Submodule ℝ (SpatialVectorL2 d)) F)

private theorem euclideanGradientProjection_eq_zero_of_norm64_lt_one {d : ℕ} (hd : 2 ≤ d)
    (hC : ‖euclideanGradientProjection64 hd‖ₑ < 1) :
    euclideanGradientProjection d = 0 := by
  let Q := euclideanGradientProjection d
  let S := (euclideanGradientSpace d : Submodule ℝ (SpatialVectorL2 d))
  apply ContinuousLinearMap.ext
  intro F
  change Q F = 0
  let D : Set (SpatialVectorL2 d) :=
    Lp.simpleFunc (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))
  have hdense : Dense D := Lp.simpleFunc.dense (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  refine closure_minimal (s := D) (t := {G | Q G = 0}) ?_
    (isClosed_eq Q.continuous continuous_const) (hdense F)
  intro G hG
  let g := Lp.simpleFunc.toSimpleFunc (⟨G, hG⟩ :
    Lp.simpleFunc (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
  have hg : MemLp (⇑g) 2 volume := Lp.simpleFunc.memLp _
  have hG64 : MemLp (⇑G) 64 volume :=
    (g.memLp_of_finite_measure_preimage 64
      (g.measure_preimage_lt_top_of_memLp (by norm_num) (by norm_num) hg)).ae_eq
      (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨G, hG⟩)
  have hQ64 := (euclideanGradientProjection_eLpNorm_le_norm64 hd G hG64).1
  have h := (euclideanGradientProjection_eLpNorm_le_norm64 hd (Q G) hQ64).2
  have hfix : Q (Q G) = Q G := S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem G)
  change eLpNorm (⇑(Q (Q G))) 64 volume ≤ _ at h
  rw [hfix] at h
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply (eLpNorm_eq_zero_iff (by norm_num : (64 : ℝ≥0∞) ≠ 0)).mp
  by_contra hn
  have ha := (ENNReal.div_le_iff hn hQ64.eLpNorm_ne_top).mpr h
  rw [ENNReal.div_self hn hQ64.eLpNorm_ne_top] at ha
  exact hC.not_ge ha

private theorem euclideanGradientProjection_scalarBound {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : 2 ≤ p) (hp64 : p ≤ 64) {M : ℝ} (hM : 0 < M)
    (hM₂ : 1 ≤ ENNReal.ofReal M) (hM₆₄ : ‖euclideanGradientProjection64 hd‖ₑ ≤ ENNReal.ofReal M)
    (F : SpatialVectorL2 d) (hF : MemLp (⇑F) (ENNReal.ofReal p) volume) :
    eLpNorm (⇑(euclideanGradientProjection d F)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal M * eLpNorm (⇑F) (ENNReal.ofReal p) volume := by
  let Q := euclideanGradientProjection d
  obtain ⟨v, w, hv, hw, hv₁, hw₁, f, hf, heF, heQ⟩ := exists_rieszScalarization_norm (T := Q) F hF
  let S := rieszScalarization Q hv hw hv₁ hw₁
  have hbound₂ (G : SpatialVectorL2 d) :
      MemLp (⇑(Q G)) 2 volume ∧ eLpNorm (⇑(Q G)) 2 volume ≤
        ENNReal.ofReal M * eLpNorm (⇑G) 2 volume := by
    refine ⟨Lp.memLp _, (euclideanGradientProjection_eLpNorm_le_two d G).trans ?_⟩
    exact (one_mul _).symm.le.trans (mul_le_mul_left hM₂ _)
  have hbound₆₄ (G : SpatialVectorL2 d) (hG : MemLp (⇑G) 64 volume) :
      MemLp (⇑(Q G)) 64 volume ∧ eLpNorm (⇑(Q G)) 64 volume ≤
        ENNReal.ofReal M * eLpNorm (⇑G) 64 volume := by
    obtain ⟨hQ, hle⟩ := euclideanGradientProjection_eLpNorm_le_norm64 hd G hG
    exact ⟨hQ, hle.trans (mul_le_mul_left hM₆₄ _)⟩
  have hS (r : ℝ) (hr : r = 2 ∨ r = 64) (g : Lp ℝ 2 (volume : Measure (Vec d)))
      (hg : MemLp (⇑g) (ENNReal.ofReal r) volume) :
      MemLp (⇑(S g)) (ENNReal.ofReal r) volume ∧
        eLpNorm (⇑(S g)) (ENNReal.ofReal r) volume ≤
          ENNReal.ofReal M * eLpNorm (⇑g) (ENNReal.ofReal r) volume := by
    rcases hr with rfl | rfl
    · rw [ENNReal.ofReal_ofNat] at hg ⊢
      exact memLp_eLpNorm_rieszScalarization_le Q hv hw hv₁ hw₁ (fun G _ => hbound₂ G) g hg
    · rw [ENNReal.ofReal_ofNat] at hg ⊢
      exact memLp_eLpNorm_rieszScalarization_le Q hv hw hv₁ hw₁ hbound₆₄ g hg
  have hp₁ : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  have hQF := (euclideanGradientProjection_memLp_eLpNorm_le_LpNorm hd hp₁
    ENNReal.ofReal_lt_top F hF).1
  have hSf : MemLp (⇑(S f)) (ENNReal.ofReal p) volume := hQF.norm.ae_eq heQ.symm
  have h := riesz_realThreeLines_eLpNorm_le hM S hp hp64 (by norm_num) hS f hf hSf
  rwa [eLpNorm_congr_ae heQ, eLpNorm_congr_ae heF, eLpNorm_norm _ hQF.aestronglyMeasurable,
    eLpNorm_norm _ hF.aestronglyMeasurable] at h

/-- The best real Euclidean projection constant for (2 \le p \le 64) is
bounded by its actual L⁶⁴ operator norm. -/
theorem euclideanGradientProjectionLpNorm_le_norm64 {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : 2 ≤ p) (hp64 : p ≤ 64) :
    euclideanGradientProjectionLpNorm d (ENNReal.ofReal p) ≤ ‖euclideanGradientProjection64 hd‖ₑ := by
  apply euclideanGradientProjectionLpNorm_le
  intro F hF
  set C := ‖euclideanGradientProjection64 hd‖ₑ
  by_cases hC : 1 ≤ C
  · have hCfin : C ≠ ∞ := enorm_ne_top
    have hCpos : 0 < C.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hC)) hCfin
    have hEq : ENNReal.ofReal C.toReal = C := ENNReal.ofReal_toReal hCfin
    have h := euclideanGradientProjection_scalarBound hd hp hp64 hCpos
      (hEq.symm ▸ hC) hEq.ge F hF
    rwa [hEq] at h
  · rw [euclideanGradientProjection_eq_zero_of_norm64_lt_one hd (lt_of_not_ge hC)]
    simp only [zero_apply]
    rw [eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]
    exact zero_le

end SpontaneousStochasticity.Riesz
