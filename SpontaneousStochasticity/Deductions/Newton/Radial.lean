module

public import SpontaneousStochasticity.Newton.CubeBounds
import SpontaneousStochasticity.Newton.Radial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral

/-! # Radial integration on balls and annuli -/

public section

open Homogenization MeasureTheory WithLp Set Metric
open SpontaneousStochasticity.Newton

namespace SpontaneousStochasticity.Deductions.Newton

variable {d : ℕ}

/-- A radial integral on a subset of a translated radial region is bounded by
the integral on the whole region. -/
theorem radial_subset (x : Vec d) (S : Set (Vec d))
    (T : Set (EuclideanSpace ℝ (Fin d))) (hT : MeasurableSet T) (p : ℝ)
    (hS : ∀ y ∈ S, (toLp 2 (y - x) : EuclideanSpace ℝ (Fin d)) ∈ T)
    (hi : IntegrableOn (fun w : EuclideanSpace ℝ (Fin d) => ‖w‖ ^ p) T) :
    IntegrableOn (fun y : Vec d => ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ ^ p) S ∧
      (∫ y in S, ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ ^ p) ≤
        ∫ w in T, ‖w‖ ^ p := by
  let e : Vec d ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (MeasurableEquiv.subRight x).trans (MeasurableEquiv.toLp 2 (Vec d))
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin d)).comp (measurePreserving_sub_right volume x)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun w => ‖w‖ ^ p
  have hnorm (y : Vec d) :
      ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ = ‖e y‖ :=
    norm_sub_rev (toLp 2 x : EuclideanSpace ℝ (Fin d)) (toLp 2 y)
  simp_rw [hnorm]
  have hpre : MeasurableSet (e ⁻¹' T) := e.measurable hT
  have hcomp : (e ⁻¹' T).indicator (f ∘ e) = T.indicator f ∘ e := by
    funext y
    rfl
  have hfi : IntegrableOn (f ∘ e) (e ⁻¹' T) := by
    rw [← integrable_indicator_iff hpre, hcomp]
    exact he.integrable_comp_of_integrable ((integrable_indicator_iff hT).2 hi)
  have hsub : S ⊆ e ⁻¹' T := hS
  refine ⟨hfi.mono_set hsub, ?_⟩
  calc
    (∫ y in S, f (e y)) ≤ ∫ y in e ⁻¹' T, f (e y) :=
      setIntegral_mono_set hfi (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)
        (Filter.Eventually.of_forall hsub)
    _ = ∫ w in T, f w := by
      change (∫ y in e ⁻¹' T, (f ∘ e) y) = _
      rw [← integral_indicator hpre, ← integral_indicator hT]
      exact (congrArg (fun g : Vec d → ℝ => ∫ y, g y) hcomp).trans
        (he.integral_comp e.measurableEmbedding _)

/-- The absolute kernel majorant integrates to the radius times the sphere area. -/
theorem near_radial_bound (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (x : Vec d) (S : Set (Vec d))
    (hS : ∀ y ∈ S, ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ < R) :
    IntegrableOn (fun y : Vec d => ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ ^ ((1 : ℝ) - d)) S ∧
      (∫ y in S, ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ ^ ((1 : ℝ) - d)) ≤
        newtonSphereArea d * R := by
  have hi := newton_radial_integrable hd (R := R) (s := 0) zero_lt_one
  have hI := newton_radial_integral hd (s := 0) zero_lt_one hR
  simp only [sub_zero, Real.rpow_one, div_one] at hi hI
  refine (radial_subset x S (ball 0 R) measurableSet_ball _ ?_ hi).imp_right (fun h => h.trans_eq hI)
  intro y hy
  exact mem_ball_zero_iff.mpr ((norm_sub_rev (toLp 2 x : EuclideanSpace ℝ (Fin d)) (toLp 2 y)) ▸ hS y hy)

/-- The inverse dimension power integrates on an annulus to the logarithm of
the ratio of the radii, times the sphere area. -/
theorem annular_radial_integral (hd : 0 < d) {l R : ℝ} (hl : 0 < l) (hR : 0 < R) :
    let T : Set (EuclideanSpace ℝ (Fin d)) := {w | ‖w‖ ∈ Ico l R}
    IntegrableOn (fun w : EuclideanSpace ℝ (Fin d) => ‖w‖ ^ (-(d : ℝ))) T ∧
      (∫ w in T, ‖w‖ ^ (-(d : ℝ))) = newtonSphereArea d * max 0 (Real.log (R / l)) := by
  dsimp only
  by_cases h : l < R
  · let T : Set (EuclideanSpace ℝ (Fin d)) := {w | ‖w‖ ∈ Ico l R}
    let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R ∩ {w | l ≤ ‖w‖}
    let g : ℝ → ℝ := fun t => t ^ (-(d : ℝ))
    have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    have hc : ContinuousOn (fun w : EuclideanSpace ℝ (Fin d) => g ‖w‖) K := by
      apply continuousOn_of_forall_continuousAt
      intro w hw
      exact continuous_norm.continuousAt.rpow_const (Or.inl (hl.trans_le hw.2).ne')
    refine ⟨(hc.integrableOn_compact hK).mono_set ?_, ?_⟩
    · intro w hw
      exact ⟨mem_closedBall_zero_iff.mpr hw.2.le, hw.1⟩
    let : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
    have hT : MeasurableSet T := measurable_norm measurableSet_Ico
    change (∫ w in T, g ‖w‖) = _
    calc
      _ = ∫ w : EuclideanSpace ℝ (Fin d), (Ico l R).indicator g ‖w‖ := by
        rw [← integral_indicator hT]
        rfl
      _ = newtonSphereArea d * (∫ t in Ioi (0 : ℝ), t ^ (d - 1) * (Ico l R).indicator g t) := by
        rw [integral_fun_norm_addHaar volume (indicator (Ico l R) g)]
        simp [newtonSphereArea, nsmul_eq_mul, smul_eq_mul, mul_assoc]
      _ = newtonSphereArea d * (∫ t in Ico l R, t⁻¹) := by
        congr 1
        have hsub : Ico l R ⊆ Ioi 0 := fun t ht => hl.trans_le ht.1
        conv_rhs =>
          rw [← inter_eq_left.mpr hsub, ← Measure.restrict_restrict measurableSet_Ico,
            ← integral_indicator measurableSet_Ico]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        by_cases ht' : t ∈ Ico l R
        · simp only [indicator_of_mem ht', g]
          rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht]
          rw [Nat.cast_sub hd]; norm_num only [Nat.cast_succ, Nat.cast_zero, zero_add]; rw [show (d : ℝ) - 1 + -(d : ℝ) = -1 by ring, Real.rpow_neg_one]
        · simp only [indicator_of_notMem ht', mul_zero]
      _ = _ := by
        rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le h.le,
          integral_inv (by rw [uIcc_of_le h.le]; exact fun hz => hl.not_ge hz.1),
          max_eq_right (Real.log_nonneg ((one_le_div hl).2 h.le))]
  · have hT : {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ Ico l R} = ∅ := by
      ext w
      exact ⟨fun hw => (h (hw.1.trans_lt hw.2)).elim, False.elim⟩
    rw [hT, setIntegral_empty, max_eq_left
      (Real.log_nonpos (div_pos hR hl).le ((div_le_one hl).2 (le_of_not_gt h)))]
    exact ⟨integrableOn_empty, by simp⟩

end SpontaneousStochasticity.Deductions.Newton
