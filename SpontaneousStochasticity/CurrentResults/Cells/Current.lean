module

public import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
public import SpontaneousStochasticity.Gauge.Cutoff
public import Homogenization.Sobolev.H1.Translation
import SpontaneousStochasticity.Cellpair.CurrentPairing
import SpontaneousStochasticity.Gauge.Covariance
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeNullLagrangian
import Homogenization.Sobolev.H1.BasicLemmas

/-! # Pullback of a weak current under translation and a change of stream anchor -/

public section

namespace SpontaneousStochasticity.CurrentResults.Cells

open Homogenization MeasureTheory TopologicalSpace
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open scoped Distributions ENNReal

variable {d : ℕ} (U : Opens (Vec d)) (z : Vec d)

/-- Translation of an open domain by a vector. -/
@[expose] def translated : Opens (Vec d) :=
  ⟨translateSet z U, by
    rw [← preimage_subRight_eq_translateSet]
    exact U.isOpen.preimage (continuous_id.sub continuous_const)⟩

/-- Translated tests identify the source of the pulled-back vector field. -/
theorem integral_translate_test (j : CurrentWithDivergence (translated U z))
    (w : H10Function (U : Set (Vec d))) :
    (∫ x in (U : Set (Vec d)), vecDot (fun i => j.1.1 (x + z) i) (w.toH1Function.grad x)) =
      ∫ x in (U : Set (Vec d)), j.1.2 (x + z) * w.toH1Function.toFun x := by
  have h := Cellpair.integral_cellpair_current_test j (w.translate z)
  change (∫ x in translateSet z U, vecDot (fun i => j.1.1 x i) (w.toH1Function.grad (x - z))) =
    ∫ x in translateSet z U, j.1.2 x * w.toH1Function.toFun (x - z) at h
  rw [← setIntegral_comp_addRight_translateSet, ← setIntegral_comp_addRight_translateSet] at h
  simpa only [add_sub_cancel_right] using h

/-- Subtracting a constant skew matrix times an arbitrary Sobolev gradient
preserves the pulled-back negative divergence. -/
theorem exists_corrected_current [IsFiniteMeasure (volumeMeasureOn (U : Set (Vec d)))]
    (j : CurrentWithDivergence (translated U z)) (v : H1Function (U : Set (Vec d)))
    (c : Mat d) (hc : matTranspose c = -c) :
    ∃ J : CurrentWithDivergence U,
      (⇑J.1.1 =ᵐ[volume.restrict (U : Set (Vec d))]
        fun x => j.1.1 (x + z) - WithLp.toLp 2 (matVecMul c (v.grad x))) ∧
      (⇑J.1.2 =ᵐ[volume.restrict (U : Set (Vec d))] fun x => j.1.2 (x + z)) := by
  let μ := volume.restrict (U : Set (Vec d))
  let F (x : Vec d) : Vec d := fun i => j.1.1 (x + z) i
  let G (x : Vec d) := matVecMul c (v.grad x)
  let W (x : Vec d) := j.1.2 (x + z)
  have ht := measurePreserving_addRight_restrict_translateSet z (U : Set (Vec d))
  have hF : MemVectorL2 (U : Set (Vec d)) F :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp'
      ((Lp.memLp j.1.1).comp_measurePreserving ht)
  have hG : MemVectorL2 (U : Set (Vec d)) G :=
    memVectorL2_matVecMul_const c v.grad_memVectorL2
  have hs : IsSolenoidalOn (U : Set (Vec d)) G :=
    isSolenoidalOn_matVecMul_of_isPotentialOn_of_transpose_eq_neg U.isOpen hc ⟨v, rfl⟩
  have hJ : MemLp (fun x => WithLp.toLp 2 (F x - G x)) 2 μ :=
    memHilbertVectorL2_hilbertifyVecField (hF.sub hG)
  have hW : MemLp W 2 μ := (Lp.memLp j.1.2).comp_measurePreserving ht
  let A := hJ.toLp _
  let B := hW.toLp _
  refine ⟨⟨(A, B), ?_⟩, hJ.coeFn_toLp, hW.coeFn_toLp⟩
  intro φ
  let w := H10Function.ofContDiff U.isOpen φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  have hleft : (∫ x in (U : Set (Vec d)), ∑ i, A x i * fderiv ℝ (⇑φ) x (basisVec i)) =
      ∫ x in (U : Set (Vec d)), vecDot (F x) (w.toH1Function.grad x) -
        vecDot (G x) (w.toH1Function.grad x) := by
    apply integral_congr_ae
    filter_upwards [hJ.coeFn_toLp] with x hx
    change A x = WithLp.toLp 2 (F x - G x) at hx
    rw [hx]
    change vecDot (F x - G x) (w.toH1Function.grad x) = _
    rw [sub_eq_add_neg, vecDot_add_left, vecDot_neg_left, sub_eq_add_neg]
  rw [hleft, integral_sub (h10FluxIntegrable_of_memVectorL2 hF w)
    (h10FluxIntegrable_of_memVectorL2 hG w), hs w, sub_zero]
  refine (integral_translate_test U z j w).trans ?_
  apply integral_congr_ae
  filter_upwards [hW.coeFn_toLp] with x hx
  exact congrArg (fun r => r * φ x) hx.symm

private theorem eLpNorm_translate {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (f : Vec d → E) :
    eLpNorm (fun x => f (x + z)) 2 (volume.restrict (U : Set (Vec d))) =
      eLpNorm f 2 (volume.restrict (translateSet z U)) := by
  rw [← (measurePreserving_addRight_restrict_translateSet z (U : Set (Vec d))).map_eq]
  exact ((MeasurableEquiv.addRight z).measurableEmbedding.eLpNorm_map_measure (g := f) (p := 2)).symm

open scoped Matrix.Norms.Elementwise

/-- Under translation the anchor correction cancels in the residual, so both
the energy and the norm of the negative divergence are preserved. -/
theorem exists_pullback [IsFiniteMeasure (volumeMeasureOn (U : Set (Vec d)))]
    {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (ν : {t : ℝ // 0 < t}) (v : H1Function (translateSet z U))
    (j : CurrentWithDivergence (translated U z)) :
    ∃ J : CurrentWithDivergence U,
      currentEnergy hg (Gauge.translateOmegaReg z k) ν (H1Function.untranslate z v) J =
        currentEnergy hg k ν v j ∧ ‖J.1.2‖ = ‖j.1.2‖ := by
  let c : Mat d := ∑' n : ℕ, (k.1 ((n : ℤ) + 1) z - k.1 ((n : ℤ) + 1) 0)
  obtain ⟨hc, ht⟩ := Gauge.anchoredStream_translate_omegaReg hg k z
  obtain ⟨J, hJ, hW⟩ := exists_corrected_current U z j (H1Function.untranslate z v) c hc
  have hr : currentResidual hg (Gauge.translateOmegaReg z k) (H1Function.untranslate z v) J
      =ᵐ[volume.restrict (U : Set (Vec d))] fun x => currentResidual hg k v j (x + z) := by
    filter_upwards [hJ] with x hx
    simp only [currentResidual, hx, ht, H1Function.untranslate_grad, sub_matVecMul,
      WithLp.toLp_sub, c, sub_sub_sub_cancel_right]
  have hv := eLpNorm_translate U z (fun x => WithLp.toLp 2 (v.grad x))
  refine ⟨J, ?_, ?_⟩
  · simp only [currentEnergy, H1Function.untranslate_grad]
    rw [hv, eLpNorm_congr_ae hr, eLpNorm_translate U z (currentResidual hg k v j)]
    rfl
  · rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hW, eLpNorm_translate U z (⇑j.1.2)]
    rfl

end SpontaneousStochasticity.CurrentResults.Cells
