module

public import SpontaneousStochasticity.CutoffRegularity.TranslatedData
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Homogenization.Sobolev.Foundations.CoerciveH1
import Algsuperdiff.Section4.Provider.Regularity.RootAssemblyChain
import Homogenization.Book.Ch01.Theorems.NormScaling

/-! # Gradient norms on the clipped windows

The normalized gradient norm is invariant under translation and continuous
under strong (H^1) convergence on the parent cube.
-/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Homogenization MeasureTheory Filter Set
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open SpontaneousStochasticity.Classical SpontaneousStochasticity.Gridholder
open Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal Topology

variable {d : ℕ}

/-- The gradient norm on a translated window equals the norm of the
pullback gradient on the origin-frame window. -/
theorem cutoff_normalized_gradient_pullback {m : ℤ} {y : Vec d}
    (u : H1Function (openCube y (3 ^ m))) (W : Set (Vec d)) :
    normalizedL2On (translateSet y W) (fun x => Real.sqrt (vecNormSq (u.grad x))) =
      normalizedL2On W (fun x => Real.sqrt (vecNormSq ((cutoffOriginPullback y m u).grad x))) := by
  simp only [normalizedL2On, Book.Ch01.volumeAverage_translateSet_eq_comp_addRight,
    cutoffOriginPullback_grad]

/-- Passing to an a.e. equal gradient leaves the window norm fixed. -/
theorem cutoff_normalized_gradient_eq_of_ae {Q W : Set (Vec d)} (hW : W ⊆ Q)
    {u v : H1Function Q} (h : u.grad =ᵐ[volume.restrict Q] v.grad) :
    normalizedL2On W (fun x => Real.sqrt (vecNormSq (u.grad x))) =
      normalizedL2On W (fun x => Real.sqrt (vecNormSq (v.grad x))) := by
  have he := h.filter_mono (ae_mono (Measure.restrict_mono hW le_rfl))
  unfold normalizedL2On volumeAverage
  rw [integral_congr_ae (he.mono fun _ hx => congrArg (fun z => Real.sqrt (vecNormSq z) ^ 2) hx)]

/-- Strong convergence of the gradients on the parent cube gives convergence
of the energy norms on every fixed clipped window. -/
theorem tendsto_cutoff_normalized_gradient {ι : Type*} {l : Filter ι} {Q W : Set (Vec d)}
    (hW : W ⊆ Q) {u : H1Function Q} {v : ι → H1Function Q}
    (h : Tendsto (fun i => (v i).gradToHilbertVectorL2) l (𝓝 u.gradToHilbertVectorL2)) :
    Tendsto (fun i => normalizedL2On W (fun x => Real.sqrt (vecNormSq ((v i).grad x))))
      l (𝓝 (normalizedL2On W (fun x => Real.sqrt (vecNormSq (u.grad x))))) := by
  let μ : Measure (Vec d) := volume.restrict W
  let ν : Measure (Vec d) := volume.restrict Q
  have hμ : μ ≤ ν := Measure.restrict_mono hW le_rfl
  have hμ' : μ ≤ (1 : ℝ≥0∞) • ν := by simpa only [one_smul] using hμ
  let R : Lp (HilbertVec d) 2 ν →L[ℝ] Lp (HilbertVec d) 2 μ :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ'
  have he (w : H1Function Q) :
      normalizedL2On W (fun x => Real.sqrt (vecNormSq (w.grad x))) =
        ‖R w.gradToHilbertVectorL2‖ / Real.sqrt (volume W).toReal := by
    rw [normalizedL2On_eq_toReal_eLpNorm_div ((memLp_two_sqrt_vecNormSq_grad w).mono_measure hμ),
      Lp.norm_def]
    have hcoe := (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ' w.gradToHilbertVectorL2).trans
      (w.coeFn_gradToHilbertVectorL2.filter_mono (ae_mono hμ))
    have hnorm : (fun x => ‖R w.gradToHilbertVectorL2 x‖) =ᵐ[μ]
        fun x => Real.sqrt (vecNormSq (w.grad x)) := by
      filter_upwards [hcoe] with x hx
      rw [hx]
      exact (euclideanNorm_eq_norm_ofVec (w.grad x)).symm
    rw [← eLpNorm_norm (R w.gradToHilbertVectorL2)
      (Lp.aestronglyMeasurable (R w.gradToHilbertVectorL2))]
    exact congrArg (fun t : ℝ≥0∞ => t.toReal / Real.sqrt (volume W).toReal)
      (eLpNorm_congr_ae hnorm.symm)
  simp_rw [he]
  exact ((R.continuous.tendsto _).comp h).norm.div_const _

end SpontaneousStochasticity.CutoffRegularity
