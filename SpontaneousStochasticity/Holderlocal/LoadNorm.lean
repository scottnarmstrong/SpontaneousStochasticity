module

public import SpontaneousStochasticity.Holderlocal.FractionalLoad
public import Homogenization.Sobolev.Fractional.CenteredCubeEuclideanL2
import SpontaneousStochasticity.FractionalCaccioppoli.LoadTranslation
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The translated load in the fractional forcing API -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ}

private noncomputable abbrev holderHalfOrder : FractionalOrder := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev holderExponentTwo : FiniteLpExponent := ⟨2, by norm_num, by norm_num⟩

private theorem kernel_sq_eq_fractional_integrand (F : Vec d → Vec d) (p : Vec d × Vec d) :
    ‖cubeEuclideanWspKernel holderHalfOrder holderExponentTwo F p‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (euclideanNorm (F p.1 - F p.2) ^ 2 /
        euclideanDist p.1 p.2 ^ ((d : ℝ) + 1)) := by
  let t := euclideanDist p.1 p.2
  have ht : 0 ≤ t := euclideanDist_nonneg _ _
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two, norm_cubeEuclideanWspKernel]
  change ENNReal.ofReal ((t ^ (-((1 : ℝ) / 2 + (d : ℝ) / (2 : ℝ≥0∞).toReal)) *
    euclideanNorm (F p.1 - F p.2)) ^ 2) = _
  rw [ENNReal.toReal_ofNat, mul_pow, ← Real.rpow_natCast (t ^ _) 2, ← Real.rpow_mul ht,
    show -((1 : ℝ) / 2 + (d : ℝ) / 2) * (2 : ℕ) = -((d : ℝ) + 1) by push_cast; ring,
    Real.rpow_neg ht]
  congr 1
  rw [div_eq_mul_inv, mul_comm]

private theorem holderlocal_field_memLp {j : ℤ} {z : Vec d} {F : Vec d → Vec d}
    (hF : ContinuousOn F (closure (openCube z ((3 : ℝ) ^ j)))) :
    MemLp (fun x => HilbertVec.ofVec (F (x + z))) 2 (normalizedCubeMeasure (originCube d j)) := by
  let U := openCube z ((3 : ℝ) ^ j)
  let μ := ENNReal.ofReal ((volume U).toReal⁻¹) • volume.restrict U
  have hU : MeasurableSet U := by
    change MeasurableSet (openCube z ((3 : ℝ) ^ j))
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball.measurableSet
  have hcomp : IsCompact (closure U) := by
    change IsCompact (closure (openCube z ((3 : ℝ) ^ j)))
    rw [Classical.closure_openCube_eq_supClosedBall _ (by positivity)]
    exact isCompact_closedBall _ _
  have hcont : ContinuousOn (fun x => HilbertVec.ofVec (F x)) (closure U) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn hF
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont
  have htop : MemLp (fun x => HilbertVec.ofVec (F x)) ⊤ (volume.restrict U) :=
    memLp_top_of_bound ((hcont.mono subset_closure).aestronglyMeasurable hU) B
      ((ae_restrict_mem hU).mono fun x hx => hB x (subset_closure hx))
  let : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (Classical.volume_openCube_side z (by positivity : 0 < (3 : ℝ) ^ j)).trans_lt
      ENNReal.ofReal_lt_top⟩
  have hp : MemLp (fun x => HilbertVec.ofVec (F x)) 2 μ :=
    (htop.mono_exponent le_top).smul_measure ENNReal.ofReal_ne_top
  exact (FractionalCaccioppoli.caccLoad_openCube_translate z j holderHalfOrder holderExponentTwo F).1.mpr hp

/-- The Hölder load provides the exact centered fractional energy and the
normalized half-order forcing bound used by the oscillation lemma. -/
theorem holderlocal_centered_load (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (z : Vec d) (β : ℝ), 0 < β → β ≤ 1 / 4 →
      ∀ F : Vec d → Vec d,
        let U := openCube z ((3 : ℝ) ^ (m + 2))
        let Q := originCube d (m + 2)
        let K := Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)
        let E := ∫⁻ p : Vec d × Vec d,
          ENNReal.ofReal (euclideanNorm (F (p.1 + z) - F (p.2 + z)) ^ 2 /
            euclideanDist p.1 p.2 ^ ((d : ℝ) + 1)) ∂Gagliardo.gagliardoCubeMeasure Q
        ContinuousOn F (closure U) → K < ⊤ →
        MemLp (fun x => HilbertVec.ofVec (F (x + z))) 2 (normalizedCubeMeasure Q) ∧
          E < ⊤ ∧ (3 : ℝ) ^ ((m : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal ≤
            C * (3 : ℝ) ^ ((1 - β) * (m : ℝ)) * K.toReal := by
  obtain ⟨C, hC, h⟩ := holderlocal_fractional_load d
  refine ⟨C, hC, ?_⟩
  intro m z β hβ hβ₁ F U Q K E hF hK
  obtain ⟨hmem, hnorm⟩ := h m z β hβ hβ₁ F hF hK
  let j := m + 2
  let Fc := fun x => F (x + z)
  have hv : volume U = ENNReal.ofReal (((3 : ℝ) ^ j) ^ d) :=
    Classical.volume_openCube_side z (by positivity)
  have he : normalizedVolumeMeasureOn U =
      ENNReal.ofReal ((volume U).toReal⁻¹) • volume.restrict U := by
    rw [normalizedVolumeMeasureOn_def, hv, ENNReal.toReal_ofReal (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity)]
  have he' : normalizedGagliardoMeasureOn U =
      (ENNReal.ofReal ((volume U).toReal⁻¹) • volume.restrict U).prod (volume.restrict U) := by
    rw [normalizedGagliardoMeasureOn_def, he]
  obtain ⟨_, hmem', hnorm'⟩ :=
    FractionalCaccioppoli.caccLoad_openCube_translate z j holderHalfOrder holderExponentTwo F
  have hfc : MemCubeEuclideanWsp Q holderHalfOrder holderExponentTwo Fc := hmem'.mpr (he' ▸ hmem)
  have hEu : cubeEuclideanWspESeminorm Q holderHalfOrder holderExponentTwo Fc =
      E ^ ((2 : ℝ)⁻¹) := by
    rw [cubeEuclideanWspESeminorm_eq_lintegral _ _ _ _ (MemCubeEuclideanWsp.aestronglyMeasurable hfc)]
    change (∫⁻ p, ‖cubeEuclideanWspKernel holderHalfOrder holderExponentTwo Fc p‖ₑ ^
      (2 : ℝ) ∂Gagliardo.gagliardoCubeMeasure Q) ^ (1 / (2 : ℝ)) = _
    simp_rw [kernel_sq_eq_fractional_integrand]
    rw [one_div]
  have hE : E < ⊤ := by
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by norm_num)] at hEu
    exact (MemCubeEuclideanWsp.eSeminorm_lt_top hfc).ne hEu
  refine ⟨holderlocal_field_memLp hF, hE, ?_⟩
  have hn : ENNReal.ofReal ((3 : ℝ) ^ ((m : ℝ) / 2)) * (E ^ ((2 : ℝ)⁻¹)) ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) * K := by
    rw [← hEu, hnorm', ← he']
    exact hnorm
  have ht : ENNReal.ofReal (C * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) * K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.ne
  have hout := ENNReal.toReal_mono ht hn
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (3 : ℝ) ^ ((m : ℝ) / 2)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ C * (3 : ℝ) ^ ((1 - β) * (m : ℝ)))] using hout

end SpontaneousStochasticity.Holderlocal
