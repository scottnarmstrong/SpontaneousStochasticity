module

public import SpontaneousStochasticity.Scalar.TimeIntegrals
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The time primitive of a zero-data weak scalar -/

public section

namespace SpontaneousStochasticity.Scalar

open Filter Homogenization MeasureTheory Set TopologicalSpace
open Interfaces.Scalar
open scoped Distributions NNReal Topology

/-- The spatial weak-gradient relation is preserved by time integration on each
subinterval of a finite horizon. -/
theorem scalar_primitive_weakGradient {d : ℕ} (T t : ℝ≥0) (ht : t ≤ T)
    (w : ℝ≥0 → ScalarL2 (Set.univ : Set (Vec d)))
    (D : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hw : IntervalIntegrable (fun s : ℝ => w s.toNNReal) volume 0 (t : ℝ))
    (hD : isScalarSpatialGradientOn T w D) :
    HasWeakGradientOn Set.univ (⇑(∫ s in (0 : ℝ)..(t : ℝ), w s.toNNReal))
      (fun x => WithLp.ofLp ((∫ s in (0 : ℝ)..(t : ℝ), D s) x)) := by
  let R := (scalarGradientRestrict (d := d)).toLinearIsometry.toContinuousLinearMap
  let B (s : ℝ) := (w s.toNNReal, R (D s))
  have hDi := scalar_gradient_intervalIntegrable ht hD.1
  have hRi : IntervalIntegrable (fun s => R (D s)) volume 0 (t : ℝ) := ⟨R.integrable_comp hDi.1, R.integrable_comp hDi.2⟩
  have hBi : IntervalIntegrable B volume 0 (t : ℝ) := ⟨hw.1.prodMk hRi.1, hw.2.prodMk hRi.2⟩
  let z := ∫ s in (0 : ℝ)..(t : ℝ), B s
  have hfst : z.1 = ∫ s in (0 : ℝ)..(t : ℝ), w s.toNNReal :=
    ((ContinuousLinearMap.fst ℝ _ _).intervalIntegral_comp_comm hBi).symm
  have hsnd : z.2 = R (∫ s in (0 : ℝ)..(t : ℝ), D s) := by
    change (ContinuousLinearMap.snd ℝ _ _) z = _
    rw [← R.intervalIntegral_comp_comm hDi]
    exact ((ContinuousLinearMap.snd ℝ _ _).intervalIntegral_comp_comm hBi).symm
  apply (scalar_mem_spatial_graph_iff _ _).mp
  change ((∫ s in (0 : ℝ)..(t : ℝ), w s.toNNReal), R (∫ s in (0 : ℝ)..(t : ℝ), D s)) ∈ _
  rw [← hfst, ← hsnd]
  change z ∈ h1GraphClosedSubmodule
  rw [mem_h1GraphClosedSubmodule_iff]
  intro i phi
  rw [← (h1WeakConstraintCLM i phi).intervalIntegral_comp_comm hBi,
    intervalIntegral.integral_of_le t.coe_nonneg, integral_Ioc_eq_integral_Ioo]
  have h : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)), h1WeakConstraintCLM i phi (B s) = 0 := by
    apply ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right (NNReal.coe_le_coe.mpr ht)) le_rfl)
    filter_upwards [hD.2] with s hs
    exact (mem_h1GraphClosedSubmodule_iff _).mp ((scalar_mem_spatial_graph_iff _ _).mpr hs) i phi
  simpa only [integral_zero] using integral_congr_ae h

/-- The time primitive has the integrated spatial gradient and solves the weak
elliptic equation with source given by the derivative in time. -/
theorem scalar_zero_data_primitive {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (T : ℝ≥0)
    (w : ℝ≥0 → ScalarL2 (Set.univ : Set (Vec d)))
    (D : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hw : isViscousScalarOn hg j nu T 0 w D) :
    let J := Icc (0 : ℝ) (T : ℝ)
    let W := fun t : ℝ => ∫ s in (0 : ℝ)..t, w s.toNNReal
    let DW := fun t : ℝ => ∫ s in (0 : ℝ)..t, D s
    ContinuousOn DW J ∧ W 0 = 0 ∧
      ∀ t ∈ J,
        HasDerivWithinAt W (w t.toNNReal) J t ∧
        HasWeakGradientOn Set.univ (⇑(W t)) (fun x => WithLp.ofLp (DW t x)) ∧
        ∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
          (∫ x, w t.toNNReal x * phi x) =
            -(∫ x, vecDot
              (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (WithLp.ofLp (DW t x)))
              (fun i => fderiv ℝ (⇑phi) x (basisVec i))) := by
  let J := Icc (0 : ℝ) (T : ℝ)
  let W := fun t : ℝ => ∫ s in (0 : ℝ)..t, w s.toNNReal
  let DW := fun t : ℝ => ∫ s in (0 : ℝ)..t, D s
  let A (x : Vec d) := nu.1 • (1 : Mat d) + anchoredStream hg j x
  have hA : Continuous A := continuous_const.add (Resolvent.killed_anchoredStream_continuous hg j)
  obtain ⟨hcont, h0, hGrad, hweak⟩ := hw
  have hiD : IntervalIntegrable D volume 0 (T : ℝ) := scalar_gradient_intervalIntegrable le_rfl hGrad.1
  have hWcont : ContinuousOn (fun s : ℝ => w s.toNNReal) J :=
    hcont.comp continuous_real_toNNReal.continuousOn (fun s hs =>
      ⟨zero_le, by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hs.2⟩)
  change ContinuousOn DW J ∧ W 0 = 0 ∧ _
  refine ⟨?_, intervalIntegral.integral_same, ?_⟩
  · have hJ : uIcc (0 : ℝ) (T : ℝ) = J := uIcc_of_le T.coe_nonneg
    simpa only [hJ] using intervalIntegral.continuousOn_primitive_interval' hiD left_mem_uIcc
  · intro t ht
    have htT : t.toNNReal ≤ T := by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal ht.2
    have he : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
    have hiw : IntervalIntegrable (fun s : ℝ => w s.toNNReal) volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact hWcont.mono (Icc_subset_Icc_right ht.2)
    have hi : IntervalIntegrable D volume 0 t := he ▸ scalar_gradient_intervalIntegrable htT hGrad.1
    have hFact : Fact (t ∈ Icc (0 : ℝ) (T : ℝ)) := ⟨ht⟩
    refine ⟨?_, ?_, ?_⟩
    · exact intervalIntegral.integral_hasDerivWithinAt_right hiw (s := J) (t := J)
        (hWcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hWcont t ht)
    · simpa only [W, DW, he] using scalar_primitive_weakGradient T t.toNNReal htT w D
        (he.symm ▸ hiw) hGrad
    · intro phi
      let F := scalarFluxPairing A hA phi
      have h := hweak t.toNNReal htT phi
      have h0Int : (∫ x : Vec d, (0 : ScalarL2 (Set.univ : Set (Vec d))) x * phi x) = 0 := by
        rw [← scalarTestPairing_apply, map_zero]
      rw [h0Int, zero_sub, he] at h
      rw [← scalarFluxPairing_apply A hA, ← F.intervalIntegral_comp_comm hi]
      simpa only [F, scalarFluxPairing_apply] using h

end SpontaneousStochasticity.Scalar
