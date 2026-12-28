module

public import SpontaneousStochasticity.Scalar.TimePrimitive
public import SpontaneousStochasticity.Scalar.CutoffTesting
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Uniqueness of the weak viscous scalar on a finite horizon -/

public section

namespace SpontaneousStochasticity.Scalar

open Homogenization MeasureTheory Set TopologicalSpace
open Interfaces.Energyform Interfaces.Scalar
open scoped Distributions InnerProductSpace NNReal

/-- The time primitive of a zero-data scalar vanishes, and its derivative is
zero also at the endpoints. Assumes the cutoff and test extension
statements. -/
theorem dissipationUniquenessStmt_cond (h_cutoff : dissCutoffStmt)
    (h_test : dissTestExtensionStmt) : dissipationUniquenessStmt := by
  intro d hd gamma hg j T hT nu w D hw
  let J := Icc (0 : ℝ) (T : ℝ)
  let W := fun t : ℝ => ∫ s in (0 : ℝ)..t, w s.toNNReal
  let DW := fun t : ℝ => ∫ s in (0 : ℝ)..t, D s
  obtain ⟨hDW, h0, hW⟩ := scalar_zero_data_primitive hg j nu T w D hw
  change ContinuousOn DW J ∧ W 0 = 0 ∧ _
  refine ⟨hDW, h0, ?_⟩
  have hnonpos (t : ℝ) (ht : t ∈ J) : ⟪w t.toNNReal, W t⟫_ℝ ≤ 0 := by
    obtain ⟨_, hgrad, hweak⟩ := hW t ht
    have hmem (i : Fin d) : MemL2On (Set.univ : Set (Vec d))
        (fun x => (WithLp.ofLp (DW t x) : Vec d) i) :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp
        (DW t)).mono_measure (Measure.restrict_le_self)
    let u : H1Function (Set.univ : Set (Vec d)) :=
      ⟨W t, fun x => WithLp.ofLp (DW t x), Lp.memLp (W t), hmem, hgrad⟩
    let g (x : Vec d) := -w t.toNNReal x
    have hgl : MemL2On (Set.univ : Set (Vec d)) g := (Lp.memLp (w t.toNNReal)).neg
    have he := scalar_cutoff_nonneg_cond h_cutoff h_test hd hg j nu u g hgl (by
      intro phi
      change (∫ x, -w t.toNNReal x * phi x) = _
      simp_rw [neg_mul, integral_neg, hweak phi, neg_neg]
      rfl)
    rw [scalarInner_eq_integral, setIntegral_univ]
    have heq : (∫ x, g x * u x) = -(∫ x, w t.toNNReal x * W t x) := by
      change (∫ x, -w t.toNNReal x * W t x) = _
      simp_rw [neg_mul, integral_neg]
    linarith only [he, heq]
  have hCont : ContinuousOn W J := fun t ht => (hW t ht).1.continuousWithinAt
  have hAnt : AntitoneOn (fun t => ‖W t‖ ^ 2) J := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => 2 * ⟪W t, w t.toNNReal⟫_ℝ)
      (convex_Icc 0 (T : ℝ)) (hCont.norm.pow 2)
    · intro t ht
      exact ((hW t (interior_subset ht)).1.norm_sq).mono interior_subset
    · intro t ht
      rw [real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hnonpos t (interior_subset ht))
  have hzero : EqOn W (fun _ => 0) J := by
    intro t ht
    have h := hAnt ⟨le_rfl, T.coe_nonneg⟩ ht ht.1
    change ‖W t‖ ^ 2 ≤ ‖W 0‖ ^ 2 at h
    rw [show W 0 = 0 from h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
    have hn : ‖W t‖ = 0 := by nlinarith only [h, norm_nonneg (W t)]
    exact norm_eq_zero.mp hn
  intro t ht
  obtain ⟨hderiv, hgrad, hweak⟩ := hW t ht
  refine ⟨hderiv, hgrad, hweak, hzero ht, ?_⟩
  have hdiff := uniqueDiffOn_Icc (NNReal.coe_pos.mpr hT) t ht
  have hz : HasDerivWithinAt W 0 J t :=
    (hasDerivWithinAt_const t J (0 : ScalarL2 (Set.univ : Set (Vec d)))).congr hzero (hzero ht)
  exact (hderiv.derivWithin hdiff).symm.trans (hz.derivWithin hdiff)

/-- The difference of two energy solutions with the same datum lies in the zero-data class. -/
theorem scalar_weakOn_sub {d : ℕ} {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (T : ℝ≥0)
    {f : ScalarL2 (Set.univ : Set (Vec d))} {theta₁ theta₂ : ℝ≥0 → ScalarL2 (Set.univ : Set (Vec d))}
    {D₁ D₂ : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (h₁ : isViscousScalarOn hg j nu T f theta₁ D₁) (h₂ : isViscousScalarOn hg j nu T f theta₂ D₂) :
    isViscousScalarOn hg j nu T 0 (fun t => theta₁ t - theta₂ t) (fun s => D₁ s - D₂ s) := by
  obtain ⟨hc₁, h0₁, hG₁, hw₁⟩ := h₁
  obtain ⟨hc₂, h0₂, hG₂, hw₂⟩ := h₂
  let A (x : Vec d) := nu.1 • (1 : Mat d) + anchoredStream hg j x
  have hA : Continuous A := continuous_const.add (Resolvent.killed_anchoredStream_continuous hg j)
  refine ⟨hc₁.sub hc₂, by change theta₁ 0 - theta₂ 0 = 0; rw [h0₁, h0₂, sub_self], ⟨hG₁.1.sub hG₂.1, ?_⟩, ?_⟩
  · filter_upwards [hG₁.2, hG₂.2] with s h₁ h₂
    apply (scalar_mem_spatial_graph_iff _ _).mp
    rw [map_sub]
    exact (h1GraphClosedSubmodule (U := (Set.univ : Set (Vec d)))).toSubmodule.sub_mem
      ((scalar_mem_spatial_graph_iff _ _).mpr h₁) ((scalar_mem_spatial_graph_iff _ _).mpr h₂)
  · intro t ht phi
    let F := scalarFluxPairing A hA phi
    let P := scalarTestPairing phi
    have hi₁ := scalar_gradient_intervalIntegrable ht hG₁.1
    have hi₂ := scalar_gradient_intervalIntegrable ht hG₂.1
    have ha₁ : P (theta₁ t) = P f - ∫ s in (0 : ℝ)..(t : ℝ), F (D₁ s) := by
      simpa only [P, F, scalarTestPairing_apply, scalarFluxPairing_apply] using hw₁ t ht phi
    have ha₂ : P (theta₂ t) = P f - ∫ s in (0 : ℝ)..(t : ℝ), F (D₂ s) := by
      simpa only [P, F, scalarTestPairing_apply, scalarFluxPairing_apply] using hw₂ t ht phi
    suffices he : P (theta₁ t - theta₂ t) = P 0 -
        ∫ s in (0 : ℝ)..(t : ℝ), F (D₁ s - D₂ s) by
      simpa only [P, F, scalarTestPairing_apply, scalarFluxPairing_apply] using he
    simp only [map_sub, map_zero]
    rw [intervalIntegral.integral_sub ⟨F.integrable_comp hi₁.1, F.integrable_comp hi₁.2⟩
      ⟨F.integrable_comp hi₂.1, F.integrable_comp hi₂.2⟩, ha₁, ha₂]
    ring

end SpontaneousStochasticity.Scalar
