module

public import MarkovProcess.Feller.Semigroup
public import MarkovProcess.Path.Shift
import MarkovProcess.Restart.ConditionalMarkov
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import SpontaneousStochasticity.Deductions.Particles.Tensors
public import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.DenseRestrictionIntegral

/-! # Continuity of expectations of future cylinder functions -/

public section

namespace SpontaneousStochasticity.Deductions.Particles

open Filter MarkovProcess MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ZeroAtInfty BoundedContinuousFunction ProbabilityTheory

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space S]

variable (Q : Kernel S (ContinuousPath S)) [IsMarkovKernel Q]
  (K : SubMarkovKernelSemigroup S) (hK : K.IsFellerKernelSemigroup)
  (hM : ∀ t x, (Q x).map (ContinuousPath.eval t) = K t x)
  (hR : ∀ x t (A : Set (ContinuousPath S)),
    MeasurableSet[ContinuousPath.canonicalFiltration t] A →
      ((Q x).restrict A).map (ContinuousPath.shift t) =
        Q.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable ∘ₘ
          (Q x).restrict A)

include hR in
omit [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space S] in
private theorem weighted_restart (x : S) (t : ℝ≥0) (f : C₀(S, ℝ))
    (G : ContinuousPath S →ᵇ ℝ) :
    (∫ w, f (w t) * G (ContinuousPath.shift t w) ∂Q x) =
      ∫ w, f (w t) * (∫ u, G u ∂Q (w t)) ∂Q x := by
  let μ := Q x
  let F : ContinuousPath S →ᵇ ℝ := f.toBCF.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩
  let H : ContinuousPath S →ᵇ ℝ := G.compContinuous ⟨ContinuousPath.shift t,
    ContinuousPath.continuous_shift.comp (continuous_const.prodMk continuous_id)⟩
  have hf : StronglyMeasurable[ContinuousPath.canonicalFiltration t] (fun w : ContinuousPath S => f (w t)) :=
    (f.continuous.measurable.comp (ContinuousPath.measurable_coordinateProcess_canonicalFiltration t)).stronglyMeasurable
  have hFH : Integrable (fun w => f (w t) * G (ContinuousPath.shift t w)) μ := (F * H).integrable _
  have hH : Integrable (fun w => G (ContinuousPath.shift t w)) μ := H.integrable _
  have hce := ContinuousPath.condExp_shift_ae_eq_integral_pathKernel_of_restrict_map
    Q x t (hR x t) G G.continuous.stronglyMeasurable ‖G‖ G.norm_coe_le_norm
  have hp := condExp_mul_of_stronglyMeasurable_left hf hFH hH
  calc
    _ = ∫ w, μ[fun w => f (w t) * G (ContinuousPath.shift t w) | ContinuousPath.canonicalFiltration t] w ∂μ :=
      (integral_condExp (ContinuousPath.canonicalFiltration.le t)).symm
    _ = _ := integral_congr_ae (hp.trans (hce.mono fun w hw => congrArg (f (w t) * ·) hw))

private noncomputable def cylinder {I : Type*} [Fintype I] (t : I → ℝ≥0) (f : I → C₀(S, ℝ)) :
    ContinuousPath S →ᵇ ℝ :=
  (tensor f).toBCF.compContinuous ⟨fun w i => w (t i),
    continuous_pi fun i => ContinuousPath.continuous_eval (t i)⟩

omit [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space S] in
private theorem cylinder_apply {I : Type*} [Fintype I] (t : I → ℝ≥0) (f : I → C₀(S, ℝ))
    (w : ContinuousPath S) : cylinder t f w = ∏ i, f i (w (t i)) := by
  change tensor f (fun i => w (t i)) = _
  exact tensor_apply _ _

include hK hM hR in
omit [SecondCountableTopology S] in
/-- The expected value of a nonempty ordered product of future tests is a C₀ function,
obtained by applying the one-time Feller operators backwards. -/
private theorem ordered_expectation (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t)
    (f : Fin (n + 1) → C₀(S, ℝ)) :
    ∃ g : C₀(S, ℝ), ∀ x, (∫ w, cylinder t f w ∂Q x) = g x := by
  induction n with
  | zero =>
    refine ⟨K.c0Operator hK.mapsC0 (t 0) (f 0), fun x => ?_⟩
    have he (w : ContinuousPath S) : cylinder t f w = f 0 (w (t 0)) := by
      rw [cylinder_apply]
      exact Fin.prod_univ_one _
    simp only [he, SubMarkovKernelSemigroup.c0Operator_apply, kernelIntegral, ← hM]
    exact (integral_map (ContinuousPath.continuous_eval (t 0)).measurable.aemeasurable
      (f 0).continuous.aestronglyMeasurable).symm
  | succ n ih =>
    let r : Fin (n + 1) → ℝ≥0 := fun i => t i.succ - t 0
    have hr : Monotone r := fun i j hij => tsub_le_tsub_right (ht (Fin.succ_le_succ_iff.mpr hij)) _
    obtain ⟨g, hg⟩ := ih r hr (Fin.tail f)
    refine ⟨K.c0Operator hK.mapsC0 (t 0) (f 0 * g), fun x => ?_⟩
    have he (w : ContinuousPath S) : cylinder t f w =
        f 0 (w (t 0)) * cylinder r (Fin.tail f) (ContinuousPath.shift (t 0) w) := by
      rw [cylinder_apply, Fin.prod_univ_succ, cylinder_apply]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp only [Fin.tail, ContinuousPath.shift_apply, r, add_tsub_cancel_of_le (ht (Fin.zero_le _))]
    simp_rw [he]
    rw [weighted_restart Q hR]
    simp_rw [hg]
    rw [SubMarkovKernelSemigroup.c0Operator_apply, kernelIntegral, ← hM]
    exact (integral_map (ContinuousPath.continuous_eval (t 0)).measurable.aemeasurable
      (f 0 * g).continuous.aestronglyMeasurable).symm

include hK hM hR in
omit [SecondCountableTopology S] in
private theorem finite_ordered_expectation (m : ℕ) (t : Fin m → ℝ≥0) (ht : Monotone t)
    (f : Fin m → C₀(S, ℝ)) : Continuous (fun x => ∫ w, cylinder t f w ∂Q x) := by
  cases m with
  | zero => simp [cylinder_apply, integral_const, probReal_univ, continuous_const]
  | succ n =>
    obtain ⟨g, hg⟩ := ordered_expectation Q K hK hM hR n t ht f
    simp_rw [hg]
    exact g.continuous

include hK hM hR in
omit [SecondCountableTopology S] in
private theorem tensor_expectation (J : Finset DenseTime) (f : J → C₀(S, ℝ)) :
    Continuous (fun x => ∫ w, tensor f (J.restrict (ContinuousPath.denseRestriction w)) ∂Q x) := by
  let e := J.orderIsoOfFin rfl
  let t (i : Fin J.card) : ℝ≥0 := DenseTime.castOrderEmbedding (e i)
  have ht : Monotone t := DenseTime.castOrderEmbedding.monotone.comp e.monotone
  have he (w : ContinuousPath S) : tensor f (J.restrict (ContinuousPath.denseRestriction w)) =
      cylinder t (fun i => f (e i)) w := by
    rw [tensor_apply, cylinder_apply]
    exact (Fintype.prod_equiv e.toEquiv _ _ fun i => rfl).symm
  simp_rw [he]
  exact finite_ordered_expectation Q K hK hM hR J.card t ht _

include hK hM hR in
omit [SecondCountableTopology S] in
private theorem span_expectation (J : Finset DenseTime) (f : C₀(J → S, ℝ)) (hf : f ∈ tensorSpan) :
    Continuous (fun x => ∫ w, f (J.restrict (ContinuousPath.denseRestriction w)) ∂Q x) := by
  let E (w : ContinuousPath S) := J.restrict (ContinuousPath.denseRestriction w)
  have hE : Continuous E := continuous_pi fun j => ContinuousPath.continuous_eval (DenseTime.castOrderEmbedding j)
  let G (g : C₀(J → S, ℝ)) := g.toBCF.compContinuous ⟨E, hE⟩
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨a, rfl⟩ := hf; exact tensor_expectation Q K hK hM hR J a
  | zero => simp only [ZeroAtInftyContinuousMap.zero_apply, integral_zero]; exact continuous_const
  | add f g _ _ hf hg =>
    have he (x : S) : (∫ w, (f + g) (E w) ∂Q x) = (∫ w, f (E w) ∂Q x) + ∫ w, g (E w) ∂Q x := by
      have hfI : Integrable (fun w => f (E w)) (Q x) := (G f).integrable _
      have hgI : Integrable (fun w => g (E w)) (Q x) := (G g).integrable _
      exact integral_add hfI hgI
    change Continuous (fun x => ∫ w, (f + g) (E w) ∂Q x)
    simp_rw [he]
    exact hf.add hg
  | smul a f _ hf =>
    have he (x : S) : (∫ w, (a • f) (E w) ∂Q x) = a • ∫ w, f (E w) ∂Q x := integral_smul a _
    change Continuous (fun x => ∫ w, (a • f) (E w) ∂Q x)
    simp_rw [he]
    exact ((continuous_const (y := a)).smul hf).congr (fun _ => rfl)

include hK hM hR in
omit [SecondCountableTopology S] in
/-- Finite dense-time cylinder expectations are continuous by tensor density and contraction. -/
theorem continuous_cylinder_expectation (J : Finset DenseTime) (f : C₀(J → S, ℝ)) :
    Continuous (fun x => ∫ w, f (J.restrict (ContinuousPath.denseRestriction w)) ∂Q x) := by
  let E (w : ContinuousPath S) := J.restrict (ContinuousPath.denseRestriction w)
  have hE : Continuous E := continuous_pi fun j => ContinuousPath.continuous_eval (DenseTime.castOrderEmbedding j)
  let G (g : C₀(J → S, ℝ)) := g.toBCF.compContinuous ⟨E, hE⟩
  let F (g : C₀(J → S, ℝ)) (x : S) := ∫ w, g (E w) ∂Q x
  have hcontract (g : C₀(J → S, ℝ)) (x : S) : ‖F f x - F g x‖ ≤ ‖f - g‖ := by
    have hfI : Integrable (fun w => f (E w)) (Q x) := (G f).integrable _
    have hgI : Integrable (fun w => g (E w)) (Q x) := (G g).integrable _
    change ‖(∫ w, f (E w) ∂Q x) - ∫ w, g (E w) ∂Q x‖ ≤ _
    rw [← integral_sub hfI hgI]
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := Q x) (f := fun w => f (E w) - g (E w))
        (C := ‖f-g‖) (ae_of_all _ fun w => (f-g).toBCF.norm_coe_le_norm (E w))
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg, hn⟩ := exists_tensorSpan_near f (show 0 < ε / 3 by positivity)
  have hn' : ‖f - g‖ < ε / 3 := by rwa [norm_sub_rev]
  have hcont := span_expectation Q K hK hM hR J g hg
  filter_upwards [Metric.tendsto_nhds.mp (hcont.tendsto x) (ε / 3) (by positivity)] with y hy
  change dist (F f y) (F f x) < ε
  change dist (F g y) (F g x) < ε / 3 at hy
  rw [dist_eq_norm] at hy ⊢
  calc
    ‖F f y - F f x‖ ≤ ‖F f y - F g y‖ + ‖F g y - F g x‖ + ‖F g x - F f x‖ := by
      rw [show F f y - F f x = (F f y - F g y + (F g y - F g x)) + (F g x - F f x) by ring]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by rw [norm_sub_rev (F g x)]; linarith [hcontract g x, hcontract g y, hn']

end SpontaneousStochasticity.Deductions.Particles
