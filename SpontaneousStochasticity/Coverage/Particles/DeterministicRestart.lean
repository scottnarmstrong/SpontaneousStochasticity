module

public import SpontaneousStochasticity.Coverage.Particles.Transition
public import MarkovProcess.Path.Shift
import SpontaneousStochasticity.Coverage.Particles.ProductMeasure
import Mathlib.Probability.Kernel.Composition.Prod

/-! # Deterministic restart for the product of path families -/

public section

namespace SpontaneousStochasticity.Coverage

open MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S] [SecondCountableTopology (ContinuousPath S)]

private def particlePast (t : ℝ≥0) (w : ContinuousPath S) (s : Iic t) : S := w s.1

omit [SecondCountableTopology S] [SecondCountableTopology (ContinuousPath S)] in
private theorem particlePast_measurable (t : ℝ≥0) :
    Measurable[ContinuousPath.canonicalFiltration t] (particlePast (S := S) t) := by
  apply Measurable.of_comap_le
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup_le fun s => le_iSup_of_le s le_rfl

private def particlesPast {n : ℕ} (t : ℝ≥0) (w : ContinuousPath (Fin n → S))
    (i : Fin n) (s : Iic t) : S := w s.1 i

omit [SecondCountableTopology (ContinuousPath S)] in
private theorem particlesPast_le {n : ℕ} (t : ℝ≥0) :
    ContinuousPath.canonicalFiltration (alpha := Fin n → S) t ≤
      MeasurableSpace.comap (particlesPast (S := S) (n := n) t) inferInstance := by
  refine iSup_le fun (s : Iic t) => ?_
  have h : Measurable (fun (h : Fin n → Iic t → S) i => h i s) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply s).comp (measurable_pi_apply i)
  change MeasurableSpace.comap ((fun (z : Fin n → Iic t → S) i => z i s) ∘ particlesPast t)
    (MeasurableSpace.pi) ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono h.comap_le

private noncomputable def particlePastKernel
    (Q : Kernel S (ContinuousPath S)) (t : ℝ≥0) :
    Kernel (ContinuousPath S) ((Iic t → S) × ContinuousPath S) :=
  Kernel.deterministic (particlePast t)
    ((particlePast_measurable t).mono (ContinuousPath.canonicalFiltration.le t) le_rfl) ×ₖ
      Q.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable

private local instance (Q : Kernel S (ContinuousPath S)) [IsMarkovKernel Q] (t : ℝ≥0) :
    IsMarkovKernel (particlePastKernel Q t) := by
  unfold particlePastKernel
  infer_instance

omit [SecondCountableTopology S] [SecondCountableTopology (ContinuousPath S)] in
private theorem particlePastKernel_apply
    (Q : Kernel S (ContinuousPath S)) [IsMarkovKernel Q] (t : ℝ≥0) (w : ContinuousPath S) :
    particlePastKernel Q t w = (Q (w t)).map (Prod.mk (particlePast t w)) := by
  rw [particlePastKernel, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply,
    Measure.dirac_prod]
  rfl

omit [SecondCountableTopology S] [SecondCountableTopology (ContinuousPath S)] in
private theorem particle_joint_restart
    (Q : Kernel S (ContinuousPath S)) [IsMarkovKernel Q] (x : S) (t : ℝ≥0)
    (hrestart : ∀ B : Set (ContinuousPath S),
      MeasurableSet[ContinuousPath.canonicalFiltration t] B →
        ((Q x).restrict B).map (ContinuousPath.shift t) =
          ((Q x).restrict B).bind (fun w => Q (w t))) :
    (Q x).map (fun w => (particlePast t w, ContinuousPath.shift t w)) =
      (Q x).bind (particlePastKernel Q t) := by
  have hp := (particlePast_measurable (S := S) t).mono
    (ContinuousPath.canonicalFiltration.le t) le_rfl
  have hs := ContinuousPath.measurable_shift_fixed (alpha := S) t
  apply Measure.ext_prod
  intro B D hB hD
  have hB' := (particlePast_measurable (S := S) t) hB
  have hBm := ContinuousPath.canonicalFiltration.le t _ hB'
  have h := congrArg (fun μ : Measure (ContinuousPath S) => μ D)
    (hrestart (particlePast t ⁻¹' B) hB')
  rw [Measure.map_apply hs hD, Measure.restrict_apply (hs hD),
    Measure.bind_apply (f := fun w : ContinuousPath S => Q (w t)) hD ((Q.measurable.comp (ContinuousPath.continuous_eval t).measurable).aemeasurable),
    ← lintegral_indicator hBm] at h
  rw [Measure.map_apply (hp.prodMk hs) (hB.prod hD),
    Measure.bind_apply (hB.prod hD) (Kernel.aemeasurable _)]
  rw [show (fun w => (particlePast t w, ContinuousPath.shift t w)) ⁻¹' (B ×ˢ D) =
      ContinuousPath.shift t ⁻¹' D ∩ particlePast t ⁻¹' B by
    ext w
    exact and_comm]
  rw [h]
  refine lintegral_congr fun w => ?_
  rw [particlePastKernel_apply, Measure.map_apply measurable_prodMk_left (hB.prod hD)]
  by_cases hw : w ∈ particlePast t ⁻¹' B
  · rw [indicator_of_mem hw]
    congr 1
    ext u
    exact (and_iff_right (show particlePast t w ∈ B from hw)).symm
  · rw [indicator_of_notMem hw]
    rw [show Prod.mk (particlePast t w) ⁻¹' (B ×ˢ D) = ∅ by
      exact eq_empty_iff_forall_notMem.mpr fun u hu => hw hu.1, measure_empty]

/-- At deterministic times, the product law restarts from the tuple of
current positions on every event of the product path's past. -/
theorem particles_deterministic_restart {n : ℕ}
    (Q : Kernel S (ContinuousPath S)) [IsMarkovKernel Q]
    (hrestart : ∀ x t (B : Set (ContinuousPath S)),
      MeasurableSet[ContinuousPath.canonicalFiltration t] B →
        ((Q x).restrict B).map (ContinuousPath.shift t) =
          ((Q x).restrict B).bind (fun w => Q (w t)))
    (x : Fin n → S) (t : ℝ≥0) (B : Set (ContinuousPath (Fin n → S)))
    (hB : MeasurableSet[ContinuousPath.canonicalFiltration t] B) :
    let L (y : S) : ProbabilityMeasure (ContinuousPath S) := ⟨Q y, inferInstance⟩
    let past := (particles_product_path_law L x).toMeasure.restrict B
    past.map (ContinuousPath.shift t) =
      past.bind (fun w => (particles_product_path_law L (w t)).toMeasure) := by
  let L (y : S) : ProbabilityMeasure (ContinuousPath S) := ⟨Q y, inferInstance⟩
  let H := Iic t → S
  let μ := Measure.pi (fun i => Q (x i))
  let a := ContinuousMap.pi (A := ℝ≥0) (X := fun _ : Fin n => S)
  let J (w : Fin n → ContinuousPath S) (i : Fin n) : H × ContinuousPath S :=
    (particlePast t (w i), ContinuousPath.shift t (w i))
  let q (w : Fin n → ContinuousPath S) := Measure.pi (fun i => particlePastKernel Q t (w i))
  have ha : Measurable a := particles_continuous_assembly.measurable
  have hp := (particlePast_measurable (S := S) t).mono
    (ContinuousPath.canonicalFiltration.le t) le_rfl
  have hs := ContinuousPath.measurable_shift_fixed (alpha := S) t
  have hJ : Measurable J := measurable_pi_iff.mpr
    fun i => (hp.prodMk hs).comp (measurable_pi_apply i)
  have hq : Measurable q := particles_measurable_pi_measure _
    (fun i => (particlePastKernel Q t).measurable.comp (measurable_pi_apply i))
  have hjoint : μ.map J = μ.bind q := by
    dsimp only [μ, J, q]
    rw [Measure.pi_map_pi (fun _ => (hp.prodMk hs).aemeasurable),
      particles_bind_product _ _ (fun _ => (particlePastKernel Q t).measurable)]
    simp_rw [particle_joint_restart Q _ t (hrestart _ t)]
  have hBm := ContinuousPath.canonicalFiltration.le t _ hB
  have hpre : MeasurableSet[MeasurableSpace.comap
      (particlesPast (S := S) (n := n) t) inferInstance] B := particlesPast_le t B hB
  rcases hpre with ⟨U, hU, rfl⟩
  let history (r : Fin n → H × ContinuousPath S) : Fin n → H := fun i => (r i).1
  let future (r : Fin n → H × ContinuousPath S) : ContinuousPath (Fin n → S) :=
    a (fun i => (r i).2)
  have hh : Measurable history := measurable_pi_iff.mpr
    fun i => measurable_fst.comp (measurable_pi_apply i)
  have hf : Measurable future := ha.comp (measurable_pi_iff.mpr
    fun i => measurable_snd.comp (measurable_pi_apply i))
  have hm : Measurable (fun y : Fin n → S => (particles_product_path_law L y).toMeasure) := by
    simp only [particles_product_law_toMeasure, ProbabilityMeasure.toMeasure_pi]
    exact (Measure.measurable_map a ha).comp (particles_measurable_pi_measure _
      (fun i => Q.measurable.comp (measurable_pi_apply i)))
  have hshift := ContinuousPath.measurable_shift_fixed (alpha := Fin n → S) t
  have hev := (ContinuousPath.continuous_eval (alpha := Fin n → S) t).measurable
  change ((particles_product_path_law L x).toMeasure.restrict _).map (ContinuousPath.shift t) =
    ((particles_product_path_law L x).toMeasure.restrict _).bind
      (fun w => (particles_product_path_law L (w t)).toMeasure)
  ext D hD
  let W := history ⁻¹' U ∩ future ⁻¹' D
  have hW : MeasurableSet W := (hh hU).inter (hf hD)
  have h := congrArg (fun m : Measure (Fin n → H × ContinuousPath S) => m W) hjoint
  rw [Measure.map_apply hJ hW, Measure.bind_apply hW hq.aemeasurable] at h
  rw [Measure.map_apply hshift hD, Measure.restrict_apply (hshift hD),
    Measure.bind_apply (f := fun w : ContinuousPath (Fin n → S) =>
      (particles_product_path_law L (w t)).toMeasure) hD (hm.comp hev).aemeasurable,
    ← lintegral_indicator hBm]
  let F : ContinuousPath (Fin n → S) → ℝ≥0∞ :=
    (particlesPast t ⁻¹' U).indicator (fun v => (particles_product_path_law L (v t)).toMeasure D)
  have hF : Measurable F := ((Measure.measurable_coe hD).comp (hm.comp hev)).indicator hBm
  change (μ.map a) (ContinuousPath.shift t ⁻¹' D ∩ particlesPast t ⁻¹' U) =
    ∫⁻ v, F v ∂μ.map a
  rw [Measure.map_apply ha ((hshift hD).inter hBm), lintegral_map hF ha]
  rw [show a ⁻¹' (ContinuousPath.shift t ⁻¹' D ∩ particlesPast t ⁻¹' U) = J ⁻¹' W by
    ext w
    exact and_comm, h]
  refine lintegral_congr fun w => ?_
  change q w W = (particlesPast t ⁻¹' U).indicator
    (fun v => (particles_product_path_law L (v t)).toMeasure D) (a w)
  have hqmap : q w = (Measure.pi (fun i => Q (w i t))).map
      (fun u i => (particlePast t (w i), u i)) := by
    dsimp only [q]
    rw [Measure.pi_map_pi (fun i => (measurable_prodMk_left (x := particlePast t (w i))).aemeasurable)]
    simp only [particlePastKernel_apply]
  have hqm : Measurable (fun (u : Fin n → ContinuousPath S) i => (particlePast t (w i), u i)) :=
    measurable_pi_iff.mpr fun i => measurable_prodMk_left.comp (measurable_pi_apply i)
  rw [hqmap, Measure.map_apply hqm hW]
  by_cases hw : a w ∈ particlesPast t ⁻¹' U
  · rw [indicator_of_mem hw, particles_product_law_toMeasure, Measure.map_apply ha hD,
      ProbabilityMeasure.toMeasure_pi]
    congr 1
    ext u
    exact and_iff_right hw
  · rw [indicator_of_notMem hw]
    rw [show (fun (u : Fin n → ContinuousPath S) i => (particlePast t (w i), u i)) ⁻¹' W =
        ∅ from eq_empty_iff_forall_notMem.mpr fun _ hu => hw hu.1, measure_empty]

end SpontaneousStochasticity.Coverage
