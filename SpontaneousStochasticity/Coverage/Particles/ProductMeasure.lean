module

public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.LeftRightNhds

/-! # Finite products of probability laws -/

public section

namespace SpontaneousStochasticity.Coverage

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

/-- Keeping an injectively indexed subfamily of coordinates retains its product law. -/
theorem particles_product_projection {W : Type*} [MeasurableSpace W] {n k : ℕ}
    (μ : Fin n → ProbabilityMeasure W) (retain : Fin k ↪ Fin n) :
    (ProbabilityMeasure.pi μ).toMeasure.map (fun w i => w (retain i)) =
      (ProbabilityMeasure.pi (fun i => μ (retain i))).toMeasure := by
  classical
  simp only [ProbabilityMeasure.toMeasure_pi]
  have hi := iIndepFun_pi (μ := fun i => (μ i).toMeasure) (X := fun _ => id)
    (fun _ => aemeasurable_id)
  have he := (hi.precomp retain.injective).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (retain i)).aemeasurable)
  simpa only [id_eq, Measure.pi_map_eval, measure_univ, Finset.prod_const_one, one_smul] using he

/-- The nonnegative integral of a product of coordinate functions factors. -/
theorem particles_lintegral_product {W : Type*} [MeasurableSpace W] {n : ℕ}
    (μ : Fin n → Measure W) [∀ i, IsProbabilityMeasure (μ i)]
    (f : Fin n → W → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ w, ∏ i, f i (w i) ∂Measure.pi μ) = ∏ i, ∫⁻ w, f i w ∂μ i := by
  classical
  have hm (i : Fin n) : Measurable (fun w : Fin n → W => f i (w i)) :=
    (hf i).comp (measurable_pi_apply i)
  have hi := iIndepFun_pi (μ := μ) (fun i => (hf i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi hm]
  apply Finset.prod_congr rfl
  intro i _
  have hmapping : (Measure.pi μ).map (fun w => w i) = μ i := by
    simp only [Measure.pi_map_eval, measure_univ, Finset.prod_const_one, one_smul]
  rw [← lintegral_map (hf i) (measurable_pi_apply i), hmapping]

/-- Joint measurability of a finite product of measurable probability measures. -/
theorem particles_measurable_pi_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (q : Fin n → X → Measure Y) [∀ i x, IsProbabilityMeasure (q i x)]
    (hq : ∀ i, Measurable (q i)) :
    Measurable (fun x => Measure.pi (fun i => q i x)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨B, hB, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (hB i (mem_univ i))).comp (hq i)

/-- Binding a product law by coordinatewise probability transitions binds each factor. -/
theorem particles_bind_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (μ : Fin n → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (q : Fin n → X → Measure Y) [∀ i x, IsProbabilityMeasure (q i x)]
    (hq : ∀ i, Measurable (q i)) :
    (Measure.pi μ).bind (fun x => Measure.pi (fun i => q i (x i))) =
      Measure.pi (fun i => (μ i).bind (q i)) := by
  let : ∀ i, IsProbabilityMeasure ((μ i).bind (q i)) :=
    fun i => isProbabilityMeasure_bind (hq i).aemeasurable (ae_of_all _ fun _ => inferInstance)
  symm
  apply Measure.pi_eq
  intro B hB
  have hm := particles_measurable_pi_measure (fun i (x : Fin n → X) => q i (x i))
    (fun i => (hq i).comp (measurable_pi_apply i))
  rw [Measure.bind_apply (MeasurableSet.univ_pi hB) hm.aemeasurable]
  simp_rw [Measure.pi_pi, Measure.bind_apply (hB _) (hq _).aemeasurable]
  exact particles_lintegral_product μ (fun i x => q i x (B i))
    (fun i => (Measure.measurable_coe (hB i)).comp (hq i))

open Filter TopologicalSpace
open scoped Topology

/-- Joint convergence as the viscosity and start vary implies locally uniform
Lévy–Prokhorov convergence of the finite products. -/
theorem particles_product_compact_uniform
    {S W : Type*} [TopologicalSpace S] [MeasurableSpace W] [TopologicalSpace W]
    [MetrizableSpace W] [SecondCountableTopology W] [BorelSpace W]
    (V : Ioi (0 : ℝ) → S → ProbabilityMeasure W) (L : S → ProbabilityMeasure W)
    (hL : Continuous L)
    (hjoint : ∀ x, Tendsto (fun p : Ioi (0 : ℝ) × S => V p.1 p.2)
      (comap Subtype.val (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 x) (𝓝 (L x)))
    (n : ℕ) (K : Set (Fin n → S)) (hK : IsCompact K) (eps : ℝ) (heps : 0 < eps) :
    letI : MetricSpace (Fin n → W) := TopologicalSpace.metrizableSpaceMetric _
    ∃ delta : ℝ, 0 < delta ∧ ∀ nu : Ioi (0 : ℝ), nu.1 < delta → ∀ x ∈ K,
      levyProkhorovDist (ProbabilityMeasure.pi (fun i => V nu (x i))).toMeasure
        (ProbabilityMeasure.pi (fun i => L (x i))).toMeasure < eps := by
  let F : Filter (Ioi (0 : ℝ)) := comap Subtype.val (𝓝[>] (0 : ℝ))
  let : MetricSpace (Fin n → W) := TopologicalSpace.metrizableSpaceMetric _
  let E := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Fin n → W)
  let A (p : Ioi (0 : ℝ) × (Fin n → S)) := E (ProbabilityMeasure.pi (fun i => V p.1 (p.2 i)))
  let B (x : Fin n → S) := E (ProbabilityMeasure.pi (fun i => L (x i)))
  have hb : Continuous B := E.continuous.comp (ProbabilityMeasure.continuous_pi.comp
    (continuous_pi fun i => hL.comp (continuous_apply i)))
  have ha (x : Fin n → S) : Tendsto A (F ×ˢ 𝓝 x) (𝓝 (B x)) := by
    refine (E.continuous.tendsto _).comp ((ProbabilityMeasure.continuous_pi.tendsto _).comp ?_)
    apply tendsto_pi_nhds.mpr
    intro i
    exact (hjoint (x i)).comp (tendsto_fst.prodMk
      (((continuous_apply i).tendsto x).comp tendsto_snd))
  have hall : ∀ᶠ p in F ×ˢ 𝓝ˢ K, dist (A p) (B p.2) < eps := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro x _
    have h := (ha x).dist ((hb.tendsto x).comp tendsto_snd)
    rw [dist_self] at h
    exact h.eventually (eventually_lt_nhds heps)
  have hc : ∀ᶠ nu in F, ∀ x ∈ K, dist (A (nu, x)) (B x) < eps :=
    hall.curry.mono fun _ h => h.self_of_nhdsSet
  obtain ⟨U, hU, hsub⟩ := mem_comap.mp hc
  obtain ⟨delta, hdelta, hU'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  exact ⟨delta, hdelta, fun nu hnu => hsub (hU' ⟨nu.2, hnu⟩)⟩

end SpontaneousStochasticity.Coverage
