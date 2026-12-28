module

public import MarkovProcess.Feller.Semigroup
public import MarkovProcess.Path.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import SpontaneousStochasticity.Coverage.Particles.ProductMeasure

/-! # Transition semigroup and continuous path law of independent particles -/

public section

namespace SpontaneousStochasticity.Coverage

open MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal

section Semigroup

variable {S : Type*} [MeasurableSpace S]

/-- Independent coordinate transitions define a conservative semigroup. -/
@[expose] noncomputable def particles_product_semigroup {n : ℕ} (K : SubMarkovKernelSemigroup S)
    (hK : K.IsConservative) : SubMarkovKernelSemigroup (Fin n → S) where
  kernel t :=
    { toFun := fun x => Measure.pi (fun i => K t (x i))
      measurable' := by
        let : IsMarkovKernel (K t) := hK.isMarkovKernel t
        exact particles_measurable_pi_measure _
          (fun i => (K t).measurable.comp (measurable_pi_apply i)) }
  measurable_kernel := by
    let : ∀ t, IsMarkovKernel (K t) := hK.isMarkovKernel
    change Measurable (fun p : ℝ≥0 × (Fin n → S) => Measure.pi (fun i => K p.1 (p.2 i)))
    exact particles_measurable_pi_measure _ fun i =>
      K.measurable_toMeasure.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  kernel_zero := by
    classical
    ext x : 1
    change Measure.pi (fun i => K 0 (x i)) = Kernel.id x
    simp only [K.zero, Kernel.id_apply]
    apply Measure.pi_eq
    intro B hB
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hB)]
    simp_rw [Measure.dirac_apply' _ (hB _)]
    by_cases hx : x ∈ univ.pi B
    · simp [hx, mem_univ_pi.mp hx]
    · have hnot : ∃ i, x i ∉ B i := by
        simpa only [mem_univ_pi, not_forall] using hx
      obtain ⟨i, hi⟩ := hnot
      simp only [Set.indicator_of_notMem hx]
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem hi _)).symm
  kernel_add := by
    intro t s
    let : ∀ t, IsMarkovKernel (K t) := hK.isMarkovKernel
    ext x : 1
    rw [Kernel.comp_apply]
    change Measure.pi (fun i => K (t + s) (x i)) =
      (Measure.pi (fun i => K t (x i))).bind (fun y => Measure.pi (fun i => K s (y i)))
    rw [particles_bind_product _ _ (fun _ => (K s).measurable)]
    simp only [K.add_apply]
  isSubMarkovKernel := fun t x => by
    let : IsMarkovKernel (K t) := hK.isMarkovKernel t
    exact (measure_univ (μ := Measure.pi (fun i => K t (x i)))).le

theorem particles_product_semigroup_apply {n : ℕ} (K : SubMarkovKernelSemigroup S)
    (hK : K.IsConservative) (t : ℝ≥0) (x : Fin n → S) :
    particles_product_semigroup K hK t x = Measure.pi (fun i => K t (x i)) := rfl

theorem particles_product_conservative {n : ℕ} (K : SubMarkovKernelSemigroup S)
    (hK : K.IsConservative) : (particles_product_semigroup (n := n) K hK).IsConservative := by
  intro t x
  let : IsMarkovKernel (K t) := hK.isMarkovKernel t
  exact measure_univ (μ := Measure.pi (fun i => K t (x i)))

end Semigroup

variable {S : Type*} [TopologicalSpace S] {n : ℕ}

/-- The coordinate assembly map is continuous for the compact-open path topology. -/
theorem particles_continuous_assembly :
    Continuous (ContinuousMap.pi (A := ℝ≥0) (X := fun _ : Fin n => S)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_pi fun i => ((continuous_apply i).comp continuous_fst).eval continuous_snd

/-- View the product of the coordinate path measures as a law on paths of tuples. -/
@[expose] noncomputable def particles_product_path_law
    (L : S → ProbabilityMeasure (ContinuousPath S)) (x : Fin n → S) :
    ProbabilityMeasure (ContinuousPath (Fin n → S)) :=
  (ProbabilityMeasure.pi (fun i => L (x i))).map ContinuousMap.pi

theorem particles_product_law_toMeasure (L : S → ProbabilityMeasure (ContinuousPath S))
    (x : Fin n → S) :
    (particles_product_path_law L x).toMeasure = Measure.map
      (ContinuousMap.pi (A := ℝ≥0) (X := fun _ : Fin n => S))
      (ProbabilityMeasure.pi (fun i => L (x i))).toMeasure :=
  ProbabilityMeasure.toMeasure_map _

theorem particles_product_law_continuous [PseudoMetrizableSpace S]
    [SecondCountableTopology (ContinuousPath S)]
    [PseudoMetrizableSpace (ContinuousPath S)]
    (L : S → ProbabilityMeasure (ContinuousPath S)) (hL : Continuous L) :
    Continuous (particles_product_path_law (n := n) L) := by
  exact (ProbabilityMeasure.continuous_map particles_continuous_assembly).comp
    (ProbabilityMeasure.continuous_pi.comp (continuous_pi fun i => hL.comp (continuous_apply i)))

variable [MeasurableSpace S] [SecondCountableTopology S] [BorelSpace S]

theorem particles_product_marginal [SecondCountableTopology (ContinuousPath S)] (L : S → ProbabilityMeasure (ContinuousPath S))
    (K : SubMarkovKernelSemigroup S) (hK : K.IsConservative)
    (hmarg : ∀ t x, (L x).toMeasure.map (ContinuousPath.eval t) = K t x)
    (t : ℝ≥0) (x : Fin n → S) :
    (particles_product_path_law L x).toMeasure.map (ContinuousPath.eval t) =
      particles_product_semigroup K hK t x := by
  rw [particles_product_law_toMeasure, Measure.map_map
    (ContinuousPath.continuous_eval t).measurable particles_continuous_assembly.measurable,
    particles_product_semigroup_apply, ProbabilityMeasure.toMeasure_pi]
  change ((Measure.pi fun i => (L (x i)).toMeasure).map
    (fun w i => ContinuousPath.eval t (w i))) = _
  rw [Measure.pi_map_pi (fun i => (ContinuousPath.continuous_eval (alpha := S) t).measurable.aemeasurable)]
  simp only [hmarg]

end SpontaneousStochasticity.Coverage
