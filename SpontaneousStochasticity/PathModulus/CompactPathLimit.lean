module

public import SpontaneousStochasticity.Interfaces.Markov
import SpontaneousStochasticity.PathModulus.ViscousContinuity
public import SpontaneousStochasticity.Cellprob.Factors
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Continuity and compact-uniform test convergence for the supplied limit laws -/

public section

namespace SpontaneousStochasticity.PathModulus

open Filter Homogenization MarkovProcess MeasureTheory Set TopologicalSpace Topology
open Interfaces.Markov
open scoped BoundedContinuousFunction NNReal Topology

private theorem pathModulus_dyadicViscosity_tendsto :
    Tendsto (fun n => (Cellprob.cellDyadicViscosity n).1) atTop (𝓝 (0 : ℝ)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact h.congr fun n => inv_pow (2 : ℝ) n

private theorem pathModulus_uniformOn_compact_comp {X Y Z : Type*}
    [TopologicalSpace X] [UniformSpace Y] [UniformSpace Z] {ι : Type*}
    {l : Filter ι} {K : Set X} (hK : IsCompact K) {V : ι → X → Y} {L : X → Y}
    (hL : Continuous L) (hV : TendstoUniformlyOn V L l K) {F : Y → Z} (hF : Continuous F) :
    TendstoUniformlyOn (fun i => F ∘ V i) (F ∘ L) l K := by
  intro r hr
  have hh := (hK.image hL).uniformContinuousAt_of_continuousAt F (fun _ _ => hF.continuousAt) hr
  exact (hV _ hh).mono fun n hn x hx => hn x hx ⟨x, hx, rfl⟩

/-- At fixed sample, the compact-uniform Lévy–Prokhorov bound gives weak continuity
in the start and locally uniform convergence of the integrals of all bounded
continuous path tests along positive dyadic viscosities. -/
theorem pathModulus_continuous_and_compact_test_limit {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (L : Vec d → PathLaw d) (hL : selectedCompactUniform hd hg j L) :
    Continuous L ∧ ∀ (F : ContinuousPath (Vec d) →ᵇ ℝ) (K : Set (Vec d)), IsCompact K →
      TendstoUniformlyOn
        (fun n x => ∫ w, F w ∂(Viscous.livePathLawFor hd hg j
          (Cellprob.cellDyadicViscosity n) x).toMeasure)
        (fun x => ∫ w, F w ∂(L x).toMeasure) atTop K := by
  let : MetricSpace (ContinuousPath (Vec d)) := metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  let V (n : ℕ) := Viscous.livePathLawFor hd hg j (Cellprob.cellDyadicViscosity n)
  have hU (K : Set (Vec d)) (hK : IsCompact K) :
      TendstoUniformlyOn (fun n => e ∘ V n) (e ∘ L) atTop K := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := hL K hK ε hε
    filter_upwards [pathModulus_dyadicViscosity_tendsto.eventually_lt_const hδ] with n hn
    intro x hx
    rw [dist_comm]
    exact h _ hn x hx
  have hC : Continuous (e ∘ L) :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mpr hU).continuous
      (Frequently.of_forall fun n => e.continuous.comp (viscousPathLawFor_continuous hd hg j _))
  refine ⟨e.isEmbedding.continuous_iff.mpr hC, ?_⟩
  intro F K hK
  let G := fun Q : PathLaw d => ∫ w, F w ∂Q.toMeasure
  have hG : Continuous (G ∘ e.symm) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp e.symm.continuous
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply, G, V] using
    pathModulus_uniformOn_compact_comp hK hC (hU K hK) hG

end SpontaneousStochasticity.PathModulus
