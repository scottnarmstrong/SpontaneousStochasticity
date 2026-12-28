module

public import SpontaneousStochasticity.PathResults.Interfaces.Events
import SpontaneousStochasticity.Coverage.Particles.DeterministicRestart
import SpontaneousStochasticity.Deductions.Particles.Feller
import SpontaneousStochasticity.Coverage.Particles.ProductMeasure
import SpontaneousStochasticity.Deductions.Particles.Stopping
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.LeftRightNhds

/-! # Independent particles for a selected path family -/

public section

namespace SpontaneousStochasticity.Deductions.Particles

open PathResults Coverage Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-- Atomlessness at each positive time implies that two independent paths
are distinct at every positive rational time, almost surely. -/
private theorem particles_ae_separation {d : ℕ} (μ ν : PathLaw d)
    (hν : ∀ t : ℝ≥0, 0 < t → ∀ y : Vec d, ν.toMeasure {w | w t = y} = 0) :
    ∀ᵐ w : ContinuousPath (Vec d) × ContinuousPath (Vec d) ∂(μ.toMeasure.prod ν.toMeasure),
      (∀ t : ℚ, 0 < t →
        w.1 (Real.toNNReal (t : ℝ)) ≠ w.2 (Real.toNNReal (t : ℝ))) ∧
      ∀ T : ℝ≥0, 0 < T → ∃ t : ℝ≥0, t ≤ T ∧ w.1 t ≠ w.2 t := by
  have hfixed (t : ℝ≥0) (ht : 0 < t) :
      ∀ᵐ w : ContinuousPath (Vec d) × ContinuousPath (Vec d) ∂(μ.toMeasure.prod ν.toMeasure),
        w.1 t ≠ w.2 t := by
    have he := ContinuousPath.continuous_eval (alpha := Vec d) t
    have hm : MeasurableSet {w : ContinuousPath (Vec d) × ContinuousPath (Vec d) |
        w.1 t ≠ w.2 t} := (isClosed_eq (he.comp continuous_fst) (he.comp continuous_snd)).measurableSet.compl
    apply (Measure.ae_prod_iff_ae_ae hm).2
    exact ae_of_all _ fun w => by
      rw [ae_iff]
      simpa only [not_not, eq_comm] using hν t ht (w t)
  have hrational : ∀ᵐ w : ContinuousPath (Vec d) × ContinuousPath (Vec d)
      ∂(μ.toMeasure.prod ν.toMeasure), ∀ q : ℚ, 0 < q →
        w.1 (Real.toNNReal (q : ℝ)) ≠ w.2 (Real.toNNReal (q : ℝ)) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < q
    · have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
      exact (hfixed _ (Real.toNNReal_pos.mpr hq')).mono fun _ hw _ => hw
    · exact ae_of_all _ fun _ h => (hq h).elim
  exact hrational.mono fun w hw => ⟨hw, fun T hT => by
    have hT' : (0 : ℝ) < T := NNReal.coe_pos.mpr hT
    obtain ⟨q, hq, hqT⟩ := exists_rat_btwn hT'
    exact ⟨Real.toNNReal (q : ℝ), Real.toNNReal_le_iff_le_coe.mpr hqT.le,
      hw q (by exact_mod_cast hq)⟩⟩

open Filter TopologicalSpace
open scoped Topology

/-- Joint convergence as the viscosity and start vary implies locally uniform
Lévy–Prokhorov convergence of the finite products. -/
private theorem compact_products
    {S W : Type*} [TopologicalSpace S] [MeasurableSpace W] [TopologicalSpace W]
    [MetrizableSpace W] [SecondCountableTopology W] [BorelSpace W]
    (V : Ioi (0 : ℝ) → S → ProbabilityMeasure W) (L : S → ProbabilityMeasure W)
    (hL : Continuous L)
    (hjoint : ∀ x, Tendsto (fun p : Ioi (0 : ℝ) × S => V p.1 p.2)
      (comap Subtype.val (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 x) (𝓝 (L x)))
    (n : ℕ) (ρ : MetricSpace (Fin n → W))
    (hρ : ρ.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Fin n → W)))
    (K : Set (Fin n → S)) (hK : IsCompact K) (eps : ℝ) (heps : 0 < eps) :
    letI : MetricSpace (Fin n → W) := ρ
    ∃ delta : ℝ, 0 < delta ∧ ∀ nu : Ioi (0 : ℝ), nu.1 < delta → ∀ x ∈ K,
      levyProkhorovDist (ProbabilityMeasure.pi (fun i => V nu (x i))).toMeasure
        (ProbabilityMeasure.pi (fun i => L (x i))).toMeasure < eps := by
  let F : Filter (Ioi (0 : ℝ)) := comap Subtype.val (𝓝[>] (0 : ℝ))
  let : MetricSpace (Fin n → W) := ρ.replaceTopology hρ.symm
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

/-- The properties of Corollary 8.3 follow sample by sample from joint convergence,
the Feller strong Markov property and polarity of points. -/
theorem particles_of_selected {d : ℕ} {V : Ioi (0 : ℝ) → Family d} {L : Family d}
    (h : selectedLaws V L) : particles d V L := by
  obtain ⟨hcont, hjoint, ⟨K, hM, hK⟩, hpolar⟩ := h
  constructor
  · intro n State Paths τ product productNu
    refine ⟨compact_products V L hcont hjoint n, ?_,
      fun x k retain => particles_product_projection (fun i => L (x i)) retain⟩
    intro law
    let Q := SpontaneousStochasticity.Markov.selectedPathKernel L hM.1
    have hMarg := particles_product_marginal (n := n) L K hM.2.1 hM.2.2.2.1
    have hLaw (x : State) : law x = (particles_product_path_law L x).toMeasure :=
      (particles_product_law_toMeasure L x).symm
    have hm : Measurable law := by
      have hq : Measurable (fun x : State => (product x).toMeasure) :=
        particles_measurable_pi_measure _ (fun i => Q.measurable.comp (measurable_pi_apply i))
      exact (Measure.measurable_map _ particles_continuous_assembly.measurable).comp hq
    let P := particles_product_semigroup (n := n) K hM.2.1
    have hF : P.IsFellerKernelSemigroup := product_feller K hM.2.1 hK
    refine ⟨P, hF,
      hm, particles_product_conservative K hM.2.1, ?_, ?_, ?_⟩
    · intro x
      have ht := hMarg 0 x
      rw [SubMarkovKernelSemigroup.zero, Kernel.id_apply] at ht
      have h0 := (ContinuousPath.continuous_eval (alpha := State) 0).measurable
      have hx := congrArg (fun μ : Measure State => μ {x}) ht
      rw [Measure.map_apply h0 (measurableSet_singleton x),
        Measure.dirac_apply_of_mem (mem_singleton x)] at hx
      exact (hLaw x).symm ▸ hx
    · exact fun t x => (hLaw x).symm ▸ hMarg t x
    · intro x τ hτ B hB
      let R : Kernel State (ContinuousPath State) := ⟨law, hm⟩
      let : IsMarkovKernel R := ⟨fun y => by
        change IsProbabilityMeasure (law y)
        rw [hLaw]
        infer_instance⟩
      have hRM (t : ℝ≥0) (y : State) : (R y).map (ContinuousPath.eval t) = P t y :=
        by
          change (law y).map (ContinuousPath.eval t) = P t y
          rw [hLaw]
          exact hMarg t y
      have hRR (y : State) (t : ℝ≥0) (A : Set (ContinuousPath State))
          (hA : MeasurableSet[ContinuousPath.canonicalFiltration t] A) :
          ((R y).restrict A).map (ContinuousPath.shift t) =
            (R.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable) ∘ₘ
              (R y).restrict A := by
        change ((law y).restrict A).map (ContinuousPath.shift t) =
          ((law y).restrict A).bind (fun w => law (w t))
        simp_rw [hLaw]
        exact particles_deterministic_restart Q
          (Markov.deterministic_restart_of_isStrongMarkovPathFamily hM) y t A hA
      exact restart_lt_top R P hF hRM hRR x τ hτ B hB
  · intro x y
    refine particles_ae_separation (L x) (L y) (fun t ht z => ?_)
    apply measure_mono_null _ (hpolar y z)
    exact fun _ hw => ⟨t, ht, hw⟩

/-- Corollary 8.3 holds on the same invariant event as Proposition 8.1. -/
theorem independentParticles (h : commonEventStmt) : independentParticlesStmt := by
  intro d hd cstar hc
  obtain ⟨g, p, b, C, a, hb, hC, ha, h⟩ := h d hd cstar hc
  refine ⟨g, p, b, C, a, hb, hC, ha, ?_⟩
  intro γ hγ hg
  obtain ⟨c, k, hgap, hk, h⟩ := h γ hγ
  refine ⟨c, k, hgap, hk, ?_⟩
  intro P hP S
  obtain ⟨hexit, B, A, hgrid, E, hE, L, hfinal, hsub, hfin, hlim, h⟩ := h P hP
  exact ⟨hexit, B, A, hgrid, E, hE, L, hfinal, hsub, hfin, hlim, fun j =>
    ⟨(h j).1, particles_of_selected (h j).1⟩⟩

end SpontaneousStochasticity.Deductions.Particles
