module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import SpontaneousStochasticity.PathResults.Selection.Convergence
import SpontaneousStochasticity.PathResults.Selection.Restart
import SpontaneousStochasticity.PathResults.Selection.Semigroup
import SpontaneousStochasticity.PathResults.Selection.Feller

/-! # Selection by stopped resolvents for sequences of Markov families -/

public section

namespace SpontaneousStochasticity.PathResults.Selection

open Filter Homogenization MarkovProcess MeasureTheory Set TopologicalSpace
open scoped Topology

/-- Lemma 7.5. Identification and uniqueness for the stopped tests give a
continuous strong Markov family, convergence from moving starts, uniform
convergence on compact sets and recovery of all the prescribed occupations.
The far-field condition makes its transition semigroup Feller. -/
theorem selection (hl : stoppedLimitStmt) (hu : stoppedUniquenessStmt) : selectionStmt := by
  intro d hd S V U h
  obtain ⟨L, hsol, hm⟩ := exists_limit hl hu hd h
  have hfixed (x : Vec d) : Tendsto (fun n => V n x) atTop (𝓝 (L x)) :=
    hm id tendsto_id (fun _ => x) x tendsto_const_nhds
  let : MetricSpace (ContinuousPath (Vec d)) := metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  have he (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (y : ℕ → Vec d) (x : Vec d)
      (hy : Tendsto y atTop (𝓝 x)) :
      Tendsto (fun i => e (V (n i) (y i))) atTop (𝓝 ((e ∘ L) x)) :=
    (e.continuous.tendsto _).comp (hm n hn y x hy)
  have hc : Continuous L := e.isEmbedding.continuous_iff.mpr
    (continuous_of_moving (W := fun n x => e (V n x)) he)
  obtain ⟨K, hK⟩ := strongMarkov hc (markov_limit h hc hm (fun x => (hsol x).1))
  refine ⟨L, K, hK, hm id tendsto_id, hc, ?_, ?_, ?_, feller hfixed hc hK⟩
  · exact uniform_of_moving (W := fun n x => e (V n x)) (e.continuous.comp hc) he
  · exact fun x => ⟨hsol x, fun μ hμ => hu d hd U x μ (L x) hμ (hsol x)⟩
  · intro Q hQ a ha f x hx
    exact (hl d hd S V U h id strictMono_id (fun _ => x) x tendsto_const_nhds
      (L x) (hfixed x)).2 Q hQ a ha f hx

end SpontaneousStochasticity.PathResults.Selection

namespace SpontaneousStochasticity.PathResults

export Selection (selection)

end SpontaneousStochasticity.PathResults
