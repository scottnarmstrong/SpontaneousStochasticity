module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import SpontaneousStochasticity.PathResults.StoppedLimit.Potentials
import SpontaneousStochasticity.PathResults.StoppedLimit.Stability
import SpontaneousStochasticity.Stopped.Terminal
import Mathlib.MeasureTheory.Measure.DiracProba

/-! # Identification and recovery for weak limits of path laws -/

public section

namespace SpontaneousStochasticity.PathResults.StoppedLimit

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

noncomputable section

variable {d : ℕ}

local notation "Path" => ContinuousPath (Vec d)

open ContinuousPath Viscous

variable {μ : PathLaw d} {x : Vec d} {Q : Opens (Vec d)} {a : ℝ}

/-- The initial marginal of the limit is the point mass at the limiting start. -/
private theorem limit_start {ν : ℕ → PathLaw d} {y : ℕ → Vec d}
    (hy : Tendsto y atTop (𝓝 x)) (hν : Tendsto ν atTop (𝓝 μ))
    (h : ∀ k, (ν k).toMeasure {w | w 0 = y k} = 1) :
    μ.toMeasure {w | w 0 = x} = 1 := by
  let e := ContinuousPath.eval (alpha := Vec d) 0
  have he : Continuous e := ContinuousPath.continuous_eval 0
  have hmap (k : ℕ) : (ν k).map e = diracProba (y k) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (ν k).toMeasure.map e = Measure.dirac (y k)
    rw [Measure.map_congr (show e =ᵐ[(ν k).toMeasure] (fun _ => y k) from start_ae (h k)),
      Measure.map_const, measure_univ, one_smul]
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ hν he
  have hm : μ.map e = diracProba x :=
    tendsto_nhds_unique (hl.congr hmap) ((continuous_diracProba.tendsto x).comp hy)
  change μ.toMeasure (e ⁻¹' {x}) = 1
  rw [← ProbabilityMeasure.map_apply' _ he.measurable.aemeasurable (measurableSet_singleton x), hm]
  exact diracProba_toMeasure_apply_of_mem (mem_singleton x)

/-- Evaluation at zero and the terminal conditional expectation identify
the occupation even if the limiting start lies on the boundary. -/
private theorem recover (hstart : μ.toMeasure {w | w 0 = x} = 1)
    (ha : 0 < a) {u f : C(Vec d, ℝ)} (hz : ∀ y ∉ Q, u y = 0)
    {b c : ℝ} (hu : ∀ y, ‖u y‖ ≤ b) (hf : ∀ y, ‖f y‖ ≤ c)
    (hm : Martingale (stoppedPotentialProcess Q a u f) canonicalFiltration μ.toMeasure) :
    u x = ∫ w, occupationIntegral (Q : Set (Vec d)) a (⇑f) w ∂μ.toMeasure := by
  have he := (Stopped.stopped_martingale_terminal ha hz ((norm_nonneg _).trans (hu 0))
    ((norm_nonneg _).trans (hf 0)) hu hf μ hm).2.2 0
  have hzero : (fun _ => u x) =ᵐ[μ.toMeasure] stoppedPotentialProcess Q a u f 0 := by
    filter_upwards [start_ae hstart] with w hw
    have ht : exitTimeTrunc Q 0 w = 0 := le_zero_iff.mp (exitTimeTrunc_le _ _ _)
    simp [stoppedPotentialProcess, ht, hw]
  calc
    _ = ∫ _ : Path, u x ∂μ.toMeasure := by simp
    _ = _ := (integral_congr_ae (hzero.trans he)).trans (integral_condExp (canonicalFiltration.le 0))

/-- The same zero extension gives the martingale and the occupation identity
for every cube in the collection, regardless of the starting point. -/
private theorem identify (hocc : occupationMartingaleStmt) (hd : 2 ≤ d)
    {S : Set (Opens (Vec d))} {V : ℕ → Family d} {U : Potentials d}
    (h : selectionData S V U) {n : ℕ → ℕ} (hn : StrictMono n) {y : ℕ → Vec d}
    (hstart : μ.toMeasure {w | w 0 = x} = 1)
    (hν : Tendsto (fun k => V (n k) (y k)) atTop (𝓝 μ))
    (hQ : Q ∈ S) (ha : 0 < a) (f : 𝓓(Q, ℝ)) :
    ∃ u : C(Vec d, ℝ), EqOn (⇑u) (U Q a f) (closure (Q : Set (Vec d))) ∧
      (∀ y ∉ Q, u y = 0) ∧
      Martingale (stoppedPotentialProcess Q a u ⟨⇑f, f.continuous⟩) canonicalFiltration μ.toMeasure ∧
      u x = ∫ w, occupationIntegral (Q : Set (Vec d)) a (⇑f) w ∂μ.toMeasure := by
  obtain ⟨c, hf⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  obtain ⟨u, v, heq, hz, hu, he, hv, hl⟩ := extensions h hQ ha f hf
  have hlim : TendstoUniformly (fun k => ⇑(v (n k))) (⇑u) atTop :=
    fun E hE => hn.tendsto_atTop.eventually (hl E hE)
  have hc := h.1.1 Q hQ
  let g : C(Vec d, ℝ) := ⟨⇑f, f.continuous⟩
  have hm (k : ℕ) : Martingale (stoppedPotentialProcess Q a (v (n k)) g)
      canonicalFiltration (V (n k) (y k)).toMeasure := by
    apply hocc d hd (V (n k)) (h.2.1 _) Q hc a ha f (v (n k)) _ _ (y k)
    · intro z hnot
      exact (congrFun (he _) z).trans (occupation_zero (h.2.1 _) a f z hnot)
    · exact fun z _ => congrFun (he _) z
  have H := martingale_limit hν hc ha hz hu (f := g) hf (v := fun k => v (n k))
    (fun k => hv (n k)) hlim hm
  exact ⟨u, heq, hz, H, recover hstart ha hz hu (f := g) hf H⟩

/-- Lemma 7.5, Steps 2 and 4. Every weak subsequential limit from moving
starts solves the centered tests and recovers the prescribed occupations
on the closure of every cube in the collection. -/
theorem stoppedLimit (hocc : occupationMartingaleStmt) : stoppedLimitStmt := by
  intro d hd S V U h n hn y x hy μ hν
  have hs := limit_start hy hν (fun k => (h.2.1 (n k)).2.1 (y k))
  constructor
  · refine ⟨hs, ?_⟩
    intro M _ a ha f
    obtain ⟨u, heq, hz, hm, _⟩ := identify hocc hd h hn hs hν (h.1.2 M) ha f
    exact ⟨u, heq, hz, hm⟩
  · intro Q hQ a ha f hx
    obtain ⟨u, heq, _, _, hr⟩ := identify hocc hd h hn hs hν hQ ha f
    exact (heq hx).symm.trans hr

end

end SpontaneousStochasticity.PathResults.StoppedLimit

namespace SpontaneousStochasticity.PathResults

export StoppedLimit (stoppedLimit)

end SpontaneousStochasticity.PathResults
