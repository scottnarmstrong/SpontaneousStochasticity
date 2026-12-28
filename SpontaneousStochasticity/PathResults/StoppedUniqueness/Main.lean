module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import SpontaneousStochasticity.Stopped.Terminal
import SpontaneousStochasticity.Stopped.Bounds
import SpontaneousStochasticity.Stopped.Laplace
import SpontaneousStochasticity.Stopped.Endpoint
import SpontaneousStochasticity.Stopped.Exhaustion
import MarkovProcess.Killed.Kernel
import MarkovProcess.Main
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! # Uniqueness from stopped potentials

Compare the laws after restricting each one to a past cylinder and survival.
The terminal martingale identity gives the occupations of the shifted measures,
so Laplace uniqueness identifies the next killed coordinate.
-/

public section

namespace SpontaneousStochasticity.PathResults.StoppedUniqueness

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set Stopped TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

variable {d : ℕ} {U : Potentials d} {x : Vec d} {μ ρ : PathLaw d} {M : ℕ+}

/-- On a past event implying survival, the expected remaining occupation
is the expected value of the potential at the current position. -/
private theorem remaining_occupation {a : ℝ} (ha : 0 < a) {v f : C(Vec d, ℝ)}
    (hv : ∀ y ∉ triadicCube d M, v y = 0) (hf : ∀ y ∉ triadicCube d M, f y = 0)
    (law : PathLaw d) (hm : Martingale (stoppedPotentialProcess (triadicCube d M) a v f)
      ContinuousPath.canonicalFiltration law.toMeasure)
    (s : ℝ≥0) (B : Set (ContinuousPath (Vec d)))
    (hB : MeasurableSet[ContinuousPath.canonicalFiltration s] B)
    (hBS : ∀ w ∈ B, (s : ℝ≥0∞) < ContinuousPath.exitTime (triadicCube d M : Set _) w) :
    (∫ w in B, Viscous.occupationIntegral (triadicCube d M) a f (ContinuousPath.shift s w)
        ∂law.toMeasure) = ∫ w in B, v (w s) ∂law.toMeasure := by
  let Q := triadicCube d M
  let F := ContinuousPath.canonicalFiltration (alpha := Vec d)
  let Y := Viscous.occupationIntegral (Q : Set (Vec d)) a f
  let X := stoppedPotentialProcess Q a v f
  let e := Real.exp (-a * (s : ℝ))
  obtain ⟨b, hb, hvb⟩ := stopped_potential_bounded M v hv
  obtain ⟨c, hc, hfc⟩ := stopped_potential_bounded M f hf
  have hB' : MeasurableSet B := F.le s _ hB
  have hYm := measurable_occupationIntegral_stopped Q.isOpen a f.continuous.measurable
  have hYb := norm_occupationIntegral_stopped_le (Q := (Q : Set (Vec d))) ha hc hfc
  have hY : Integrable Y law.toMeasure :=
    Integrable.of_bound hYm.aestronglyMeasurable _ (ae_of_all _ hYb)
  have hYs : Integrable (Y ∘ ContinuousPath.shift s) law.toMeasure := Integrable.of_bound
    (hYm.comp (ContinuousPath.measurable_shift_fixed s)).aestronglyMeasurable _
    (ae_of_all _ fun w => hYb (ContinuousPath.shift s w))
  have hV : Integrable (fun w : ContinuousPath (Vec d) => v (w s)) law.toMeasure :=
    Integrable.of_bound
      (v.continuous.measurable.comp (ContinuousPath.measurable_coordinateProcess s)).aestronglyMeasurable
      b (ae_of_all _ fun w => hvb (w s))
  have ht := (stopped_martingale_terminal ha hv hb hc hvb hfc law hm).2.2 s
  have hXY : (∫ w in B, X s w ∂law.toMeasure) = ∫ w in B, Y w ∂law.toMeasure :=
    (setIntegral_congr_ae hB' (ht.mono fun _ hw _ => hw)).trans
      (setIntegral_condExp (F.le s) hY hB)
  have hdiff : ∀ w ∈ B, X s w - Y w = e * (v (w s) - (Y ∘ ContinuousPath.shift s) w) := by
    intro w hw
    change stoppedPotentialProcess Q a v f s w - Viscous.occupationIntegral Q a f w = _
    rw [stoppedPotentialProcess_eq_past hv, stopped_occupation_split Q.isOpen ha
      f.continuous.measurable hc hfc s w, stoppedObservation, ite_eq_left (hBS w hw),
      ite_eq_left (hBS w hw)]
    simp only [Function.comp_apply, Y, e, mul_sub]
    ring
  have hzero : (∫ w in B, e * (v (w s) - (Y ∘ ContinuousPath.shift s) w) ∂law.toMeasure) = 0 := by
    rw [← setIntegral_congr_fun hB' hdiff, integral_sub (hm.integrable s).integrableOn
      hY.integrableOn, hXY, sub_self]
  rw [integral_const_mul, integral_sub hV.integrableOn hYs.integrableOn, mul_eq_zero,
    sub_eq_zero] at hzero
  exact (hzero.resolve_left (Real.exp_pos _).ne').symm

/-- Agreement of killed endpoint integrals on a past event propagates to
every later time, including a zero time increment. -/
private theorem advance (hμ : solvesTests U x μ) (hρ : solvesTests U x ρ)
    (hx : x ∈ (triadicCube d M : Set (Vec d)))
    (s t : ℝ≥0) (B : Set (ContinuousPath (Vec d)))
    (hB : MeasurableSet[ContinuousPath.canonicalFiltration s] B)
    (hprev : ∀ v : C(Vec d, ℝ),
      (∫ w in B, stoppedObservation (triadicCube d M) v s w ∂μ.toMeasure) =
        ∫ w in B, stoppedObservation (triadicCube d M) v s w ∂ρ.toMeasure)
    (g : Vec d → ℝ) (hg : Measurable g) :
    (∫ w in B, stoppedObservation (triadicCube d M) g (s + t) w ∂μ.toMeasure) =
      ∫ w in B, stoppedObservation (triadicCube d M) g (s + t) w ∂ρ.toMeasure := by
  let Q := triadicCube d M
  let S := {w : ContinuousPath (Vec d) | (s : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}
  have hSF : MeasurableSet[ContinuousPath.canonicalFiltration s] S :=
    ContinuousPath.measurableSet_lt_exitTime_canonicalFiltration _ Q.isOpen s
  have hS : MeasurableSet S := ContinuousPath.canonicalFiltration.le s _ hSF
  let shift := ContinuousPath.shift (alpha := Vec d) s
  have hs : Measurable shift := ContinuousPath.measurable_shift_fixed s
  let R (law : PathLaw d) := (law.toMeasure.restrict (S ∩ B)).map shift
  have (law : PathLaw d) : IsFiniteMeasure (R law) := Measure.isFiniteMeasure_map _ _
  have hocc (a : ℝ) (ha : 0 < a) (f : 𝓓(Q, ℝ)) :
      (∫ w, Viscous.occupationIntegral Q a f w ∂(R μ)) =
        ∫ w, Viscous.occupationIntegral Q a f w ∂(R ρ) := by
    obtain ⟨v, hv, hv0, hm⟩ := hμ.2 M hx a ha f
    obtain ⟨v', hv', hv0', hm'⟩ := hρ.2 M hx a ha f
    have heq : v' = v := by
      ext y
      by_cases hy : y ∈ (Q : Set (Vec d))
      · exact (hv' (subset_closure hy)).trans (hv (subset_closure hy)).symm
      · exact (hv0' y hy).trans (hv0 y hy).symm
    subst v'
    let f' : C(Vec d, ℝ) := ⟨f, f.continuous⟩
    have hrep (law : PathLaw d) (hlaw : Martingale (stoppedPotentialProcess Q a v f')
        ContinuousPath.canonicalFiltration law.toMeasure) :
        (∫ w, Viscous.occupationIntegral Q a f w ∂(R law)) =
          ∫ w in B, stoppedObservation Q v s w ∂law.toMeasure := by
      have hY := measurable_occupationIntegral_stopped Q.isOpen a f.continuous.measurable
      calc
        _ = ∫ w in S ∩ B, Viscous.occupationIntegral Q a f (shift w) ∂law.toMeasure :=
          integral_map hs.aemeasurable hY.aestronglyMeasurable
        _ = ∫ w in S ∩ B, v (w s) ∂law.toMeasure :=
          remaining_occupation ha hv0 (f := f') f.zero_on_compl law hlaw s _
            (hSF.inter hB) (fun _ hw => hw.1)
        _ = _ := by
          rw [← Measure.restrict_restrict hS, ← integral_indicator hS]
          apply integral_congr_ae
          exact ae_of_all _ fun w => by
            rw [indicator_apply]
            rfl
    exact (hrep μ hm).trans ((hprev v).trans (hrep ρ hm').symm)
  have hobs := stopped_observation_eq_of_smooth t (R μ) (R ρ)
    (stopped_smooth_observation_eq (R μ) (R ρ) hocc t) g hg
  have hshift (law : PathLaw d) :
      (∫ w, stoppedObservation Q g t w ∂(R law)) =
        ∫ w in B, stoppedObservation Q g (s + t) w ∂law.toMeasure := by
    have hmeas : Measurable (stoppedObservation (Q : Set (Vec d)) g t) :=
      (measurable_stoppedObservation_joint Q.isOpen hg).comp
        (measurable_id.prodMk measurable_const)
    unfold R
    rw [integral_map hs.aemeasurable hmeas.aestronglyMeasurable,
      ← Measure.restrict_restrict hS, ← integral_indicator hS]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by
      rw [indicator_apply, stoppedObservation_add]
      rfl
  exact (hshift μ).symm.trans (hobs.trans (hshift ρ))

private def cylinderEvent (I : Finset ℝ≥0) (A : ℝ≥0 → Set (Vec d)) :
    Set (ContinuousPath (Vec d)) :=
  ⋂ i ∈ I, {w | w i ∈ A i}

private theorem cylinder_past {I : Finset ℝ≥0} {A : ℝ≥0 → Set (Vec d)}
    (hA : ∀ i, MeasurableSet (A i)) {s : ℝ≥0} (hs : ∀ i ∈ I, i ≤ s) :
    MeasurableSet[ContinuousPath.canonicalFiltration s] (cylinderEvent I A) := by
  refine I.measurableSet_biInter fun i hi => ?_
  exact ((ContinuousPath.measurable_coordinateProcess_canonicalFiltration i).mono
    (ContinuousPath.canonicalFiltration.mono (hs i hi)) le_rfl) (hA i)

private theorem initial_observation (hμ : solvesTests U x μ)
    (hx : x ∈ (triadicCube d M : Set (Vec d))) (v : C(Vec d, ℝ)) :
    (∫ w, stoppedObservation (triadicCube d M) v 0 w ∂μ.toMeasure) = v x := by
  have hstart : MeasurableSet {w : ContinuousPath (Vec d) | w 0 = x} :=
    (isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const).measurableSet
  apply integral_eq_const
  filter_upwards [(mem_ae_iff_prob_eq_one hstart).mpr hμ.1] with w hw
  change w 0 = x at hw
  have hpos := (ContinuousPath.exitTime_pos_iff _ (triadicCube d M).isOpen w).mpr
    (show w 0 ∈ (triadicCube d M : Set (Vec d)) by rwa [hw])
  rw [stoppedObservation, ENNReal.coe_zero, ite_eq_left hpos, hw]

/-- At the last past time the new cylinder restriction can be included
in the endpoint test, with strict survival unchanged. -/
private theorem insert_observation (I : Finset ℝ≥0) {A : ℝ≥0 → Set (Vec d)}
    (hA : ∀ i, MeasurableSet (A i)) (s : ℝ≥0) (Q : Opens (Vec d))
    (v : C(Vec d, ℝ)) (law : PathLaw d) :
    (∫ w in cylinderEvent (insert s I) A, stoppedObservation Q v s w ∂law.toMeasure) =
      ∫ w in cylinderEvent I A, stoppedObservation Q ((A s).indicator (⇑v)) s w ∂law.toMeasure := by
  classical
  let E := {w : ContinuousPath (Vec d) | w s ∈ A s}
  have hE : MeasurableSet E := ContinuousPath.measurable_coordinateProcess s (hA s)
  have he : cylinderEvent (insert s I) A = cylinderEvent I A ∩ E := by
    ext w
    simp [cylinderEvent, E, and_comm]
  rw [he, ← setIntegral_indicator hE]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  by_cases hw : w s ∈ A s
  · rw [indicator_of_mem (show w ∈ E from hw), stoppedObservation, stoppedObservation,
      indicator_of_mem hw]
  · rw [indicator_of_notMem (show w ∉ E from hw), stoppedObservation,
      indicator_of_notMem hw, ite_self]

/-- Equality of killed observations on every finite cylinder of the past. -/
private theorem killed_cylinder (hμ : solvesTests U x μ) (hρ : solvesTests U x ρ)
    (hx : x ∈ (triadicCube d M : Set (Vec d)))
    (I : Finset ℝ≥0) (A : ℝ≥0 → Set (Vec d)) (hA : ∀ i, MeasurableSet (A i))
    (t : ℝ≥0) (ht : ∀ i ∈ I, i ≤ t) (g : Vec d → ℝ) (hg : Measurable g) :
    (∫ w in cylinderEvent I A, stoppedObservation (triadicCube d M) g t w ∂μ.toMeasure) =
      ∫ w in cylinderEvent I A, stoppedObservation (triadicCube d M) g t w ∂ρ.toMeasure := by
  induction I using Finset.induction_on_max generalizing t g with
  | empty =>
    have hprev (v : C(Vec d, ℝ)) :=
      (initial_observation hμ hx v).trans (initial_observation hρ hx v).symm
    have h := advance hμ hρ hx 0 t univ MeasurableSet.univ
      (fun v => by simpa only [setIntegral_univ] using hprev v) g hg
    simpa [cylinderEvent] using h
  | insert s I hs ih =>
    have hst := ht s (Finset.mem_insert_self _ _)
    have hB := cylinder_past hA (s := s) (I := insert s I) fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact (hs i hi).le
    have hprev (v : C(Vec d, ℝ)) :=
      (insert_observation I hA s (triadicCube d M) v μ).trans
        ((ih s (fun i hi => (hs i hi).le) _ (v.continuous.measurable.indicator (hA s))).trans
          (insert_observation I hA s (triadicCube d M) v ρ).symm)
    have h := advance hμ hρ hx s (t - s) _ hB hprev g hg
    rwa [add_tsub_cancel_of_le hst] at h

private theorem cylinder_limit (law : PathLaw d) (B : Set (ContinuousPath (Vec d)))
    (t : ℝ≥0) :
    Tendsto (fun n : ℕ => ∫ w in B,
      stoppedObservation (triadicCube d n.succPNat) (fun _ => 1) t w ∂law.toMeasure)
      atTop (𝓝 (law.toMeasure.real B)) := by
  have hc : (∫ _w in B, (1 : ℝ) ∂law.toMeasure) = law.toMeasure.real B := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [← hc]
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun n => ?_) ⟨1, Eventually.of_forall fun n => ?_⟩
    (ae_of_all _ fun w => ?_)
  · have hm : Measurable (stoppedObservation (triadicCube d n.succPNat : Set (Vec d))
        (fun _ => 1) t) :=
      (measurable_stoppedObservation_joint (triadicCube d n.succPNat).isOpen
        measurable_const).comp (measurable_id.prodMk measurable_const)
    exact hm.aestronglyMeasurable
  · exact ae_of_all _ (norm_stoppedObservation_le zero_le_one (fun _ => norm_one.le) t)
  · apply tendsto_const_nhds.congr'
    filter_upwards [stopped_eventually_survives w t] with n hn
    rw [stoppedObservation, ite_eq_left hn]

/-- Exhaustion removes the survival condition on each finite cylinder. -/
private theorem cylinder_eq (hμ : solvesTests U x μ) (hρ : solvesTests U x ρ)
    (I : Finset ℝ≥0) (A : ℝ≥0 → Set (Vec d)) (hA : ∀ i, MeasurableSet (A i)) :
    μ.toMeasure (cylinderEvent I A) = ρ.toMeasure (cylinderEvent I A) := by
  let t := I.sup id
  have ht : ∀ i ∈ I, i ≤ t := fun _ hi => Finset.le_sup (f := id) hi
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  refine tendsto_nhds_unique (cylinder_limit μ _ t) ((cylinder_limit ρ _ t).congr' ?_)
  filter_upwards [stopped_eventually_start_mem x] with n hn
  exact killed_cylinder hρ hμ hn I A hA t ht _ measurable_const

/-- Borel rectangles determine the law of each finite vector of coordinates. -/
private theorem finite_marginals (hμ : solvesTests U x μ) (hρ : solvesTests U x ρ)
    (I : Finset ℝ≥0) :
    μ.toMeasure.map (ContinuousPath.finsetEvaluation I) =
      ρ.toMeasure.map (ContinuousPath.finsetEvaluation I) := by
  classical
  let ev := ContinuousPath.finsetEvaluation (alpha := Vec d) I
  have hm : Measurable ev := Measurable.of_eval fun i =>
    ContinuousPath.measurable_coordinateProcess i.1
  change μ.toMeasure.map ev = ρ.toMeasure.map ev
  have : IsFiniteMeasure (μ.toMeasure.map ev) := Measure.isFiniteMeasure_map _ _
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨A, hA, rfl⟩
    have hbox : MeasurableSet (Set.pi univ A) :=
      MeasurableSet.univ_pi fun i => hA i (mem_univ _)
    let D (i : ℝ≥0) := if hi : i ∈ I then A ⟨i, hi⟩ else univ
    have hD (i : ℝ≥0) : MeasurableSet (D i) := by
      unfold D
      split
      · exact hA _ (mem_univ _)
      · exact MeasurableSet.univ
    have he : ev ⁻¹' Set.pi univ A = cylinderEvent I D := by
      ext w
      simp only [mem_preimage, Set.mem_pi, cylinderEvent, mem_iInter, mem_ofPred_eq]
      constructor
      · intro hw i hi
        unfold D
        rw [dite_eq_left hi]
        exact hw ⟨i, hi⟩ (mem_univ _)
      · intro hw i _
        have hi := hw i.1 i.2
        unfold D at hi
        rw [dite_eq_left i.2] at hi
        exact hi
    rw [Measure.map_apply hm hbox, Measure.map_apply hm hbox, he]
    exact cylinder_eq hμ hρ I D hD
  · rw [Measure.map_apply hm MeasurableSet.univ, Measure.map_apply hm MeasurableSet.univ,
      preimage_univ, measure_univ, measure_univ]

/-- Lemma 7.5, Step 3. Two laws starting at the same point and satisfying
the same stopped potential tests on the centered cubes coincide. -/
theorem stoppedUniqueness : stoppedUniquenessStmt := by
  intro d _ U x μ ρ hμ hρ
  let K (law : PathLaw d) := Kernel.const Unit law.toMeasure
  have hK : K μ = K ρ := by
    apply MarkovProcess.Kernel.eq_of_map_denseFiniteEvaluation_eq
    intro J
    let I := SubMarkovKernelSemigroup.denseTimePhysicalSet J
    let ev := ContinuousPath.finsetEvaluation (alpha := Vec d) I
    have hm : Measurable ev := Measurable.of_eval fun i =>
      ContinuousPath.measurable_coordinateProcess i.1
    change (Kernel.const Unit μ.toMeasure).map ev = (Kernel.const Unit ρ.toMeasure).map ev
    rw [Kernel.map_const _ hm, Kernel.map_const _ hm]
    exact congrArg (Kernel.const Unit) (finite_marginals hμ hρ I)
  exact Subtype.ext (congrArg (fun κ : Kernel Unit (ContinuousPath (Vec d)) => κ ()) hK)

end SpontaneousStochasticity.PathResults.StoppedUniqueness

namespace SpontaneousStochasticity.PathResults

export StoppedUniqueness (stoppedUniqueness)

end SpontaneousStochasticity.PathResults
