module

public import SpontaneousStochasticity.PathResults.Pairing.Operator
import SpontaneousStochasticity.Sharp.Green.Duality
import SpontaneousStochasticity.Viscous.Exist.Representative
import Mathlib.Topology.Algebra.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Uniform differentiation of Dirichlet heat loads -/

public section

namespace SpontaneousStochasticity.PathResults.Pairing

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ} {Q : Set (Vec d)} {z : Vec d} {r a h : ℝ}
  {f g : Wave d} {G R : Wave d → Wave d}

variable {F V : ℝ → Wave d}

/-- A continuous family with zero trace on the faces of the cube. -/
structure Trace (Q : Set (Vec d)) (h : ℝ) (F : ℝ → Wave d) : Prop where
  cont : ContinuousOn (Function.uncurry F) (Icc 0 h ×ˢ closure Q)
  spatial : ∀ s ∈ Icc 0 h, Continuous (F s)
  zero : ∀ s ∈ Icc 0 h, ∀ x ∈ closure Q, x ∉ Q → F s x = 0

abbrev supQ (Q : Set (Vec d)) (f : Wave d) := (eLpNorm f ∞ (volume.restrict Q)).toReal

/-- Every iterated heat Laplacian has zero trace and evolves by the next Laplacian. -/
theorem heat_trace (heat : dirichletHeatStmt) (hd : 2 ≤ d) (hr : 0 < r) (ha : 0 < a)
    (hf : smoothTest (openCube z r) f) (h : ℝ) (k : ℕ) :
    let D := fun s => lap^[k] (dirichletHeat z r a f s)
    Trace (openCube z r) h D ∧
    (∀ s ∈ Icc 0 h, ∀ x ∈ openCube z r, ‖D s x‖ ≤ supQ (openCube z r) (lap^[k] f)) ∧
    (∀ s ∈ Ioo 0 h, ∀ x ∈ openCube z r,
      HasDerivAt (fun t => D t x) ((a : ℂ) * lap (D s) x) s) := by
  have H := (heat d hd z r a hr ha f hf).2.2.2.2.2 k
  refine ⟨⟨H.1.mono (prod_mono Icc_subset_Ici_self (Subset.refl _)), ?_,
    fun s hs => (H.2 s hs.1).2.1⟩,
    fun s hs x hx => (H.2 s hs.1).2.2.1 x (subset_closure hx),
    fun s hs x hx => ((H.2 s hs.1.le).2.2.2.1 x (subset_closure hx)).hasDerivAt
      (Ici_mem_nhds hs.1)⟩
  intro s hs
  have aux (u : Wave d) (hu : ContDiff ℝ (⊤ : ℕ∞) u) : ContDiff ℝ (⊤ : ℕ∞) (lap u) := by
    have hu₁ := contDiff_euclideanCoordLaplacian (Complex.reCLM.contDiff.comp hu)
    have hu₂ := contDiff_euclideanCoordLaplacian (Complex.imCLM.contDiff.comp hu)
    exact (Complex.ofRealCLM.contDiff.comp hu₁).add
      ((Complex.ofRealCLM.contDiff.comp hu₂).mul contDiff_const)
  exact (show ContDiff ℝ (⊤ : ℕ∞) (lap^[k] (dirichletHeat z r a f s)) from by
    clear H
    induction k with
    | zero => exact (heat d hd z r a hr ha f hf).2.2.1 s hs.1
    | succ k ih => rw [Function.iterate_succ_apply']; exact aux _ ih).continuous

private theorem lap_eqOn (ho : IsOpen Q) (he : EqOn f g Q) : EqOn (lap f) (lap g) Q := by
  intro x hx
  have he' : f =ᶠ[𝓝 x] g := eventually_of_mem (ho.mem_nhds hx) fun _ hy => he hy
  have aux {u v : Vec d → ℝ} (hu : u =ᶠ[𝓝 x] v) :
      euclideanCoordLaplacian u x = euclideanCoordLaplacian v x := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : euclideanCoordDeriv i u =ᶠ[𝓝 x] euclideanCoordDeriv i v :=
      hu.fderiv.mono fun y hy => congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i)) hy
    exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i)) hi.fderiv.self_of_nhds
  unfold lap
  have hr := aux (he'.fun_comp Complex.re)
  have hi := aux (he'.fun_comp Complex.im)
  simp only [Function.comp_def] at hr hi
  rw [hr, hi]

theorem initial_green (heat : dirichletHeatStmt) (hd : 2 ≤ d) (hr : 0 < r) (ha : 0 < a)
    (hf : smoothTest (openCube z r) f) (C : Control (openCube z r) G) :
    G (lap (dirichletHeat z r a f 0)) = G (lap f) := by
  have ho := (viscousCube_domain z r).1
  have he := lap_eqOn ho ((heat d hd z r a hr ha f hf).1.mono subset_closure)
  have hc : Continuous (lap (dirichletHeat z r a f 0)) :=
    (heat_trace heat hd hr ha hf 0 1).1.spatial 0 ⟨le_rfl, le_rfl⟩
  have hm := mem_cont z r hc
  exact C.congr ho hm (hm.ae_eq ((ae_restrict_mem ho.measurableSet).mono fun _ hx => he hx)) he

/-- Zero extension turns continuous dependence on the closed cube into
continuity in the uniform norm on the whole space. -/
theorem Trace.extend (H : Trace (openCube z r) h F) :
    ∃ u : ℝ → Space d, ContinuousOn u (Icc 0 h) ∧
      ∀ s ∈ Icc 0 h, ⇑(u s) = (openCube z r).indicator (F s) := by
  classical
  let Q := openCube z r
  have ex (s : ℝ) (hs : s ∈ Icc 0 h) : ∃ v : Space d, ⇑v = Q.indicator (F s) := by
    have hc : Continuous (Q.indicator (F s)) := by
      apply continuous_indicator _ (H.spatial s hs).continuousOn
      rw [(viscousCube_domain z r).1.frontier_eq]
      exact fun x hx => H.zero s hs x hx.1 hx.2
    obtain ⟨B,hB⟩ := (Green.compact_cube z r).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc (max B 0) ?_, rfl⟩
    intro x
    by_cases hx : x ∈ Q
    · exact (hB _ (subset_closure hx)).trans (le_max_left _ _)
    rw [indicator_of_notMem hx, norm_zero]
    exact le_max_right _ _
  choose! u hu using ex
  refine ⟨u, UniformContinuousOn.continuousOn ?_, hu⟩
  rw [Metric.uniformContinuousOn_iff]
  intro ε he
  obtain ⟨δ, hd, hb⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (Green.compact_cube z r)).uniformContinuousOn_of_continuous H.cont)
    _ (half_pos he)
  refine ⟨δ, hd, fun s hs t ht hst => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  apply (BoundedContinuousFunction.dist_le (half_pos he).le).mpr
  intro x
  rw [hu s hs, hu t ht]
  by_cases hx : x ∈ Q
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    exact (hb (s,x) ⟨hs,subset_closure hx⟩ (t,x) ⟨ht,subset_closure hx⟩
      (by simpa [Prod.dist_eq, hd] using hst)).le
  rw [indicator_of_notMem hx, indicator_of_notMem hx, dist_self]
  exact (half_pos he).le

private theorem uniform_deriv {u v : ℝ → Space d}
    (hu : ContinuousOn u (Icc 0 h)) (hv : ContinuousOn v (Icc 0 h))
    (hd : ∀ s ∈ Ioo 0 h, ∀ x, HasDerivAt (fun t => u t x) (v s x) s) :
    ∀ s ∈ Ioo 0 h, HasDerivAt u (v s) s := by
  have hi {s : ℝ} (hs : s ∈ Icc 0 h) : IntervalIntegrable v volume 0 s :=
    (hv.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  have he {s : ℝ} (hs : s ∈ Icc 0 h) : u s = (∫ t in (0 : ℝ)..s, v t) + u 0 := by
    rw [← sub_eq_iff_eq_add]
    ext1 x
    let E : Space d →L[ℝ] ℂ := BoundedContinuousFunction.evalCLM ℝ x
    have eq := E.intervalIntegral_comp_comm (hi hs)
    simp only [E, BoundedContinuousFunction.evalCLM_apply] at eq
    rw [← eq, BoundedContinuousFunction.sub_apply]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      ((hu.eval (continuousOn_const (c := x))).mono (Icc_subset_Icc le_rfl hs.2))
      (fun t ht => hd t ⟨ht.1,ht.2.trans_le hs.2⟩ x)
      (((hv.eval (continuousOn_const (c := x))).mono
        (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)).symm
  intro s hs
  have hn := Icc_mem_nhds hs.1 hs.2
  have H := intervalIntegral.integral_hasDerivAt_right (hi (Ioo_subset_Icc_self hs))
    ((hv.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hv.continuousAt hn)
  exact (H.add_const (u 0)).congr_of_eventuallyEq (eventually_of_mem hn fun _ => he)

private theorem Trace.map_eq (H : Trace (openCube z r) h F)
    (C : Control (openCube z r) G) {s : ℝ} (hs : s ∈ Icc 0 h) {u : Space d}
    (hu : ⇑u = (openCube z r).indicator (F s)) : ⇑(C.operator u) = G (F s) := by
  rw [C.operator_apply]
  apply C.congr (viscousCube_domain z r).1 (mem_cube _ u) (mem_cont _ _ (H.spatial s hs))
  rw [hu]
  exact fun _ hx => indicator_of_mem hx _

theorem Trace.green_cont (H : Trace (openCube z r) h F) (C : Control (openCube z r) G) :
    ContinuousOn (Function.uncurry (fun t => G (F t))) (Icc 0 h ×ˢ univ) := by
  obtain ⟨u, hcu, hu⟩ := H.extend
  have hc := C.operator.continuous.comp_continuousOn hcu
  apply ((hc.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst (Icc 0 h ×ˢ (univ : Set (Vec d))) _ from fun _ hp => hp.1)).eval
      continuous_snd.continuousOn).congr
  exact fun p hp => congrFun (H.map_eq C hp.1 (hu _ hp.1)).symm p.2

/-- Apply the bounded Green operator to a differentiable family of loads
and evaluate the resulting derivative at any point. -/
theorem Trace.green_deriv (H : Trace (openCube z r) h F) (K : Trace (openCube z r) h V)
    (C : Control (openCube z r) G)
    (hd : ∀ s ∈ Ioo 0 h, ∀ x ∈ openCube z r,
      HasDerivAt (fun t => F t x) ((a : ℂ) * V s x) s) :
    ∀ s ∈ Ioo 0 h, ∀ x, HasDerivAt (fun t => G (F t) x) ((a : ℂ) * G (V s) x) s := by
  obtain ⟨u, hcu, hu⟩ := H.extend
  obtain ⟨v, hcv, hv⟩ := K.extend
  have du : ∀ s ∈ Ioo 0 h, HasDerivAt u ((a : ℂ) • v s) s := by
    refine uniform_deriv hcu ((continuousOn_const (c := (a : ℂ))).smul hcv) ?_
    intro s hs x
    have hn := Icc_mem_nhds hs.1 hs.2
    rw [BoundedContinuousFunction.smul_apply, hv s (Ioo_subset_Icc_self hs)]
    by_cases hx : x ∈ openCube z r
    · rw [indicator_of_mem hx]
      apply (hd s hs x hx).congr_of_eventuallyEq
      filter_upwards [hn] with t ht
      rw [hu t ht, indicator_of_mem hx]
    rw [indicator_of_notMem hx, smul_zero]
    apply (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [hn] with t ht
    rw [hu t ht, indicator_of_notMem hx]
  intro s hs x
  let T := (BoundedContinuousFunction.evalCLM ℂ x).comp C.operator
  have dt : HasDerivAt (fun t => T (u t)) (T ((a : ℂ) • v s)) s :=
    (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (du s hs)
  rw [map_smul, show T (v s) = G (V s) x from
    congrFun (K.map_eq C (Ioo_subset_Icc_self hs) (hv _ (Ioo_subset_Icc_self hs))) x] at dt
  apply dt.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
  exact congrFun (H.map_eq C ht (hu _ ht)).symm x

end

end SpontaneousStochasticity.PathResults.Pairing
