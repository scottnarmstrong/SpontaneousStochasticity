module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Viscous.Exist.Representative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Uniform differentiability of time-dependent interior data. -/

open Homogenization Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace SpontaneousStochasticity.Sharp.Green

public section
noncomputable section

abbrev I := Icc (0 : ℝ) 1
abbrev J := Ioo (0 : ℝ) 1
abbrev Space (d : ℕ) := Vec d →ᵇ ℝ

variable {d : ℕ} {Q : Set (Vec d)} {f : Vec d → ℝ}
  {F V : ℝ → Vec d → ℝ} {u v w r : ℝ → Space d}
  {z : Vec d} {l a M b : ℝ}

theorem compact_cube (z : Vec d) (l : ℝ) : IsCompact (closure (openCube z l)) := by
  obtain ⟨R, hRpos, hR⟩ := (Viscous.viscousCube_domain z l).2.1
  apply Bornology.IsBounded.isCompact_closure
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => hR x hx i

theorem rev_mem {s : ℝ} (hs : s ∈ I) : 1 - s ∈ I :=
  ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩

/-- A curve and its velocity, both continuous in the uniform norm. -/
structure Regular (u v : ℝ → Space d) : Prop where
  cont : ContinuousOn u I
  vel : ContinuousOn v I
  deriv : ∀ s ∈ J, HasDerivAt u (v s) s

theorem Regular.map (hu : Regular u v) (B : Space d →L[ℝ] Space d) :
    Regular (fun t => B (u t)) (fun t => B (v t)) :=
  ⟨B.continuous.comp_continuousOn hu.cont, B.continuous.comp_continuousOn hu.vel,
    fun s hs => B.hasFDerivAt.comp_hasDerivAt s (hu.deriv s hs)⟩

theorem Regular.sub (hu : Regular u v) (hw : Regular w r) :
    Regular (fun t => u t - w t) (fun t => v t - r t) :=
  ⟨hu.cont.sub hw.cont, hu.vel.sub hw.vel, fun s hs => (hu.deriv s hs).sub (hw.deriv s hs)⟩

theorem back_cont (hu : ContinuousOn u I) : ContinuousOn (fun s => u (1 - s)) I :=
  hu.comp (f := fun s : ℝ => 1 - s) (by fun_prop) fun _ => rev_mem

theorem Regular.back (hu : Regular u v) :
    Regular (fun s => u (1 - s)) (fun s => -v (1 - s)) := by
  refine ⟨back_cont hu.cont, (back_cont hu.vel).neg, fun s hs => ?_⟩
  have ht : 1 - s ∈ J := ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩
  simpa only [neg_smul, one_smul] using!
    (hu.deriv _ ht).scomp s ((hasDerivAt_id' s).const_sub 1)

theorem Regular.eval (hu : Regular u v) (x : Vec d) {s : ℝ} (hs : s ∈ J) :
    HasDerivAt (fun t => u t x) (v s x) s := by
  let E : Space d →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  simpa only [Function.comp_def, E, BoundedContinuousFunction.evalCLM_apply] using!
    E.hasFDerivAt.comp_hasDerivAt s (hu.deriv s hs)

/-- Pack an interior test with its uniform bound. Values outside the class
are immaterial when a curve is only prescribed on a closed interval. -/
def pack (Q : Set (Vec d)) (f : Vec d → ℝ) : Space d := by
  classical
  exact if h : interiorTest Q f then
    BoundedContinuousFunction.ofNormedAddCommGroup f h.1.continuous _
      (h.2.1.exists_bound_of_continuous h.1.continuous).choose_spec
  else 0

theorem pack_eq (hf : interiorTest Q f) : ⇑(pack Q f) = f := by
  unfold pack
  rw [dite_eq_left hf]
  rfl

theorem test_off (hf : interiorTest Q f) {x : Vec d} (hx : x ∉ Q) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (hf.2.2 h))

theorem load_test (hf : interiorTest Q f) (σ : ℝ) :
    interiorTest Q (fun x => -σ * euclideanCoordLaplacian f x) :=
  ⟨contDiff_const.mul (contDiff_euclideanCoordLaplacian hf.1),
    (hasCompactSupport_euclideanCoordLaplacian hf.2.1).mul_left,
    tsupport_mul_subset_right.trans ((tsupport_euclideanCoordLaplacian_subset_tsupport f).trans
      hf.2.2)⟩

@[expose] def load (Q : Set (Vec d)) (σ : ℝ) (f : Vec d → ℝ) : Space d :=
  pack Q (fun x => -σ * euclideanCoordLaplacian f x)

theorem load_eq (hf : interiorTest Q f) (σ : ℝ) :
    ⇑(load Q σ f) = fun x => -σ * euclideanCoordLaplacian f x := pack_eq (load_test hf σ)

private theorem pack_cont (hc : IsCompact (closure Q))
    (hf : ContinuousOn (Function.uncurry F) (I ×ˢ closure Q))
    (ht : ∀ s ∈ I, interiorTest Q (F s)) : ContinuousOn (fun s => pack Q (F s)) I := by
  apply UniformContinuousOn.continuousOn
  rw [Metric.uniformContinuousOn_iff]
  intro ε he
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hc).uniformContinuousOn_of_continuous hf) _ (half_pos he)
  refine ⟨δ, hd, fun s hs t hT hst => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  apply (BoundedContinuousFunction.dist_le (half_pos he).le).mpr
  intro x
  rw [pack_eq (ht s hs), pack_eq (ht t hT)]
  by_cases hx : x ∈ Q
  · exact (hu (s,x) ⟨hs,subset_closure hx⟩ (t,x) ⟨hT,subset_closure hx⟩
      (by simpa [Prod.dist_eq, hd] using hst)).le
  rw [test_off (ht s hs) hx, test_off (ht t hT) hx, dist_self]
  exact (half_pos he).le

private theorem regular_of_eval (hu : ContinuousOn u I) (hv : ContinuousOn v I)
    (hd : ∀ s ∈ J, ∀ x, HasDerivAt (fun t => u t x) (v s x) s) : Regular u v := by
  have hi {s : ℝ} (hs : s ∈ I) : IntervalIntegrable v volume 0 s :=
    (hv.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  have he {s : ℝ} (hs : s ∈ I) : u s = (∫ t in (0 : ℝ)..s, v t) + u 0 := by
    rw [← sub_eq_iff_eq_add]
    ext x
    let E : Space d →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    have eq := E.intervalIntegral_comp_comm (hi hs)
    simp only [E, BoundedContinuousFunction.evalCLM_apply] at eq
    rw [← eq, BoundedContinuousFunction.sub_apply]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      ((hu.eval (continuousOn_const (c := x))).mono (Icc_subset_Icc le_rfl hs.2))
      (fun t ht => hd t ⟨ht.1,ht.2.trans_le hs.2⟩ x)
      (((hv.eval (continuousOn_const (c := x))).mono
        (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)).symm
  refine ⟨hu,hv,fun s hs => ?_⟩
  have hn := Icc_mem_nhds hs.1 hs.2
  have h := intervalIntegral.integral_hasDerivAt_right (hi (Ioo_subset_Icc_self hs))
    ((hv.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hv.continuousAt hn)
  exact (h.add_const (u 0)).congr_of_eventuallyEq (eventually_of_mem hn fun _ => he)

private theorem regular_pack (hc : IsCompact (closure Q))
    (hf : ContinuousOn (Function.uncurry F) (I ×ˢ closure Q))
    (hv : ContinuousOn (Function.uncurry V) (I ×ˢ closure Q))
    (ht : ∀ s ∈ I, interiorTest Q (F s) ∧ interiorTest Q (V s) ∧
      ∀ x, HasDerivWithinAt (fun t => F t x) (V s x) I s) :
    Regular (fun t => pack Q (F t)) (fun t => pack Q (V t)) := by
  refine regular_of_eval (pack_cont hc hf fun s hs => (ht s hs).1)
    (pack_cont hc hv fun s hs => (ht s hs).2.1) fun s hs x => ?_
  have hn := Icc_mem_nhds hs.1 hs.2
  have h := ht s (Ioo_subset_Icc_self hs)
  rw [pack_eq h.2.1]
  exact ((h.2.2 x).hasDerivAt hn).congr_of_eventuallyEq
    (eventually_of_mem hn fun t ht' => congrFun (pack_eq (ht t ht').1) x)

theorem regular_data (hp : heatPath (openCube z l) l a M b F V) :
    Regular (fun s => pack (openCube z l) (F s)) (fun s => pack (openCube z l) (V s)) := by
  apply regular_pack (compact_cube z l) hp.1 hp.2.1
  intro s hs
  obtain ⟨hf,hv,_,_,hd⟩ := hp.2.2.2.2 s hs
  exact ⟨hf,hv,fun x => (hd x).1⟩

/-- The spatial forcing and its time derivative form a uniformly differentiable curve. -/
theorem regular_load (hp : heatPath (openCube z l) l a M b F V) (σ : ℝ) :
    Regular (fun s => load (openCube z l) σ (F s)) (fun s => load (openCube z l) σ (V s)) := by
  refine regular_pack (F := fun s x => -σ * euclideanCoordLaplacian (F s) x)
    (V := fun s x => -σ * euclideanCoordLaplacian (V s) x) (compact_cube z l)
    (continuousOn_const.mul hp.2.2.1) (continuousOn_const.mul hp.2.2.2.1) ?_
  intro s hs
  obtain ⟨hf,hv,_,_,hd⟩ := hp.2.2.2.2 s hs
  exact ⟨load_test hf σ,load_test hv σ,fun x => (hd x).2.1.const_mul _⟩

end
end
end SpontaneousStochasticity.Sharp.Green
