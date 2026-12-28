module

public import SpontaneousStochasticity.Sharp.Green.Moving
import SpontaneousStochasticity.PathResults.Pointwise.Occupation
import SpontaneousStochasticity.Sharp.Green.Stopped
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The fundamental theorem of calculus for moving Dirichlet loads -/

open Homogenization MeasureTheory MarkovProcess Set Filter Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace SpontaneousStochasticity.PathResults.Pointwise
open Viscous Sharp Sharp.Green
public section
noncomputable section

variable {d : ℕ} {Q : Set (Vec d)} {L : Vec d → PathLaw d}
  {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)}
  {z x : Vec d} {r a h : ℝ}

variable {u v : ℝ → Space d}

/-- Zero extension gives a continuous curve in the uniform norm, including
at the endpoints of the time interval. -/
theorem extend_curve (hQ : IsOpen Q) (hc : IsCompact (closure Q))
    {F : ℝ → Vec d → ℝ} (hf : ContinuousOn (Function.uncurry F) (Ici 0 ×ˢ closure Q))
    (hz : ∀ s ∈ Ici (0 : ℝ), ∀ x ∈ closure Q, x ∉ Q → F s x = 0) (h : ℝ) :
    ∃ u : ℝ → Space d, ContinuousOn u (Icc 0 h) ∧
      ∀ s ∈ Icc 0 h, ⇑(u s) = Q.indicator (F s) := by
  have hex (s : ℝ) : ∃ f : Space d, s ∈ Icc 0 h → ⇑f = Q.indicator (F s) := by
    by_cases hs : s ∈ Icc 0 h
    · have hcont : ContinuousOn (F s) (closure Q) :=
        hf.comp (f := fun x => (s,x)) (continuousOn_const.prodMk continuousOn_id)
          (fun _ hx => ⟨hs.1, hx⟩)
      have hi := continuous_indicator (s := Q) (fun x hx =>
        hz s hs.1 x hx.1 (by simpa only [hQ.interior_eq] using hx.2)) hcont
      obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hcont
      have hb (x) : ‖Q.indicator (F s) x‖ ≤ max C 0 := by
        by_cases hx : x ∈ Q
        · rw [indicator_of_mem hx]
          exact (hC x (subset_closure hx)).trans (le_max_left _ _)
        rw [indicator_of_notMem hx, norm_zero]
        exact le_max_right _ _
      exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hi _ hb, fun _ => rfl⟩
    exact ⟨0, fun hs' => (hs hs').elim⟩
  choose u hu using hex
  refine ⟨u, UniformContinuousOn.continuousOn ?_, hu⟩
  rw [Metric.uniformContinuousOn_iff]
  intro ε he
  have hc' := (isCompact_Icc (a := 0) (b := h)).prod hc
  obtain ⟨δ, hd, ht⟩ := Metric.uniformContinuousOn_iff.mp
    (hc'.uniformContinuousOn_of_continuous (hf.mono (fun _ hp => ⟨hp.1.1, hp.2⟩)))
    _ (half_pos he)
  refine ⟨δ, hd, fun s hs t hT hst => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  apply (BoundedContinuousFunction.dist_le (half_pos he).le).mpr
  intro y
  rw [hu s hs, hu t hT]
  by_cases hy : y ∈ Q
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    exact (ht (s,y) ⟨hs,subset_closure hy⟩ (t,y) ⟨hT,subset_closure hy⟩
      (by simpa [Prod.dist_eq, hd] using hst)).le
  rw [indicator_of_notMem hy, indicator_of_notMem hy, dist_self]
  exact (half_pos he).le

/-- Evaluation commutes with the integral of a continuous curve. Thus a
continuous velocity verified pointwise is also the uniform derivative. -/
theorem uniform_deriv (hu : ContinuousOn u (Icc 0 h)) (hv : ContinuousOn v (Icc 0 h))
    (hd : ∀ s ∈ Ioo 0 h, ∀ y, HasDerivAt (fun t => u t y) (v s y) s) :
    ∀ s ∈ Ioo 0 h, HasDerivAt u (v s) s := by
  have hi {s : ℝ} (hs : s ∈ Icc 0 h) : IntervalIntegrable v volume 0 s :=
    (hv.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  have he {s : ℝ} (hs : s ∈ Icc 0 h) : u s = (∫ t in (0 : ℝ)..s, v t) + u 0 := by
    rw [← sub_eq_iff_eq_add]
    ext y
    let E : Space d →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ y
    have eq := E.intervalIntegral_comp_comm (hi hs)
    simp only [E, BoundedContinuousFunction.evalCLM_apply] at eq
    rw [← eq, BoundedContinuousFunction.sub_apply]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      ((hu.eval (continuousOn_const (c := y))).mono (Icc_subset_Icc le_rfl hs.2))
      (fun t ht => hd t ⟨ht.1, ht.2.trans_le hs.2⟩ y)
      (((hv.eval (continuousOn_const (c := y))).mono
        (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)).symm
  intro s hs
  have hn := Icc_mem_nhds hs.1 hs.2
  have H := intervalIntegral.integral_hasDerivAt_right (hi (Ioo_subset_Icc_self hs))
    ((hv.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hv.continuousAt hn)
  exact (H.add_const (u 0)).congr_of_eventuallyEq (eventually_of_mem hn fun _ => he)

theorem reverse_mem {s : ℝ} (hs : s ∈ Icc 0 h) : h - s ∈ Icc 0 h :=
  ⟨sub_nonneg.mpr hs.2, sub_le_self h hs.1⟩

private theorem trans_backward (hL : IsViscousPathFamily hg j ν L) (hQ : IsOpen Q)
    (hx : x ∈ Q) (hu : ContinuousOn u (Icc 0 h))
    (hz : ∀ s ∈ Icc 0 h, ∀ y ∉ Q, u s y = 0) :
    ContinuousOn (fun t => trans hQ L x t (u (h-t))) (Icc 0 h) := by
  have hc : ContinuousOn (fun t => u (h-t)) (Icc 0 h) :=
    hu.comp (f := fun t => h-t) (by fun_prop) fun _ => reverse_mem
  intro s hs
  have ht := (trans_cont hL hQ hx _ (hz _ (reverse_mem hs))).continuousWithinAt
    (x := s) (s := Icc 0 h)
  apply ht.tendsto.congr_dist
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun t => trans_dist hQ L x t (u (h-s)) (u (h-t)))
    (by simpa using (tendsto_const_nhds (x := u (h-s))).dist (hc s hs))

/-- The expected occupation with a backward moving load has two increments,
one from stopping and one from the change in the load. -/
theorem moving [NeZero d] (hd : 2 ≤ d) (hL : IsViscousPathFamily hg j ν L)
    (hr : 0 < r) (hh : 0 < h) (hx : x ∈ openCube z r)
    {B : Space d →L[ℝ] Space d} (hB : Represents (openCube z r) L B)
    (hu : ContinuousOn u (Icc 0 h)) (hv : ContinuousOn v (Icc 0 h))
    (hz : ∀ s ∈ Icc 0 h, ∀ y ∉ openCube z r, u s y = 0)
    (hdv : ∀ s ∈ Ioo 0 h, HasDerivAt u (a • v s) s) :
    let T := trans (viscousCube_domain z r).1 L x
    let k := fun s => T s (u (h-s)) + a * T s (B (v (h-s)))
    ContinuousOn k (Icc 0 h) ∧
      T h (B (u 0)) = B (u h) x - ∫ s in Ioc (0 : ℝ) h, k s := by
  let hQ := (viscousCube_domain z r).1
  let T := trans hQ L x
  let k := fun s => T s (u (h-s)) + a * T s (B (v (h-s)))
  have cg := trans_backward hL hQ hx (B.continuous.comp_continuousOn hu)
    (fun _ _ _ hy => hB.outside _ hy)
  have ck : ContinuousOn k (Icc 0 h) := (trans_backward hL hQ hx hu hz).add
    (continuousOn_const.mul (trans_backward hL hQ hx (B.continuous.comp_continuousOn hv)
      (fun _ _ _ hy => hB.outside _ hy)))
  have dg (s) (hs : s ∈ Ioo 0 h) :
      HasDerivAt (fun t => T t (B (u (h-t)))) (-k s) s := by
    have hr' : h-s ∈ Ioo 0 h := ⟨sub_pos.mpr hs.2, sub_lt_self h hs.1⟩
    have du : HasDerivAt (fun t => B (u (h-t))) (-(a • B (v (h-s)))) s := by
      have H := B.hasFDerivAt.comp_hasDerivAt (h-s) (hdv _ hr')
      simpa only [neg_smul, one_smul, map_smul, Function.comp_def] using!
        H.scomp s ((hasDerivAt_id' s).const_sub h)
    have df := fixed_deriv hd hL hr hx hB _ (hz _ (Ioo_subset_Icc_self hr')) hs.1
    have dc := trans_cont hL hQ hx (-(a • B (v (h-s)))) (by
      intro y hy
      simp only [BoundedContinuousFunction.neg_apply, BoundedContinuousFunction.smul_apply,
        hB.outside _ hy, smul_zero, neg_zero])
    have H := varying_deriv (h := 1) (L := L) (x := x) hQ du
      (b := -(T s (u (h-s)))) (by simpa only [mul_one] using df)
      (by simpa only [mul_one] using dc.continuousAt (x := s))
    simpa only [mul_one, map_neg, map_smul, smul_eq_mul, k, T, neg_add] using H
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le cg dg
    (ck.neg.intervalIntegrable_of_Icc hh.le)
  rw [intervalIntegral.integral_of_le hh.le, integral_neg, sub_self, sub_zero] at e
  have e0 : T 0 (B (u h)) = B (u h) x := by
    rw [show T = trans hQ L x from rfl, trans_eq, killed_zero hL hQ hx]
  change -(∫ s in Ioc (0 : ℝ) h, k s) = T h (B (u 0)) - T 0 (B (u h)) at e
  rw [e0] at e
  exact ⟨ck, by linarith only [e]⟩

end
end
end SpontaneousStochasticity.PathResults.Pointwise
