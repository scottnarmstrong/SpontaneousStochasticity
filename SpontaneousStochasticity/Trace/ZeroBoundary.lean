module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.H1.Definitions
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.Truncation.H10Limit

/-!
# Zero boundary values imply zero Sobolev trace

Truncation a positive distance above zero gives a compactly supported
Sobolev function. As the threshold decreases to zero the truncated
functions converge in the Sobolev graph norm.
-/

public section

namespace SpontaneousStochasticity.Trace

open Homogenization MeasureTheory Filter Set
open scoped ENNReal Topology

variable {d : ℕ}

private theorem trace_positive_part_memH10 {z : Vec d} {r : ℝ} (hr : 0 < r)
    (u : H1Function (openCube z r))
    (hc : ContinuousOn u.toFun (closure (openCube z r)))
    (hz : ∀ x ∈ closure (openCube z r), x ∉ openCube z r → u.toFun x = 0)
    (hout : ∀ x ∉ closure (openCube z r), u.toFun x = 0) :
    MemH10 (openCube z r) (fun x => max (u.toFun x) 0) := by
  let Q := openCube z r
  let μ : Measure (Vec d) := volume.restrict Q
  have hQ := trace_openCube_domain z r
  let : IsFiniteMeasure μ := hQ.isFiniteMeasure_restrict_volume
  let c (n : ℕ) : ℝ := 1 / (n + 1)
  have hcpos (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hcz : Tendsto c atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨v, hv, hvg⟩ := exists_h1_max_sub_const hQ u 0
  choose vN hvN hvNg using fun n => exists_h1_max_sub_const hQ u (c n)
  have hN (n : ℕ) : MemH10 Q (vN n).toFun := by
    let K := closure Q ∩ {x | c n ≤ u.toFun x}
    have hcl : IsCompact (closure Q) := by
      rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall z hr]
      exact isCompact_closedBall ..
    have hK : IsCompact K :=
      hcl.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici)
        inter_subset_left
    have hsub : K ⊆ Q := by
      intro x hx
      by_contra hn
      have hh := hx.2
      change c n ≤ u.toFun x at hh
      rw [hz x hx.1 hn] at hh
      exact (not_le_of_gt (hcpos n)) hh
    refine memH10_of_compactSupport hQ (vN n) hK hsub fun x hx => ?_
    have hle : u.toFun x ≤ c n := by
      by_cases hclx : x ∈ closure Q
      · exact le_of_not_ge (fun h => hx ⟨hclx, h⟩)
      · rw [hout x hclx]
        exact (hcpos n).le
    rw [congrFun (hvN n) x, max_eq_right (sub_nonpos.mpr hle)]
  simp only [sub_zero] at hv
  rw [← hv]
  refine memH10_of_tendsto_H1 hQ v vN hN ?_ ?_
  · have hpoint (x : Vec d) : Tendsto (fun n => (vN n).toFun x) atTop (nhds (v.toFun x)) := by
      simp only [hvN, hv]
      have h := (tendsto_const_nhds (x := u.toFun x)).sub hcz
      simpa only [sub_zero] using h.max (tendsto_const_nhds (x := (0 : ℝ)))
    simp_rw [eLpNorm_sub_swap v.toFun]
    refine tendsto_eLpNorm_two_of_tendsto_ae_of_dominated
      (fun n => (vN n).memL2.aestronglyMeasurable) v.memL2 v.memL2.norm ?_
      (Eventually.of_forall hpoint)
    intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hvN n, hv, abs_of_nonneg (le_max_right ..),
      abs_of_nonneg (le_max_right ..)]
    exact max_le_max (sub_le_self _ (hcpos n).le) le_rfl
  · intro i
    have hNg : ∀ᵐ x ∂μ, ∀ n, (vN n).grad x = {y | c n < u.toFun y}.indicator u.grad x :=
      ae_all_iff.2 hvNg
    simp_rw [eLpNorm_sub_swap (fun x => v.grad x i)]
    refine tendsto_eLpNorm_two_of_tendsto_ae_of_dominated
      (fun n => ((vN n).gradMemL2 i).aestronglyMeasurable) (v.gradMemL2 i)
      (u.gradMemL2 i).norm ?_ ?_
    · intro n
      filter_upwards [hNg] with x hx
      rw [hx n]
      by_cases h : c n < u.toFun x
      · rw [indicator_of_mem (show x ∈ {y | c n < u.toFun y} from h)]
      · rw [indicator_of_notMem (show x ∉ {y | c n < u.toFun y} from h), Pi.zero_apply, norm_zero]
        exact norm_nonneg _
    · filter_upwards [hNg, hvg] with x hx h0
      apply tendsto_nhds_of_eventually_eq
      by_cases h : 0 < u.toFun x
      · filter_upwards [hcz.eventually_lt_const h] with n hn
        rw [hx n, h0, indicator_of_mem (show x ∈ {y | c n < u.toFun y} from hn),
          indicator_of_mem (show x ∈ {y | 0 < u.toFun y} from h)]
      · filter_upwards with n
        have hn : ¬ c n < u.toFun x := fun hn => h ((hcpos n).trans hn)
        rw [hx n, h0, indicator_of_notMem (show x ∉ {y | c n < u.toFun y} from hn),
          indicator_of_notMem (show x ∉ {y | 0 < u.toFun y} from h)]

/-- A continuous Sobolev representative with zero boundary values is a
zero-trace function. The representative is taken to be zero outside the
closed cube, with its interior weak gradient left unchanged. -/
private theorem trace_memH10_of_zero_boundary_supported {z : Vec d} {r : ℝ} (hr : 0 < r)
    (u : H1Function (openCube z r))
    (hc : ContinuousOn u.toFun (closure (openCube z r)))
    (hz : ∀ x ∈ closure (openCube z r), x ∉ openCube z r → u.toFun x = 0)
    (hout : ∀ x ∉ closure (openCube z r), u.toFun x = 0) :
    MemH10 (openCube z r) u.toFun := by
  have hpos := trace_positive_part_memH10 hr u hc hz hout
  have hneg := trace_positive_part_memH10 hr (-u)
    (by rw [H1Function.neg_toFun]; exact continuous_neg.comp_continuousOn hc)
    (fun x hx h => by rw [H1Function.neg_toFun]; exact neg_eq_zero.mpr (hz x hx h))
    (fun x hx => by rw [H1Function.neg_toFun]; exact neg_eq_zero.mpr (hout x hx))
  convert memH10_sub hpos hneg using 1
  funext x
  rw [H1Function.neg_toFun]
  change u.toFun x = max (u.toFun x) 0 - max (-u.toFun x) 0
  rcases le_or_gt 0 (u.toFun x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), zero_sub, neg_neg]

private def trace_h1_replace_value {Q : Set (Vec d)} (u : H1Function Q)
    {f : Vec d → ℝ} (hf : u.toFun =ᵐ[volume.restrict Q] f) : H1Function Q where
  toFun := f
  grad := u.grad
  memL2 := u.memL2.ae_eq hf
  gradMemL2 := u.gradMemL2
  hasWeakGradient := by
    intro i φ hφs hφc hφQ
    have h := u.hasWeakGradient i φ hφs hφc hφQ
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hf] with x hx
    rw [hx]

/-- An `H¹` function with a continuous representative vanishing on the
boundary is admissible as a zero-trace weak test on the cube. -/
theorem memH10_trace_of_continuous_zero_boundary {z : Vec d} {r : ℝ} (hr : 0 < r)
    (u : H1Function (openCube z r)) {v : Vec d → ℝ}
    (hc : ContinuousOn v (closure (openCube z r)))
    (hz : ∀ x ∈ closure (openCube z r), x ∉ openCube z r → v x = 0)
    (hae : u.toFun =ᵐ[volume.restrict (openCube z r)] v) :
    MemH10 (openCube z r) u.toFun := by
  let Q := openCube z r
  let f := (closure Q).indicator v
  have he : u.toFun =ᵐ[volume.restrict Q] f := by
    filter_upwards [hae, ae_restrict_mem (trace_openCube_domain z r).isOpen.measurableSet]
      with x hx hxQ
    exact hx.trans (indicator_of_mem (subset_closure hxQ) v).symm
  let w := trace_h1_replace_value u he
  have hc' : ContinuousOn w.toFun (closure Q) := by
    refine hc.congr (fun x hx => ?_)
    exact indicator_of_mem hx _
  have hz' : ∀ x ∈ closure Q, x ∉ Q → w.toFun x = 0 := by
    intro x hx hxQ
    exact (indicator_of_mem hx v).trans (hz x hx hxQ)
  have hout : ∀ x ∉ closure Q, w.toFun x = 0 := fun _ hx => indicator_of_notMem hx _
  obtain ⟨W, hW⟩ := trace_memH10_of_zero_boundary_supported hr w hc' hz' hout
  have he' : W.toH1Function.toFun =ᵐ[volume.restrict Q] u.toFun := by
    exact hW ▸ he.symm
  let W' : H10Function Q :=
    { W with
      toH1Function := trace_h1_replace_value W.toH1Function he'
      tendsto_approx := by
        refine W.tendsto_approx.congr (fun n => eLpNorm_congr_ae ?_)
        filter_upwards [he'] with x hx
        exact congrArg (fun y => W.approx n x - y) hx }
  exact ⟨W', rfl⟩

end SpontaneousStochasticity.Trace
