module

public import SpontaneousStochasticity.Resolvent.Killed.Representative
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import SpontaneousStochasticity.Resolvent.Killed.MeasurableClass
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Measurable continuous Dirichlet representatives

The inclusion from continuous zero-boundary functions into scalar L² is
continuous and injective. Its inverse on the range is measurable, so a
measurable family of scalar classes yields measurable continuous functions.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory TopologicalSpace
open ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} {gamma : ℝ} {Q : Set (Vec d)} {lam : ℝ}

section Inclusion

variable [CompactSpace (closure Q)] [IsFiniteMeasure (volume.restrict Q)]

private noncomputable def killedRepExtend (v : C(closure Q, ℝ)) (x : Vec d) : ℝ :=
  open Classical in
  if hx : x ∈ closure Q then v ⟨x, hx⟩ else 0

omit [CompactSpace (closure Q)] [IsFiniteMeasure (volume.restrict Q)] in
private theorem killedRepExtend_of_mem (v : C(closure Q, ℝ)) {x : Vec d}
    (hx : x ∈ closure Q) : killedRepExtend v x = v ⟨x, hx⟩ :=
  dite_eq_left hx

private theorem killedRepExtend_memLp (v : C(closure Q, ℝ)) :
    MemLp (killedRepExtend v) 2 (volume.restrict Q) := by
  classical
  have hm : Measurable (killedRepExtend v) :=
    Measurable.dite v.continuous.measurable measurable_const isClosed_closure.measurableSet
  refine MemLp.of_bound hm.aestronglyMeasurable ‖v‖ (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ closure Q
  · rw [killedRepExtend_of_mem v hx]
    exact ContinuousMap.norm_coe_le_norm v _
  · rw [killedRepExtend, dite_eq_right hx, norm_zero]
    exact norm_nonneg _

private noncomputable def killedRepInclusion (v : C(closure Q, ℝ)) : ScalarL2 Q :=
  (killedRepExtend_memLp v).toLp (killedRepExtend v)

private theorem killedRepInclusion_ae (v : C(closure Q, ℝ)) :
    killedRepInclusion v =ᵐ[volume.restrict Q] killedRepExtend v :=
  (killedRepExtend_memLp v).coeFn_toLp

private theorem killedRepInclusion_continuous (hQ : IsOpen Q) :
    Continuous (killedRepInclusion (Q := Q)) := by
  let K := measureUnivNNReal (volume.restrict Q) ^ ((2 : ENNReal).toReal⁻¹)
  have hK : LipschitzWith K (killedRepInclusion (Q := Q)) := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [dist_eq_norm, dist_eq_norm]
    apply Lp.norm_le_of_ae_bound (norm_nonneg (v - w))
    filter_upwards [Lp.coeFn_sub (killedRepInclusion v) (killedRepInclusion w),
      killedRepInclusion_ae v, killedRepInclusion_ae w,
      ae_restrict_mem hQ.measurableSet] with x hx hv hw hxQ
    rw [hx, Pi.sub_apply, hv, hw, killedRepExtend_of_mem v (subset_closure hxQ),
      killedRepExtend_of_mem w (subset_closure hxQ)]
    exact ContinuousMap.norm_coe_le_norm (v - w) ⟨x, subset_closure hxQ⟩
  exact hK.continuous

end Inclusion

/-- A family of continuous Dirichlet representatives is measurable whenever
its classes are measurable in scalar L². -/
theorem killed_measurable_closedCubeRep {P : Type*} [MeasurableSpace P]
    (hQ : IsOpenBoundedConvexDomain Q) {u : P → ScalarL2 Q} (hu : Measurable u)
    {v : P → C(closure Q, ℝ)}
    (hb : ∀ p (x : closure Q), (x : Vec d) ∉ Q → v p x = 0)
    (hae : ∀ p, ∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ closure Q, u p x = v p ⟨x, hx⟩) :
    Measurable v := by
  let : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.1 hQ.isBoundedDomain.isBounded.isCompact_closure
  let := hQ.isFiniteMeasure_restrict_volume
  let S : Set C(closure Q, ℝ) := {w | ∀ x : closure Q, (x : Vec d) ∉ Q → w x = 0}
  have hS : IsClosed S := by
    change IsClosed {w : C(closure Q, ℝ) | ∀ x : closure Q, (x : Vec d) ∉ Q → w x = 0}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro x
    by_cases hx : (x : Vec d) ∈ Q
    · simp only [hx, not_true_eq_false, false_implies, Set.ofPred_true]
      exact isClosed_univ
    · simpa only [hx, not_false_eq_true, true_implies] using
        (isClosed_eq (continuous_eval_const x) (continuous_const (y := (0 : ℝ))) :
          IsClosed {w : C(closure Q, ℝ) | w x = 0})
  have hi : Set.InjOn (killedRepInclusion (Q := Q)) S := by
    intro w hw z hz he
    apply killed_rep_ext hQ.isOpen (fun x hx => (hw x hx).trans (hz x hx).symm)
    have h := (killedRepInclusion_ae w).symm.trans
      ((Lp.ext_iff.1 he).trans (killedRepInclusion_ae z))
    filter_upwards [h] with x hx hxQ
    rwa [killedRepExtend_of_mem w hxQ, killedRepExtend_of_mem z hxQ] at hx
  let : CompleteSpace C(closure Q, ℝ) :=
    (completeSpace_congr (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact
      (closure Q) ℝ)).2 inferInstance
  let : IsCompletelyMetrizableSpace C(closure Q, ℝ) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  let : LocallyCompactSpace (closure Q) := isClosed_closure.locallyCompactSpace
  let : PolishSpace C(closure Q, ℝ) := ⟨⟩
  have hm := (killedRepInclusion_continuous hQ.isOpen).continuousOn.measurableEmbedding
    hS.measurableSet hi
  let V (p : P) : S := ⟨v p, hb p⟩
  have hV : Measurable V := by
    apply hm.measurable_comp_iff.1
    have huV (p : P) : killedRepInclusion (v p) = u p := by
      apply Lp.ext
      filter_upwards [killedRepInclusion_ae (v p), hae p,
        ae_restrict_mem hQ.isOpen.measurableSet] with x hx hxe hxQ
      rw [hx, killedRepExtend_of_mem (v p) (subset_closure hxQ), ← hxe]
    have he : S.domRestrict killedRepInclusion ∘ V = u := funext huV
    rwa [he]
  exact measurable_subtype_coe.comp hV

/-- Joint measurability of the continuous representative as a function-valued
map, with the bounded-load subtype carrying the scalar L² sigma-algebra. -/
theorem killedResolventRep_measurable [NeZero d] (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) :
    let Q := openCube z r
    Measurable (fun p : OmegaReg d gamma × Set.Ioi (0 : ℝ) ×
        {f : ScalarL2 Q // MemLp f ∞ (volume.restrict Q)} =>
      killedResolventRep hd hgamma p.1 z hr p.2.1.property hlam p.2.2.1 p.2.2.property) := by
  dsimp only
  let Q := openCube z r
  let P := OmegaReg d gamma × Set.Ioi (0 : ℝ) ×
    {f : ScalarL2 Q // MemLp f ∞ (volume.restrict Q)}
  let load (p : P) := (p.1, p.2.1, p.2.2.1)
  have hl : Measurable load := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))
  let R (p : OmegaReg d gamma × Set.Ioi (0 : ℝ) × ScalarL2 Q) :=
    killedResolvent hgamma p.1 z r p.2.1.property hlam p.2.2
  have hrm : Measurable R := killedResolvent_measurable hgamma z r hlam
  let V (p : P) :=
    killedResolventRep hd hgamma p.1 z hr p.2.1.property hlam p.2.2.1 p.2.2.property
  change Measurable V
  have hL : Measurable (toL2 (U := Q) ∘ R ∘ load) :=
    toL2.continuous.measurable.comp (hrm.comp hl)
  apply killed_measurable_closedCubeRep (killed_openCube_domain z r) hL
  · intro p
    exact ((killedResolventRep_spec hd hgamma p.1 z hr p.2.1.property hlam p.2.2.1
      p.2.2.property (V p)).2 rfl).1
  · intro p
    exact ((killedResolventRep_spec hd hgamma p.1 z hr p.2.1.property hlam p.2.2.1
      p.2.2.property (V p)).2 rfl).2

/-- Joint measurability in the regular sample, viscosity, start, and bounded load. -/
theorem killedResolventRep_measurable_eval [NeZero d] (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) :
    let Q := openCube z r
    Measurable (fun p : (OmegaReg d gamma × Set.Ioi (0 : ℝ) ×
        {f : ScalarL2 Q // MemLp f ∞ (volume.restrict Q)}) × closure Q =>
      killedResolventRep hd hgamma p.1.1 z hr p.1.2.1.property hlam
        p.1.2.2.1 p.1.2.2.property p.2) :=
  by
    let : CompactSpace (closure (openCube z r)) :=
      isCompact_iff_compactSpace.1
        (killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
    exact continuous_eval.measurable.comp
      (((killedResolventRep_measurable hd hgamma z hr hlam).comp measurable_fst).prodMk measurable_snd)

end SpontaneousStochasticity.Resolvent
