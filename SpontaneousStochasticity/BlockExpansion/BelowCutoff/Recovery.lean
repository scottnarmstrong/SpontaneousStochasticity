module

public import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Primitive
import SpontaneousStochasticity.Blocksetup.PotentialMeasurability
import all SpontaneousStochasticity.Dirmean.HolderRepresentative
import Homogenization.Sobolev.Foundations.PoincareMeanZero
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Measurable recovery of continuous potentials from their gradients -/

public section

namespace SpontaneousStochasticity.BlockExpansion.BelowCutoff

open Homogenization MeasureTheory Filter Interfaces.Common
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ} {γ cstar R : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Viscous

private theorem differ_by_constant {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (u w : H1Function U) (h : u.grad =ᵐ[volumeMeasureOn U] w.grad) :
    ∃ c : ℝ, ∀ᵐ x ∂volumeMeasureOn U, u x = w x + c := by
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  let v := u + -w
  have hgrad : v.grad =ᵐ[volumeMeasureOn U] 0 := by
    filter_upwards [h] with x hx
    change u.grad x + (-1 : ℝ) • w.grad x = 0
    rw [hx, neg_one_smul, add_neg_cancel]
  have hzero : v.gradToVectorL2 = 0 := by
    apply Lp.ext
    exact v.coeFn_gradToVectorL2.trans (hgrad.trans (Lp.coeFn_zero _ _ _).symm)
  have hn := (h1CoerciveEstimate_of_isOpenBoundedConvexDomain hU).bound_subAverage v
  rw [hzero, norm_zero, mul_zero, H1MeanZeroFunction.valueL2Norm] at hn
  have he : v.toMeanZero.toScalarL2 = 0 := norm_le_zero_iff.mp hn
  have hu := v.toMeanZero.toH1Function.coeFn_toScalarL2
  rw [H1Function.toMeanZero_toH1Function] at hu
  change (v.toMeanZero.toScalarL2 : Vec d → ℝ) =ᵐ[volumeMeasureOn U] v.subAverage at hu
  rw [he] at hu
  refine ⟨integralAverage U v, ?_⟩
  filter_upwards [hu.symm.trans (Lp.coeFn_zero _ _ _)] with x hx
  change v.subAverage x = 0 at hx
  rw [H1Function.subAverage_apply] at hx
  change u x + (-1 : ℝ) * w x - integralAverage U v = 0 at hx
  linarith only [hx]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a bounded cube the continuous representative, when it exists, can be
read measurably from its scalar L² class, including at the origin. -/
private theorem read_values {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (u : Ω → H1Function U) (hm : @Measurable _ _ _ (borel _) (fun ω => (u ω).toScalarL2)) :
    ∃ f : Ω → Vec d → ℝ, Measurable (Function.uncurry f) ∧
    ∀ ω (v : Vec d → ℝ), Continuous v → (u ω).toFun =ᵐ[volumeMeasureOn U] v →
      Set.EqOn (f ω) v U := by
  classical
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.mp
    hU.isBoundedDomain.isBounded.isCompact_closure
  let : MeasurableSpace (ScalarL2 U) := borel _
  let : BorelSpace (ScalarL2 U) := ⟨rfl⟩
  have h := Dirmean.dirichlet_viscous_inclusion hU
  obtain ⟨T, hT, he⟩ := h.exists_measurable_extend
    (g := (id : C(closure U, ℝ) → C(closure U, ℝ))) measurable_id (fun _ => ⟨0⟩)
  let V := fun ω => T (u ω).toScalarL2
  refine ⟨fun ω => viscousCubeRepExtend (V ω),
    measurable_viscousCubeRep_eval hU (v := V) (h.measurable.comp (hT.comp hm)), ?_⟩
  intro ω v hc hv
  let F : C(closure U, ℝ) := ⟨fun x => v x, hc.comp continuous_subtype_val⟩
  have hF : viscousCubeRepToL2 hU F = (u ω).toScalarL2 := by
    apply Lp.ext
    filter_upwards [viscousCubeRepToL2_ae hU F, (u ω).coeFn_toScalarL2.trans hv,
      ae_restrict_mem (μ := volume) hU.isOpen.measurableSet] with x hx hx' hmem
    exact (hx hmem).trans hx'.symm
  have hV : V ω = F := by
    unfold V
    rw [← hF]
    exact congrFun he F
  intro x hx
  dsimp only
  rw [hV, viscousCubeRepExtend, dite_eq_left hx]
  rfl

private theorem recover_cube {g : Ω → Vec d → Vec d}
    (hm : Measurable (Function.uncurry (fun ω x => HilbertVec.ofVec (g ω x)))) (n : ℕ) :
    ∃ f : Ω → Vec d → ℝ, Measurable (Function.uncurry f) ∧
    ∀ ω (g' : Vec d → Vec d) (v : Vec d → ℝ), g ω =ᵐ[volume] g' →
      Continuous v → Primitive g' v →
      ∀ x ∈ cube (0 : Vec d) n, f ω x = v x - v 0 := by
  have hU := cube_domain (0 : Vec d) n
  obtain ⟨u, hu, hg⟩ := Blocksetup.exists_blocksetup_measurable_potential hU hm
  obtain ⟨f, hf, he⟩ := read_values hU u hu
  have h0 : Measurable (fun ω => f ω 0) := hf.comp measurable_prodMk_right
  refine ⟨fun ω x => f ω x - f ω 0, hf.sub (h0.comp measurable_fst), ?_⟩
  intro ω g' v hω hc hv x hx
  obtain ⟨w, hw, hwg⟩ := hv 0 n
  have heq := hwg.trans (ae_restrict_of_ae hω.symm)
  obtain ⟨c, hconst⟩ := differ_by_constant hU _ _ ((hg ω w heq).trans heq.symm)
  have hf' := he ω (fun y => v y + c) (hc.add continuous_const) (by
    filter_upwards [hconst, hw] with y hy hy'
    rw [hy, hy'])
  dsimp only
  rw [hf' hx, hf' (center_mem _ _), add_sub_add_right_eq_sub]

/-- Recover a pinned potential from a jointly measurable gradient. On the
event of a continuous primitive the recovery works simultaneously at all points. -/
theorem recover {g : Ω → Vec d → Vec d}
    (hm : Measurable (Function.uncurry (fun ω x => HilbertVec.ofVec (g ω x)))) :
    ∃ f : Ω → Vec d → ℝ, Measurable (Function.uncurry f) ∧
    ∀ ω (g' : Vec d → Vec d) (v : Vec d → ℝ), g ω =ᵐ[volume] g' →
      Continuous v → Primitive g' v → ∀ x, f ω x = v x - v 0 := by
  classical
  choose f hf he using recover_cube hm
  let p (n : ℕ) (q : Ω × Vec d) := q.2 ∈ cube (0 : Vec d) n
  have hp (n : ℕ) : MeasurableSet {q | p n q} :=
    measurable_snd (cube_domain _ _).isOpen.measurableSet
  have h (q : Ω × Vec d) : ∃ n, p n q := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * ‖q.2‖) (by norm_num : (1 : ℝ) < 3)
    refine ⟨n, ?_⟩
    unfold p
    rw [cube_ball, Metric.mem_ball, dist_zero_right, zpow_natCast]
    linarith
  refine ⟨fun ω x => f (Nat.find (h (ω,x))) ω x, Measurable.find hf hp h, ?_⟩
  intro ω g' v hω hc hv x
  exact he _ ω g' v hω hc hv x (Nat.find_spec (h (ω,x)))

end SpontaneousStochasticity.BlockExpansion.BelowCutoff
