module

public import SpontaneousStochasticity.Deductions.Current.Statements
import SpontaneousStochasticity.Killedgraph.Generator
import Mathlib.MeasureTheory.Function.L2Space

/-! # The killed generator on the common signed event -/

public section

namespace SpontaneousStochasticity.Deductions.Relaxation

open SpontaneousStochasticity.CurrentResults Interfaces.Killedgraph MeasureTheory Filter
open Homogenization TopologicalSpace
open scoped ENNReal NNReal Topology

variable {d : ℕ} {Q : Opens (Vec d)} {L : Vec d → PathLaw d}
local notation "H" => ScalarL2 (Q : Set (Vec d))

private theorem generator_nonpos {S : ℝ≥0 → H →L[ℝ] H} (hS : isKilledL2Semigroup L Q S)
    {z y : H} (hy : HasPathGeneratorValue L Q z y) : inner ℝ z y ≤ 0 := by
  obtain ⟨orbit, h, hlim⟩ := hy
  rw [Killedgraph.killedgraph_orbit_unique h (hS.2.2.2 z).2] at hlim
  apply le_of_tendsto ((innerSL ℝ z).continuous.continuousAt.tendsto.comp hlim)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change inner ℝ z ((t : ℝ)⁻¹ • (S t z - z)) ≤ 0
  rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have hn := (S t).le_of_opNorm_le (hS.2.2.1 t) z
  exact sub_nonpos.mpr ((real_inner_le_norm z (S t z)).trans (by
    rw [one_mul] at hn
    rw [sq]
    exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)))

private theorem dual_zero {Lr : Vec d → PathLaw d} {S : ℝ≥0 → H →L[ℝ] H}
    (hS : isKilledL2Semigroup Lr Q S)
    (hadj : ∀ z y, HasPathGeneratorValue Lr Q z y ↔ AdjointValue L Q z y)
    {u w : H} (hu : HasPathGeneratorValue L Q u (-w)) : generatorSup L Q u w = 0 := by
  apply le_antisymm
  · refine iSup_le fun z => iSup_le fun y => iSup_le fun hy => EReal.coe_nonpos.mpr ?_
    have he := hy u (-w) hu
    rw [inner_neg_right, real_inner_comm u y, real_inner_comm w z] at he
    linarith only [he, generator_nonpos hS ((hadj z y).mpr hy)]
  · have hz : AdjointValue L Q 0 0 := by
      intro x v _
      rw [inner_zero_left, inner_zero_left]
    exact le_iSup_of_le 0 (le_iSup_of_le 0 (le_iSup_of_le hz (by simp)))

/-- Lemma 10.6. The relaxation gap forces the generator equation. Conversely
the adjoint identity cancels both linear terms, and contraction bounds the supremum. -/
theorem killedGraph (hr : relaxedEnergyStmt) (hsem : killedSemigroupStmt) :
    Current.graphOnPathsStmt := by
  intro d _ hd c hc
  obtain ⟨g, hg⟩ := hr d hd c hc
  obtain ⟨b, hb⟩ := hsem d hd c hc
  refine ⟨⟨min g.1 b.1, lt_min g.2.1 b.2.1, (min_le_left _ _).trans g.2.2⟩, ?_⟩
  intro γ h P hP hγ A hA L hL
  obtain ⟨B, hBA, hs, hm, hp, hlim⟩ :=
    hg γ ⟨h.1, h.2.trans (min_le_left _ _)⟩ P hP A hA L hL
  obtain ⟨E, _, he, hem, hep, hgraph⟩ :=
    hb γ ⟨h.1, h.2.trans (min_le_right _ _)⟩ P hP A hA L hL
  refine ⟨B ∩ E, fun _ hj => hBA hj.1, fun x => and_congr (hs x) (he x), hm.inter hem,
    (mem_ae_iff_prob_eq_one (hm.inter hem)).mp
      (inter_mem ((mem_ae_iff_prob_eq_one hm).mpr hp) ((mem_ae_iff_prob_eq_one hem).mpr hep)), ?_⟩
  intro j hj M Q u w
  obtain ⟨_, ⟨S, hS, _⟩, _, hadj⟩ := hgraph j hj.2 M
  obtain ⟨henergy, hgap⟩ := hlim j hj.1 M u w
  let k : OmegaReg d γ := ⟨j.1, hA j.2⟩
  have pair : inner ℝ u w = ∫ x in (Q : Set (Vec d)), u x * w x := by
    rw [real_inner_comm, L2.inner_def]
    simp only [Real.inner_apply, mul_comm]
  change 0 ≤ _ ∧ currentRelaxation (Q := Q) hγ k u w = _ ↔ _
  rw [← pair]
  constructor
  · rintro ⟨hn, hv⟩
    obtain ⟨x, hx, gap⟩ := (hgap ⟨1, one_pos⟩).1
    change ((2 * 1 * ‖u - x‖ ^ 2 : ℝ) : EReal) ≤
      (currentRelaxation (Q := Q) hγ k u w : EReal) - (inner ℝ u w : EReal) at gap
    rw [hv, EReal.coe_ennreal_ofReal, max_eq_left hn,
      EReal.sub_self (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at gap
    have hz := EReal.coe_le_coe_iff.mp
      (show ((2 * 1 * ‖u - x‖ ^ 2 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) from gap)
    have hux : u = x := by
      by_contra hne
      have hq := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact (not_lt.mpr hz) (by positivity)
    subst x
    rw [isKilledGraphResolvent, sub_add_cancel_left] at hx
    exact hx
  · intro hu
    rw [dual_zero hS hadj hu, mul_zero, add_zero] at henergy
    have hn : 0 ≤ inner ℝ u w := EReal.coe_nonneg.mp
      (henergy ▸ EReal.coe_ennreal_nonneg (currentRelaxation (Q := Q) hγ k u w))
    refine ⟨hn, EReal.coe_ennreal_injective ?_⟩
    rw [henergy, EReal.coe_ennreal_ofReal, max_eq_left hn]

end SpontaneousStochasticity.Deductions.Relaxation
