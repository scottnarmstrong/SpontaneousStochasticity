module

public import SpontaneousStochasticity.Deductions.Occupation.Mass
public import SpontaneousStochasticity.Deductions.Occupation.Compact
import SpontaneousStochasticity.UniformRates.Suprema.Modulus
public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.Strongrate.SampleBounds
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicSphereNorm

/-! # Compactness of the positive-viscosity resolvent on any centered cube -/

public section

namespace SpontaneousStochasticity.Deductions.Occupation

open SpontaneousStochasticity.UniformRates
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set Pairing
open DivergenceFormProcess.Form ZeroTraceSobolev Filter
open scoped ENNReal Matrix.Norms.Elementwise Topology

variable {d : ℕ} {Q : Set (Vec d)}

private theorem residual_equation {k : CoeffField d} {ν : ℝ} {f : ScalarL2 Q}
    {u : ZeroTraceSobolev Q}
    (hu : IsAlphaShiftedWeakSolution (fun x => ν • (1 : Mat d) + k x) Q 1 f u) :
    solvesDirichlet ν k (f - toL2 u) 0 u := by
  intro v
  rw [inner_zero_left, sub_zero, inner_sub_left]
  have h := hu v
  rw [one_mul, add_comm] at h
  exact eq_sub_of_add_eq h

variable [NeZero d] {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : OmegaReg d γ)

variable {r : ℝ} (hr : 0 < r)

private theorem residual_bound (r : ℝ) (ν : Ioi (0 : ℝ)) (f : UnitLoad (openCube (0 : Vec d) r)) :
    let Q := openCube (0 : Vec d) r
    let u := killedResolvent hg j 0 r ν.2 zero_le_one f.1.1
    let g : ScalarL2 Q := f.1.1 - toL2 u
    MemLp g ∞ (volume.restrict Q) ∧ eLpNorm g ∞ (volume.restrict Q) ≤ ENNReal.ofReal 2 := by
  intro Q u g
  let μ := volume.restrict Q
  have hb : ∀ᵐ x ∂μ, ‖toL2 u x‖ ≤ (1 : ℝ) := by
    have h := Strongrate.strongrate_resolvent_abs_le hg j 0 r ν ⟨1, zero_lt_one⟩ f.1
    have h₁ := ENNReal.toReal_mono ENNReal.one_ne_top f.2
    rw [ENNReal.toReal_one] at h₁
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs]
    exact le_trans hx (by simpa only [inv_one, one_mul] using h₁)
  have he : eLpNorm (toL2 u) ∞ μ ≤ 1 := by
    simpa using eLpNorm_le_of_ae_bound (p := ∞) (Lp.aestronglyMeasurable _) hb
  have hnorm : eLpNorm g ∞ μ ≤ ENNReal.ofReal 2 := by
    rw [eLpNorm_congr_ae (Lp.coeFn_sub f.1.1 (toL2 u))]
    exact (eLpNorm_sub_le le_top).trans ((add_le_add f.2 he).trans (by norm_num))
  exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, hnorm⟩

omit [NeZero d] in
private theorem stream_bound (r : ℝ) :
    let Q := openCube (0 : Vec d) r
    let k := anchoredStream hg j
    MemLp k ∞ (volume.restrict Q) ∧
      ∃ B : ℝ, ∀ᵐ x ∂volume.restrict Q, ‖k x - (0 : Mat d)‖ ≤ B := by
  intro Q k
  have hc : Continuous k := killed_anchoredStream_continuous hg j
  have hQ := killed_openCube_domain (0 : Vec d) r
  obtain ⟨B, hB⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  have hb : ∀ᵐ x ∂volume.restrict Q, ‖k x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    exact hB x (subset_closure hx)
  exact ⟨memLp_top_of_bound hc.aestronglyMeasurable B hb, B, by simpa only [sub_zero] using hb⟩

/-- Lemma r.6 applied to the residual at unit discount gives one exponent
and one bound for all unit loads above a positive viscosity floor. -/
theorem cube_modulus (hd : 2 ≤ d) (h : cubeHolderStmt) {m : ℝ} (hm : 0 < m) :
    let Q := openCube (0 : Vec d) r
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ ν : Ioi (0 : ℝ), m ≤ ν.1 → ∀ f : UnitLoad Q,
      let v := killedResolventRep hd hg j 0 hr ν.2 zero_le_one f.1.1 f.1.2
      pairingHolderSeminormOn (closure Q) α (pairingClosedMapExtension v) ≤ ENNReal.ofReal C := by
  intro Q
  obtain ⟨hk, B, hB⟩ := stream_bound hg j r
  obtain ⟨α, C, ha, hC, hreg⟩ := (h d hd).1 m B r hm hr
  refine ⟨α, C * 2, ha.1, mul_pos hC zero_lt_two, ?_⟩
  intro ν hν f v
  let u := killedResolvent hg j 0 r ν.2 zero_le_one f.1.1
  let g := f.1.1 - toL2 u
  have hu := (killedResolvent_weak_iff hg j 0 r ν.2 zero_le_one f.1.1 u).2 rfl
  obtain ⟨hgm, hgb⟩ := residual_bound hg j r ν f
  have hz : matTranspose (0 : Mat d) = -0 := by rw [neg_zero]; rfl
  have hzero : MemLp (⇑(0 : HilbertVectorL2 Q)) ∞ (volume.restrict Q) :=
    MemLp.zero.ae_eq (Lp.coeFn_zero _ _ _).symm
  obtain ⟨w, hw, hae, hbound⟩ := hreg 0 ν.1 hν (anchoredStream hg j) hk
    (Eventually.of_forall (killed_anchoredStream_skew hg j)) ⟨0, hz, hB⟩
    g 0 hgm hzero u (residual_equation hu)
  have he : w = v := by
    apply (killedResolventRep_spec hd hg j 0 hr ν.2 zero_le_one f.1.1 f.1.2 w).mp
    refine ⟨hw, ?_⟩
    filter_upwards [hae] with x hx hxQ
    rw [hx, pairingClosedMapExtension, dite_eq_left hxQ]
  rw [← he, ENNReal.ofReal_mul hC.le]
  rw [eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero, add_zero] at hbound
  exact (le_add_self).trans (hbound.trans (mul_le_mul_right hgb _))

/-- Proposition 2.9(ii). The viscous image of the unit ball has compact closure. -/
theorem viscous_compact (hd : 2 ≤ d) (h : cubeHolderStmt) (ν : Ioi (0 : ℝ))
    [CompactSpace (closure (openCube (0 : Vec d) r))] :
    IsCompact (closure (range (fun f : UnitLoad (openCube (0 : Vec d) r) =>
      killedResolventRep hd hg j 0 hr ν.2 zero_le_one f.1.1 f.1.2))) := by
  obtain ⟨α, C, ha, hC, hbound⟩ := cube_modulus hg j hr hd h ν.2
  refine compact_range _ (viscous_bound hd hg j hr ν) ?_
  intro x ε he
  obtain ⟨δ, hδ, hm⟩ := Suprema.common_radius x ha hC he
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy f
  rw [abs_sub_comm]
  exact hm _ (hbound ν le_rfl f) y hy

end SpontaneousStochasticity.Deductions.Occupation
