module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.Strongrate.SampleBounds
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicSphereNorm

/-! # A common spatial modulus for all bounded unit loads at positive viscosity -/

public section

namespace SpontaneousStochasticity.UniformRates.Suprema

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set Pairing
open DivergenceFormProcess.Form ZeroTraceSobolev Filter
open scoped ENNReal Matrix.Norms.Elementwise Topology

variable {d : ℕ} {Q : Set (Vec d)}

theorem dist_pos_of_ne {x y : Vec d} (hne : x ≠ y) : 0 < euclideanDist x y :=
  lt_of_le_of_ne (euclideanDist_nonneg x y)
    (Ne.symm (fun h => hne (euclideanDist_eq_zero_iff.mp h)))

theorem continuous_dist {X : Type*} [TopologicalSpace X] {f g : X → Vec d}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => euclideanDist (f x) (g x)) :=
  Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_euclideanNorm.comp (hf.sub hg)

private theorem holder_difference {α C : ℝ} (hC : 0 < C) (v : C(closure Q, ℝ))
    (hv : pairingHolderSeminormOn (closure Q) α (pairingClosedMapExtension v) ≤
      ENNReal.ofReal C) (x y : closure Q) :
    |v x - v y| ≤ C * euclideanDist x.1 y.1 ^ α := by
  by_cases he : x.1 = y.1
  · rw [Subtype.ext he, sub_self, abs_zero]
    exact mul_nonneg hC.le (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
  have h : ENNReal.ofReal (‖pairingClosedMapExtension v x.1 -
      pairingClosedMapExtension v y.1‖ / euclideanDist x.1 y.1 ^ α) ≤ ENNReal.ofReal C := by
    refine le_trans ?_ hv
    unfold pairingHolderSeminormOn
    exact le_iSup_of_le x.1 (le_iSup_of_le x.2 (le_iSup_of_le y.1
      (le_iSup_of_le y.2 (le_iSup_of_le he le_rfl))))
  rw [pairingClosedMapExtension, dite_eq_left x.2, pairingClosedMapExtension,
    dite_eq_left y.2, Real.norm_eq_abs] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos_of_ne he) α)).mp
    ((ENNReal.ofReal_le_ofReal_iff hC.le).mp h)

/-- A bound for the extended seminorm gives a radius independent of the function. -/
theorem common_radius (x : closure Q) {α C ε : ℝ} (ha : 0 < α) (hC : 0 < C) (he : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ v : C(closure Q, ℝ),
      pairingHolderSeminormOn (closure Q) α (pairingClosedMapExtension v) ≤ ENNReal.ofReal C →
      ∀ y : closure Q, dist y.1 x.1 < r → |v y - v x| < ε := by
  have hc : Continuous (fun y : Vec d => C * euclideanDist y x.1 ^ α) :=
    continuous_const.mul ((Real.continuous_rpow_const ha.le).comp
      (continuous_dist continuous_id continuous_const))
  have hs : ∀ᶠ y : Vec d in 𝓝 x.1, C * euclideanDist y x.1 ^ α < ε := by
    apply (tendsto_order.mp (hc.continuousAt (x := x.1))).2
    simpa only [euclideanDist, sub_self, euclideanNorm_zero, Real.zero_rpow ha.ne',
      mul_zero] using he
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hs
  exact ⟨r, hr, fun v hv y hy => (holder_difference hC v hv y x).trans_lt (h hy)⟩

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

private theorem residual_bound (ν : Ioi (0 : ℝ)) (f : UnitLoad (openCube (0 : Vec d) 3)) :
    let Q := openCube (0 : Vec d) 3
    let u := killedResolvent hg j 0 3 ν.2 zero_le_one f.1.1
    let g : ScalarL2 Q := f.1.1 - toL2 u
    MemLp g ∞ (volume.restrict Q) ∧ eLpNorm g ∞ (volume.restrict Q) ≤ ENNReal.ofReal 2 := by
  intro Q u g
  let μ := volume.restrict Q
  have hb : ∀ᵐ x ∂μ, ‖toL2 u x‖ ≤ (1 : ℝ) := by
    have h := Strongrate.strongrate_resolvent_abs_le hg j 0 3 ν ⟨1, zero_lt_one⟩ f.1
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
private theorem stream_bound :
    let Q := openCube (0 : Vec d) 3
    let k := anchoredStream hg j
    MemLp k ∞ (volume.restrict Q) ∧
      ∃ B : ℝ, ∀ᵐ x ∂volume.restrict Q, ‖k x - (0 : Mat d)‖ ≤ B := by
  intro Q k
  have hc : Continuous k := killed_anchoredStream_continuous hg j
  have hQ := killed_openCube_domain (0 : Vec d) 3
  obtain ⟨B, hB⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  have hb : ∀ᵐ x ∂volume.restrict Q, ‖k x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    exact hB x (subset_closure hx)
  exact ⟨memLp_top_of_bound hc.aestronglyMeasurable B hb, B, by simpa only [sub_zero] using hb⟩

/-- Lemma 3.6 applied to the residual at unit discount gives one exponent
and one bound for all unit loads above a positive viscosity floor. -/
theorem uniform_holder (hd : 2 ≤ d) (h : cubeHolderStmt) {m : ℝ} (hm : 0 < m) :
    let Q := openCube (0 : Vec d) 3
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ ν : Ioi (0 : ℝ), m ≤ ν.1 → ∀ f : UnitLoad Q,
      let v := killedResolventRep hd hg j 0 zero_lt_three ν.2 zero_le_one f.1.1 f.1.2
      pairingHolderSeminormOn (closure Q) α (pairingClosedMapExtension v) ≤ ENNReal.ofReal C := by
  intro Q
  obtain ⟨hk, B, hB⟩ := stream_bound hg j
  obtain ⟨α, C, ha, hC, hreg⟩ := (h d hd).1 m B 3 hm zero_lt_three
  refine ⟨α, C * 2, ha.1, mul_pos hC zero_lt_two, ?_⟩
  intro ν hν f v
  let u := killedResolvent hg j 0 3 ν.2 zero_le_one f.1.1
  let g := f.1.1 - toL2 u
  have hu := (killedResolvent_weak_iff hg j 0 3 ν.2 zero_le_one f.1.1 u).2 rfl
  obtain ⟨hgm, hgb⟩ := residual_bound hg j ν f
  have hz : matTranspose (0 : Mat d) = -0 := by rw [neg_zero]; rfl
  have hzero : MemLp (⇑(0 : HilbertVectorL2 Q)) ∞ (volume.restrict Q) :=
    MemLp.zero.ae_eq (Lp.coeFn_zero _ _ _).symm
  obtain ⟨w, hw, hae, hbound⟩ := hreg 0 ν.1 hν (anchoredStream hg j) hk
    (Eventually.of_forall (killed_anchoredStream_skew hg j)) ⟨0, hz, hB⟩
    g 0 hgm hzero u (residual_equation hu)
  have he : w = v := by
    apply (killedResolventRep_spec hd hg j 0 zero_lt_three ν.2 zero_le_one f.1.1 f.1.2 w).mp
    refine ⟨hw, ?_⟩
    filter_upwards [hae] with x hx hxQ
    rw [hx, pairingClosedMapExtension, dite_eq_left hxQ]
  rw [← he, ENNReal.ofReal_mul hC.le]
  rw [eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero, add_zero] at hbound
  exact (le_add_self).trans (hbound.trans (mul_le_mul_right hgb _))

end SpontaneousStochasticity.UniformRates.Suprema
