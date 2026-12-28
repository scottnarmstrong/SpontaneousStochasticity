module

public import SpontaneousStochasticity.Pairing.HolderBounds
public import SpontaneousStochasticity.Pairing.ClosedMapL2
public import SpontaneousStochasticity.Pairing.UniformCompactness
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderFreezing
import Homogenization.Sobolev.Foundations.MeanZero
import Mathlib.Topology.Semicontinuity.Basic

/-! # Centering, compactness and preservation of the Hölder normalization -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder
open Homogenization MeasureTheory Filter Set
open scoped ENNReal Topology

variable {d : ℕ} {U : Set (Vec d)}

private theorem pairingHolderSeminormOn_sub_const {E : Type*} [NormedAddCommGroup E]
    (α : ℝ) (f : Vec d → E) (c : E) :
    pairingHolderSeminormOn U α (fun x => f x - c) = pairingHolderSeminormOn U α f := by
  simp only [pairingHolderSeminormOn, sub_sub_sub_cancel_right]

/-- Centering a local solution and load at a point leaves the admissibility
conditions unchanged and preserves the gradient. -/
theorem localPairingSolution_center {r : ℤ} {β ν s : ℝ}
    [CompactSpace (closure U)] [IsFiniteMeasure (volume.restrict U)]
    (hU : MeasurableSet U) (z : Vec d)
    {k : PairingSkewField U} {u : H1Function U} {F : Vec d → Vec d}
    (h : IsLocalPairingSolution r β ν s k u F) :
    IsLocalPairingSolution r β ν s k (u.addConst (-u.toFun z)) (fun x => F x - F z) := by
  let G : C(closure U, Vec d) := ⟨F ∘ Subtype.val, (continuousOn_iff_continuous_domRestrict.1 h.2.1)⟩
  have hF : MemVectorL2 U F :=
    (memLp_pairingClosedMapExtension hU G).ae_eq (by
      classical
      filter_upwards [ae_restrict_mem hU] with x hx
      rw [pairingClosedMapExtension, dite_eq_left (subset_closure hx)]
      rfl)
  have he := isDivFormWeakSolutionOn_sub_const hF (F z) h.2.2.2
  refine ⟨?_, h.2.1.sub continuousOn_const, ?_, ?_⟩
  · have hh : (u.addConst (-u.toFun z)).toFun = fun x => u.toFun x - u.toFun z := by
      funext x
      simp only [H1Function.addConst_apply, sub_eq_add_neg]
    rw [hh]
    exact h.1.sub continuousOn_const
  · have hh : (u.addConst (-u.toFun z)).toFun = fun x => u.toFun x - u.toFun z := by
      funext x
      simp only [H1Function.addConst_apply, sub_eq_add_neg]
    have hG : (HilbertVec.ofVec ∘ (fun x => F x - F z)) =
        fun x => HilbertVec.ofVec (F x) - HilbertVec.ofVec (F z) := by
      funext x
      exact map_sub (HilbertVec.continuousLinearEquivVec d).symm _ _
    simpa only [holderPairNorm, hh, hG, pairingHolderSeminormOn_sub_const, Function.comp_def] using h.2.2.1
  · intro w
    have hh := he w
    change (∫ x in U, vecDot (matVecMul _ ((u.addConst (-u.toFun z)).grad x)) _) = _
    simpa only [H1Function.grad_addConst] using hh

private theorem pairing_lsc_weighted_holder {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    (a α : ℝ) (f : X → Vec d → E)
    (hf : ∀ x ∈ U, Continuous (fun t => f t x)) :
    LowerSemicontinuous (fun t => ENNReal.ofReal a * pairingHolderSeminormOn U α (f t)) := by
  simp only [pairingHolderSeminormOn, ENNReal.mul_iSup]
  refine lowerSemicontinuous_biSup fun x hx => lowerSemicontinuous_biSup fun y hy =>
    lowerSemicontinuous_iSup fun _ => ?_
  exact ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
    (ENNReal.continuous_ofReal.comp (((hf x hx).sub (hf y hy)).norm.div_const _))).lowerSemicontinuous

/-- The Hölder pair normalization is closed in the topology of simultaneous
uniform convergence of the two continuous representatives. -/
theorem isClosed_pairing_holderPairNorm_le (r : ℤ) (β s : ℝ) :
    IsClosed {p : C(closure U, ℝ) × C(closure U, Vec d) |
      holderPairNorm r β s U (pairingClosedMapExtension p.1) (pairingClosedMapExtension p.2) ≤ 1} := by
  classical
  have h₁ (x : Vec d) (hx : x ∈ U) :
      Continuous (fun p : C(closure U, ℝ) × C(closure U, Vec d) =>
        pairingClosedMapExtension p.1 x) := by
    simpa only [pairingClosedMapExtension, dite_eq_left (subset_closure hx), Function.comp_def] using
      (continuous_eval_const (⟨x, subset_closure hx⟩ : closure U)).comp continuous_fst
  have h₂ (x : Vec d) (hx : x ∈ U) :
      Continuous (fun p : C(closure U, ℝ) × C(closure U, Vec d) =>
        HilbertVec.ofVec (pairingClosedMapExtension p.2 x)) := by
    simpa only [pairingClosedMapExtension, dite_eq_left (subset_closure hx), Function.comp_def,
      HilbertVec.continuousLinearEquivVec_symm_apply] using
      (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp
        ((continuous_eval_const (⟨x, subset_closure hx⟩ : closure U)).comp continuous_snd)
  exact ((pairing_lsc_weighted_holder _ _ _ h₁).add
    (pairing_lsc_weighted_holder _ _ _ h₂)).isClosed_preimage 1

/-- An admissible sequence whose potentials and loads are centered at the cube
center has uniformly convergent subsequences for both representatives. -/
theorem exists_centeredPairing_uniform_subsequence (r : ℤ) (z : Vec d) {β ν s : ℝ}
    (hβ : β < 1) (hs : 0 < s) :
    let U := openCube z ((3 : ℝ) ^ (r + 1))
    ∀ (k : ℕ → PairingSkewField U) (u : ℕ → H1Function U) (F : ℕ → Vec d → Vec d),
      (∀ n, IsLocalPairingSolution r β ν s (k n) (u n) (F n)) →
      (∀ n, (u n).toFun z = 0 ∧ F n z = 0) →
      ∀ (f : ℕ → C(closure U, ℝ)) (g : ℕ → C(closure U, Vec d)),
        (∀ n (x : closure U), f n x = (u n).toFun x.1 ∧ g n x = F n x.1) →
        ∃ (f₀ : C(closure U, ℝ)) (g₀ : C(closure U, Vec d)) (σ : ℕ → ℕ),
          StrictMono σ ∧ Tendsto (f ∘ σ) atTop (𝓝 f₀) ∧ Tendsto (g ∘ σ) atTop (𝓝 g₀) := by
  intro U k u F h hzero f g he
  let L : ℝ := (3 : ℝ) ^ (r + 1)
  have hL : 0 < L := by positivity
  have hclosed : closure U = Metric.closedBall z (L / 2) :=
    Classical.closure_openCube_eq_supClosedBall z hL
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.mp
    (hclosed ▸ isCompact_closedBall z (L / 2))
  have hz : z ∈ closure U := hclosed ▸ Metric.mem_closedBall_self (by positivity)
  have hD (x y : Vec d) :
      euclideanDist x y ≤ (d : ℝ) * dist x y := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec, dist_eq_norm]
    exact HilbertVec.norm_ofVec_le_mul_norm _
  let α := 1 - β
  have hα : 0 < α := sub_pos.mpr hβ
  let A := ((3 : ℝ) ^ (-β * (r : ℝ)))⁻¹
  let B := (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (r : ℝ)))⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hf (n : ℕ) (x y : closure U) :
      dist (f n x) (f n y) ≤ (A * (d : ℝ) ^ α) * dist x y ^ α := by
    rw [(he n x).1, (he n y).1, dist_eq_norm]
    have h₁ := (localPairingSolution_holderBounds hβ.le hs (h n)).1 x x.2 y y.2
    have h₂ := Real.rpow_le_rpow (euclideanDist_nonneg _ _) (hD x y) hα.le
    rw [Real.mul_rpow (Nat.cast_nonneg _) dist_nonneg] at h₂
    exact h₁.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ hA)
  have hg (n : ℕ) (x y : closure U) :
      dist (g n x) (g n y) ≤ (B * (d : ℝ) ^ α) * dist x y ^ α := by
    rw [(he n x).2, (he n y).2, dist_eq_norm]
    have h₁ := (localPairingSolution_holderBounds hβ.le hs (h n)).2 x x.2 y y.2
    have h₂ := Real.rpow_le_rpow (euclideanDist_nonneg _ _) (hD x y) hα.le
    rw [Real.mul_rpow (Nat.cast_nonneg _) dist_nonneg] at h₂
    refine (HilbertVec.norm_le_norm_ofVec _).trans (h₁.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ hB
  have hdist (x : closure U) : dist x.1 z ≤ L / 2 := Metric.mem_closedBall.mp (hclosed ▸ x.2)
  have hfn (n : ℕ) (x : closure U) :
      ‖f n x‖ ≤ (A * (d : ℝ) ^ α) * (L / 2) ^ α := by
    have h' := hf n x ⟨z, hz⟩
    rw [(he n ⟨z, hz⟩).1, (hzero n).1, dist_zero_right] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
      (hdist x) hα.le) (by positivity))
  have hgn (n : ℕ) (x : closure U) :
      ‖g n x‖ ≤ (B * (d : ℝ) ^ α) * (L / 2) ^ α := by
    have h' := hg n x ⟨z, hz⟩
    rw [(he n ⟨z, hz⟩).2, (hzero n).2, dist_zero_right] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
      (hdist x) hα.le) (by positivity))
  obtain ⟨f₀, σ, hσ, ht⟩ := exists_pairing_uniform_subsequence f hα hfn hf
  obtain ⟨g₀, τ, hτ, ht'⟩ := exists_pairing_uniform_subsequence (g ∘ σ) hα
    (fun n => hgn (σ n)) (fun n => hg (σ n))
  exact ⟨f₀, g₀, σ ∘ τ, hσ.comp hτ, ht.comp hτ.tendsto_atTop, ht'⟩

end SpontaneousStochasticity.Pairing
