module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.Sharp.Green.Duality
import SpontaneousStochasticity.Viscous.Exist.Representative
import SpontaneousStochasticity.Viscous.Data.Series

/-! # The Green difference on continuous bounded loads -/

public section

namespace SpontaneousStochasticity.PathResults.Pairing

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ} {Q : Set (Vec d)} {z : Vec d} {r a h : ℝ}
  {f g : Wave d} {G R : Wave d → Wave d}

abbrev Space (d : ℕ) := Vec d →ᵇ ℂ

/-- The properties of the Green difference needed for time dependent loads. -/
structure Control (Q : Set (Vec d)) (G : Wave d → Wave d) : Prop where
  finite : greenNorm Q G < ∞
  cont : ∀ f, MemLp f ∞ (volume.restrict Q) → Continuous (G f)
  zero : ∀ f, MemLp f ∞ (volume.restrict Q) → ∀ x ∉ Q, G f x = 0
  bound : ∀ f, MemLp f ∞ (volume.restrict Q) → ∀ x ∈ Q,
    ‖G f x‖ₑ ≤ greenNorm Q G * eLpNorm f ∞ (volume.restrict Q)
  linear : ∀ f, MemLp f ∞ (volume.restrict Q) →
    ∀ g, MemLp g ∞ (volume.restrict Q) → ∀ c : ℂ, G (f + c • g) = G f + c • G g

/-- Choose the Green difference for a regular stream with its full norm bound. -/
theorem chooseGreen (op : greenOperatorStmt) (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ) (ν : Ioi (0 : ℝ))
    (z : Vec d) (hr : 0 < r) (ha : 0 < a) :
    ∃ G, greenDifference (openCube z r) ν a (anchoredStream hg j) G ∧
      Control (openCube z r) G := by
  obtain ⟨⟨G, hG⟩, h⟩ := op d hd z r ν a hr ν.property ha _
    (anchoredStream_continuous hg j).continuousOn (fun x _ => anchoredStream_skew hg j x)
  obtain ⟨ht, hb⟩ := h G hG
  exact ⟨G, hG, ht, fun f hf => (hb f hf).1, fun f hf => (hb f hf).2.1,
    fun f hf => (hb f hf).2.2.1, fun f hf => (hb f hf).2.2.2.2⟩

theorem mem_cube (Q : Set (Vec d)) (u : Space d) :
    MemLp (⇑u) ∞ (volume.restrict Q) :=
  memLp_top_of_bound u.continuous.aestronglyMeasurable _ (ae_of_all _ u.norm_coe_le_norm)

theorem mem_cont (z : Vec d) (r : ℝ) (hf : Continuous f) :
    MemLp f ∞ (volume.restrict (openCube z r)) := by
  obtain ⟨B,hB⟩ := (Green.compact_cube z r).exists_bound_of_continuousOn hf.continuousOn
  exact memLp_top_of_bound hf.aestronglyMeasurable B
    ((ae_restrict_mem (viscousCube_domain z r).1.measurableSet).mono fun x hx =>
      hB x (subset_closure hx))

theorem Control.estimate (C : Control Q G) (hf : MemLp f ∞ (volume.restrict Q))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᵐ x ∂volume.restrict Q, ‖f x‖ ≤ B) (x : Vec d) :
    ‖G f x‖ ≤ (greenNorm Q G).toReal * B := by
  by_cases hx : x ∈ Q
  · have hh := (C.bound f hf x hx).trans (mul_le_mul_right (show
        eLpNorm f ∞ (volume.restrict Q) ≤ ENNReal.ofReal B by
          rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
          exact eLpNormEssSup_le_of_ae_bound hb) _)
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top C.finite.ne ENNReal.ofReal_ne_top) hh
    rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at h
  rw [C.zero f hf x hx, norm_zero]
  exact mul_nonneg ENNReal.toReal_nonneg hB

theorem Control.congr (C : Control Q G) (hQ : IsOpen Q)
    (hf : MemLp f ∞ (volume.restrict Q)) (hg : MemLp g ∞ (volume.restrict Q))
    (he : EqOn f g Q) : G f = G g := by
  have E : G (f - g) = G f - G g := by
    simpa only [neg_one_smul, sub_eq_add_neg] using C.linear f hf g hg (-1)
  funext x
  have hb := C.estimate (hf.sub hg) le_rfl (B := 0)
    ((ae_restrict_mem hQ.measurableSet).mono fun y hy => by simp [he hy]) x
  rwa [E, Pi.sub_apply, mul_zero, norm_le_zero_iff, sub_eq_zero] at hb

/-- On bounded continuous functions the Green difference acts by a bounded
linear map. Its values are the original global zero extensions. -/
@[expose] def Control.operator (C : Control Q G) : Space d →L[ℂ] Space d := by
  let T (u : Space d) := BoundedContinuousFunction.ofNormedAddCommGroup (G u)
    (C.cont _ (mem_cube Q u)) _ (C.estimate (mem_cube Q u) (norm_nonneg u)
      (ae_of_all _ u.norm_coe_le_norm))
  let A : Space d →ₗ[ℂ] Space d := {
    toFun := T
    map_add' := by
      intro u v
      ext1 x
      change G (⇑u + ⇑v) x = (G u + G v) x
      simpa only [one_smul] using congrFun (C.linear _ (mem_cube Q u) _ (mem_cube Q v) 1) x
    map_smul' := by
      intro c u
      ext1 x
      change G (c • ⇑u) x = (c • G u) x
      have hz : G 0 = 0 := by
        funext y
        simpa using C.estimate (f := 0) MemLp.zero (B := 0) le_rfl
          (ae_of_all _ fun w => by simp) y
      simpa only [zero_add, hz] using congrFun
        (C.linear 0 MemLp.zero _ (mem_cube Q u) c) x }
  exact A.mkContinuous (greenNorm Q G).toReal fun u =>
    (BoundedContinuousFunction.norm_le (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg u))).mpr
      (C.estimate (mem_cube Q u) (norm_nonneg u) (ae_of_all _ u.norm_coe_le_norm))

theorem Control.operator_apply (C : Control Q G) (u : Space d) :
    ⇑(C.operator u) = G u := rfl

end

end SpontaneousStochasticity.PathResults.Pairing
