module

public import SpontaneousStochasticity.PathResults.Interfaces.Elliptic
import Homogenization.Sobolev.L2Ambient
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.L2Space

/-! # Continuity of the weighted energy and source pairings in the three square-integrable classes -/

public section

namespace SpontaneousStochasticity.Deductions.Weighted

open Homogenization MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

section Multiplier

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : X → ℝ}

private noncomputable def multiplier (hw : MemLp w ∞ μ) : Lp E 2 μ →L[ℝ] Lp E 2 μ := by
  let hmem (v : Lp E 2 μ) : MemLp (w • ⇑v) 2 μ := hw.smul (Lp.memLp v)
  let M (v : Lp E 2 μ) := (hmem v).toLp (w • ⇑v)
  let L : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ :=
    { toFun := M
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(hmem (u + v)).coeFn_toLp, (hmem u).coeFn_toLp,
          (hmem v).coeFn_toLp, Lp.coeFn_add u v, Lp.coeFn_add (M u) (M v)] with x ha hu hv hab hM
        change M (u + v) x = (M u + M v) x
        rw [ha, hM]
        change M u x = w x • u x at hu
        change M v x = w x • v x at hv
        change w x • (u + v) x = M u x + M v x
        rw [hu, hv, hab, Pi.add_apply, smul_add]
      map_smul' := fun c v => by
        apply Lp.ext
        filter_upwards [(hmem (c • v)).coeFn_toLp, (hmem v).coeFn_toLp,
          Lp.coeFn_smul c v, Lp.coeFn_smul c (M v)] with x ha hv hc hM
        change M (c • v) x = (c • M v) x
        rw [ha, hM]
        change M v x = w x • v x at hv
        change w x • (c • v) x = c • M v x
        rw [hv, hc, Pi.smul_apply, smul_comm] }
  refine L.mkContinuous (eLpNorm w ∞ μ).toReal fun v => ?_
  change ‖M v‖ ≤ _
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hmem v).coeFn_toLp, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hw.eLpNorm_ne_top (Lp.memLp v).eLpNorm_ne_top)
    (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hw.aestronglyMeasurable)

private theorem multiplier_ae (hw : MemLp w ∞ μ) (v : Lp E 2 μ) :
    (⇑(multiplier hw v)) =ᵐ[μ] (w • ⇑v) :=
  (hw.smul (Lp.memLp v)).coeFn_toLp

private theorem weighted_inner (hw : MemLp w ∞ μ) (u v : Lp E 2 μ) :
    (∫ x, w x * inner ℝ (u x) (v x) ∂μ) = inner ℝ (multiplier hw u) v := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae hw u] with x hx
  change multiplier hw u x = w x • u x at hx
  rw [hx, real_inner_smul_left]

private theorem weighted_inner_integrable (hw : MemLp w ∞ μ) (u v : Lp E 2 μ) :
    Integrable (fun x => w x * inner ℝ (u x) (v x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (multiplier hw u) v).congr ?_
  filter_upwards [multiplier_ae hw u] with x hx
  change multiplier hw u x = w x • u x at hx
  rw [hx, real_inner_smul_left]

end Multiplier

section Balance

variable {d : ℕ} {Q : Set (Vec d)} {w η : Vec d → ℝ}

/-- The weighted dissipation minus the forcing expression as a function
of the load, solution, and gradient classes. -/
noncomputable def energyBalance (ν : ℝ)
    (hw : MemLp w ∞ (volume.restrict Q)) (hη : MemLp η ∞ (volume.restrict Q))
    (p : ScalarL2 Q × ScalarL2 Q × HilbertVectorL2 Q) : ℝ :=
  2 * ν * inner ℝ (multiplier hw p.2.2) p.2.2 -
    2 * inner ℝ (multiplier hw p.1) p.2.1 + inner ℝ (multiplier hη p.2.1) p.2.1

theorem continuous_energyBalance (ν : ℝ)
    (hw : MemLp w ∞ (volume.restrict Q)) (hη : MemLp η ∞ (volume.restrict Q)) :
    Continuous (energyBalance ν hw hη) := by
  unfold energyBalance
  fun_prop

theorem formula_iff_balance (ν : ℝ)
    (hw : MemLp w ∞ (volume.restrict Q)) (hη : MemLp η ∞ (volume.restrict Q))
    {f u : Vec d → ℝ} {D : Vec d → Vec d}
    {p : ScalarL2 Q × ScalarL2 Q × HilbertVectorL2 Q}
    (hf : (⇑p.1) =ᵐ[volume.restrict Q] f)
    (hu : (⇑p.2.1) =ᵐ[volume.restrict Q] u)
    (hD : (⇑p.2.2) =ᵐ[volume.restrict Q] hilbertifyVecField D)
    (killed : Bool) :
    PathResults.weightedFormula Q ν w η f u D killed ↔
      if killed then energyBalance ν hw hη p = 0 else 0 ≤ energyBalance ν hw hη p := by
  have eE : (fun x => ν * (w x * inner ℝ (p.2.2 x) (p.2.2 x))) =ᵐ[volume.restrict Q]
      (fun x => w x * ν * vecNormSq (D x)) := by
    filter_upwards [hD] with x hx
    rw [hx, hilbertifyVecField, HilbertVec.inner_def]
    change ν * (w x * vecNormSq (D x)) = _
    ring
  have eS : (fun x => w x * inner ℝ (p.1 x) (p.2.1 x)) =ᵐ[volume.restrict Q]
      (fun x => f x * u x * w x) := by
    filter_upwards [hf, hu] with x hfx hux
    rw [hfx, hux, RCLike.inner_apply, conj_trivial]
    ring
  have eM : (fun x => η x * inner ℝ (p.2.1 x) (p.2.1 x)) =ᵐ[volume.restrict Q]
      (fun x => η x * u x ^ 2) := by
    filter_upwards [hu] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, pow_two]
  have iE := ((weighted_inner_integrable hw p.2.2 p.2.2).const_mul ν).congr eE
  have iS := (weighted_inner_integrable hw p.1 p.2.1).congr eS
  have iM := (weighted_inner_integrable hη p.2.1 p.2.1).congr eM
  have eB : energyBalance ν hw hη p =
      2 * (∫ x in Q, w x * ν * vecNormSq (D x)) - 2 * (∫ x in Q, f x * u x * w x) +
        (∫ x in Q, η x * u x ^ 2) := by
    rw [← integral_congr_ae eE, ← integral_congr_ae eS, ← integral_congr_ae eM,
      integral_const_mul, weighted_inner hw p.2.2 p.2.2, weighted_inner hw p.1 p.2.1,
      weighted_inner hη p.2.1 p.2.1]
    unfold energyBalance
    ring
  constructor
  · intro h
    have hc := h.2.2.2
    rw [eB]
    cases killed <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hc ⊢ <;>
      linarith only [hc]
  · intro h
    refine ⟨iE, iS, iM, ?_⟩
    rw [eB] at h
    cases killed <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;>
      linarith only [h]

open scoped ContDiff

/-- Compactly supported smooth loads approximate each square-integrable load,
also for the restricted volume on a cube. -/
theorem exists_smooth_loads (f : ScalarL2 Q) :
    ∃ F : ℕ → ScalarL2 Q, Tendsto F atTop (𝓝 f) ∧
      ∀ n, ∃ g : Vec d → ℝ, (⇑(F n)) =ᵐ[volume.restrict Q] g ∧
        HasCompactSupport g ∧ ContDiff ℝ ∞ g := by
  have h := Lp.dense_hasCompactSupport_contDiff (F := ℝ)
    (μ := volume.restrict Q) (p := 2) (by norm_num)
  obtain ⟨F, hF, hlim⟩ := mem_closure_iff_seq_limit.1 (h f)
  exact ⟨F, hlim, hF⟩

end Balance

end SpontaneousStochasticity.Deductions.Weighted
