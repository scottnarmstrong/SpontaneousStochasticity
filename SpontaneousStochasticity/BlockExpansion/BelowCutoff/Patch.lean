module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Regularity
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Depth
import all SpontaneousStochasticity.Holderlocal.GridPatch
import SpontaneousStochasticity.Dirmean.HolderRepresentative
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Patching Hölder bounds for a single continuous representative -/

public section

namespace SpontaneousStochasticity.BlockExpansion.BelowCutoff

open Homogenization MeasureTheory Filter Interfaces.Common
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ} {γ cstar R : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Holderlocal Pairing

/-- A random Hölder constant with a controlled 32nd moment. -/
@[expose] def Controlled (P : ProbabilityMeasure (ShellSequence d))
    (α C : ℝ) (U : Set (Vec d)) (f : ShellSequence d → Vec d → ℝ) : Prop :=
  ∃ Y : ShellSequence d → ℝ, Moment P 32 C Y ∧ ∀ᵐ ω ∂P.toMeasure,
    0 ≤ Y ω ∧ ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ Y ω * euclideanDist x y ^ α

private theorem closed_tile {f : Vec d → ℝ} (hc : Continuous f) {α K : ℝ} (ha : 0 ≤ α)
    {U : Set (Vec d)} (h : ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ K * euclideanDist x y ^ α) :
    ∀ x ∈ closure U, ∀ y ∈ closure U, |f x - f y| ≤ K * euclideanDist x y ^ α := by
  have hd : Continuous (fun p : Vec d × Vec d => euclideanDist p.1 p.2) := by
    simp only [euclideanDist_eq_norm_sub_ofVec]
    exact (((HilbertVec.ofVecL d).continuous.comp continuous_fst).sub
      ((HilbertVec.ofVecL d).continuous.comp continuous_snd)).norm
  have hs : IsClosed {p : Vec d × Vec d | |f p.1 - f p.2| ≤ K * euclideanDist p.1 p.2 ^ α} :=
    isClosed_le ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs
      (((Real.continuous_rpow_const ha).comp hd).const_mul K)
  have he := closure_minimal (s := U ×ˢ U) (fun p hp => h _ hp.1 _ hp.2) hs
  rw [closure_prod_eq] at he
  exact fun x hx y hy => he (a := (x,y)) ⟨hx,hy⟩

noncomputable abbrev patchCost (d : ℕ) (C : ℝ) :=
  (8 * (d : ℝ) + 1) * ((Fintype.card (Fin d → Fin 9) : ℝ) * C)

/-- A grid of nine intervals in each coordinate raises the scale by two.
Continuity carries the tile bounds to their shared faces. -/
theorem patch {f : ShellSequence d → Vec d → ℝ} {α C : ℝ} {n : ℤ}
    (ha : 3/4 ≤ α) (ha' : α ≤ 1) (hc : ∀ᵐ ω ∂P.toMeasure, Continuous (f ω))
    (h : ∀ z, Controlled P α C (cube z (n-1)) f) :
    ∀ z, Controlled P α (patchCost d C) (cube z (n+1)) f := by
  intro z
  choose Y hY hb using fun i : Fin d → Fin 9 => h (holderTileCenter z (holderGridTile n i))
  refine ⟨_, moment_scale (by positivity : 0 ≤ 8 * (d : ℝ) + 1) (moment_sum hY), ?_⟩
  filter_upwards [hc, ae_all_iff.mpr hb] with ω hω hlocal
  let K := ∑ i, Y i ω
  have hn : 0 ≤ K := Finset.sum_nonneg fun i _ => (hlocal i).1
  refine ⟨mul_nonneg (by positivity) hn, fun x hx y hy =>
    holderlocal_patch_pointwise ha ha' hn (f ω) ?_ hx hy⟩
  intro i p _ q _ hp hq
  have hl := closed_tile hω (by linarith : 0 ≤ α) (hlocal i).2 p hp q hq
  exact hl.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j => Y j ω) (fun j _ => (hlocal j).1) (Finset.mem_univ i))
    (Real.rpow_nonneg (euclideanDist_nonneg _ _) _))

/-- Three patching steps cover every scale up to five above the cutoff. -/
theorem patch_six {f : ShellSequence d → Vec d → ℝ} {α C : ℝ} {m r : ℤ}
    (ha : 3/4 ≤ α) (ha' : α ≤ 1) (hc : ∀ᵐ ω ∂P.toMeasure, Continuous (f ω))
    (h : ∀ z, Controlled P α C (cube z (r-1)) f) (hm : m ≤ r) (z : Vec d) :
    Controlled P α (patchCost d (patchCost d (patchCost d C))) (cube z (m+5)) f := by
  have h₁ := patch ha ha' hc h
  have h₂ := patch (n := r+2) ha ha' hc (by rw [show r+2-1 = r+1 by omega]; exact h₁)
    (C := patchCost d C)
  have h₃ := patch (n := r+4) ha ha' hc (by rw [show r+4-1 = r+2+1 by omega]; exact h₂)
    (C := patchCost d (patchCost d C)) z
  obtain ⟨Y, hY, hloc⟩ := h₃
  have hsub := cube_mono z (show m+5 ≤ r+4+1 by omega)
  exact ⟨Y, hY, hloc.mono fun _ hw => ⟨hw.1, fun x hx y hy => hw.2 x (hsub hx) y (hsub hy)⟩⟩

private theorem measurable_seminorm {v : ShellSequence d → Vec d → ℝ}
    (hm : Measurable (Function.uncurry v)) (hc : ∀ᵐ ω ∂P.toMeasure, Continuous (v ω))
    (U : Set (Vec d)) (α : ℝ) :
    AEMeasurable (fun ω => pairingHolderSeminormOn U α (v ω)) P.toMeasure := by
  classical
  obtain ⟨S, hS, hSm, hSc⟩ := IsMeasurablyGenerated.exists_measurable_subset hc
  let V : ShellSequence d → C(Vec d, ℝ) := fun ω =>
    if h : ω ∈ S then ⟨v ω, hSc h⟩ else 0
  have hmV : Measurable V := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have he : (fun ω => V ω x) = S.indicator (fun ω => v ω x) := by
      funext ω
      by_cases hw : ω ∈ S <;> simp [V, hw]
    rw [he]
    exact (show Measurable (fun ω => v ω x) from hm.comp measurable_prodMk_right).indicator hSm
  have hmap : Measurable (fun w : C(Vec d, ℝ) => pairingHolderSeminormOn U α w) := by
    apply LowerSemicontinuous.measurable
    unfold pairingHolderSeminormOn
    refine lowerSemicontinuous_biSup fun x _ => lowerSemicontinuous_biSup fun y _ =>
      lowerSemicontinuous_iSup fun _ => ?_
    exact (ENNReal.continuous_ofReal.comp
      (((continuous_eval_const x).sub (continuous_eval_const y)).norm.div_const _)).lowerSemicontinuous
  refine (hmap.comp hmV).aemeasurable.congr ?_
  filter_upwards [hS] with ω hω
  simp only [Function.comp_apply, V, dite_eq_left hω]
  rfl

/-- Convert the pointwise estimate for a scaled function to the exact pair
norm, retaining almost sure measurability for arbitrary pinned versions. -/
theorem holder_moment_of_control {v : ShellSequence d → Vec d → ℝ}
    (hm : Measurable (Function.uncurry v)) (hc : ∀ᵐ ω ∂P.toMeasure, Continuous (v ω))
    {m : ℤ} {β C : ℝ} {U : Set (Vec d)}
    (h : Controlled P (1-β) C U (fun ω x => (3 : ℝ)^(-β * (m : ℝ)) * v ω x)) (s : ℝ) :
    Moment P 32 C (fun ω => holderPairNorm m β s U (v ω) 0) := by
  obtain ⟨Y, hY, hb⟩ := h
  unfold Moment
  simp_rw [Dirmean.dirichlet_holderPairNorm_zero]
  have hmeas := measurable_seminorm hm hc U (1-β)
  refine (eLpNorm_mono_enorm_ae (AEMeasurable.aestronglyMeasurable
    (aemeasurable_const.mul hmeas)) ?_).trans hY
  filter_upwards [hb] with ω hω
  rw [Real.enorm_eq_ofReal hω.1, enorm_eq_self]
  simp only [Pi.mul_apply, pairingHolderSeminormOn, ENNReal.mul_iSup]
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hne => ?_
  have hd : 0 < euclideanDist x y := (euclideanDist_nonneg _ _).lt_of_ne
    (Ne.symm (mt euclideanDist_eq_zero_iff.mp hne))
  rw [← ENNReal.ofReal_mul (by positivity), Real.norm_eq_abs, ← mul_div_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mpr
  simpa only [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)]
    using hω.2 x hx y hy

end SpontaneousStochasticity.BlockExpansion.BelowCutoff
