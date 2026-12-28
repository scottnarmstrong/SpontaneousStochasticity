module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
import SpontaneousStochasticity.BlockExpansion.Smoothed.Equation
import SpontaneousStochasticity.BlockExpansion.Smoothed.Top
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.LocalBlock.HolderClosure
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # Restriction and comparison of local sizes -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.Smoothed

open MeasureTheory Homogenization Grad Interfaces.Common
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Pairing Interfaces.Blocksetup Algsuperdiff.Section4.Support
open scoped Matrix.Norms.Elementwise

variable {E : Type*} [NormedAddCommGroup E] {U V : Set (Vec d)}

theorem holder_mono (h : U ⊆ V) (α : ℝ) (f : Vec d → E) :
    pairingHolderSeminormOn U α f ≤ pairingHolderSeminormOn V α f := by
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
  exact le_iSup_of_le x (le_iSup_of_le (h hx) (le_iSup_of_le y (le_iSup_of_le (h hy) le_rfl)))

private theorem holder_eq {f g : Vec d → ℝ} (h : Set.EqOn f g U) (α : ℝ) :
    pairingHolderSeminormOn U α f = pairingHolderSeminormOn U α g := by
  refine iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => ?_
  simp only [h hx, h hy]

theorem load_mono (h : U ⊆ V) (m : ℤ) (β s : ℝ) (F : Vec d → Vec d) :
    loadSize m β s U F ≤ loadSize m β s V F :=
  mul_le_mul' le_rfl (holder_mono h _ _)

theorem load_finite {m : ℤ} {β s : ℝ} (hs : 0 < s) (hβ : β ≤ 1/4) {F : Vec d → Vec d}
    (hc : Continuous F) (hf : loadSize m β s U F < ∞) :
    pairingHolderSeminormOn (closure U) (1-β) (HilbertVec.ofVec ∘ F) < ∞ := by
  have hh : pairingHolderSeminormOn U (1-β) (HilbertVec.ofVec ∘ F) < ∞ := by
    by_contra! h
    rw [loadSize, top_le_iff.mp h,
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))] at hf
    exact lt_irrefl _ hf
  exact (LocalBlock.localBlock_holderSeminorm_closure _ (by linarith)
    _ ((HilbertVec.ofVecL d).continuous.comp hc).continuousOn hh).trans_lt hh

noncomputable def ratio (d : ℕ) : ℝ := (((3 : ℝ) ^ (4 : ℕ)) ^ d) ^ (1 / 2 : ℝ)

theorem ratio_pos (d : ℕ) : 0 < ratio d := by unfold ratio; positivity

theorem energy_small (m : ℤ) (ν s : ℝ) (g : Vec d → Vec d) :
    energy ν s (cube 0 (m+1)) g ≤ ENNReal.ofReal (ratio d) * energy ν s (cube 0 (m+5)) g := by
  let V := cube (0 : Vec d) (m+5)
  let U := cube (0 : Vec d) (m+1)
  let c := ((3 : ℝ) ^ (4 : ℕ)) ^ d
  have hc : 0 < c := by unfold c; positivity
  have he : (volume U)⁻¹ = ENNReal.ofReal c * (volume V)⁻¹ := by
    have hv : (3 : ℝ) ^ (m+5) = (3 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (m+1) := by
      rw [show m + 5 = 4 + (m+1) by omega, zpow_add₀ (by norm_num)]
      norm_num
    dsimp only [U,V,cube]
    rw [Classical.volume_openCube_side _ (by positivity),
      Classical.volume_openCube_side _ (by positivity), hv, mul_pow, ENNReal.ofReal_mul hc.le,
      ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc).ne'
        ENNReal.ofReal_ne_top, one_mul]
  have hl : (volume U)⁻¹ • volume.restrict U ≤
      ENNReal.ofReal c • ((volume V)⁻¹ • volume.restrict V) := by
    rw [smul_smul, ← he]
    intro S
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (Measure.restrict_mono (cube_mono (by omega)) le_rfl S)
  have h := eLpNorm_le_of_measure_le_smul (p := 2) (f := HilbertVec.ofVec ∘ g) hl
  rw [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg hc.le (by norm_num)] at h
  unfold energy spatialL2
  rw [mul_left_comm (ENNReal.ofReal (ratio d))]
  exact mul_le_mul' le_rfl h

variable {hP : ShellLaw d γ cstar P} (b : Expansion hP)

noncomputable abbrev initial (β : ℝ) (ω : ShellSequence d) :=
  b.Y β 5 b.v b.dv 0 ω + b.Y β 5 b.u b.du 0 ω

noncomputable abbrev gauge := derivativeSize hP b.ν b.m b.h (b.Q 5)

noncomputable abbrev supValue (ω : ShellSequence d) :=
  eLpNorm (fun x => Book.Ch02.matrixOperatorNorm (b.H ω x)) ∞ (volume.restrict (b.Q 5))

noncomputable abbrev load (β : ℝ) (ω : ShellSequence d) :=
  loadSize b.m β b.s (b.Q 5) (b.load b.v ω)

noncomputable abbrev seminorm (β : ℝ) (U : Set (Vec d)) (ω : ShellSequence d) :=
  ENNReal.ofReal ((3 : ℝ) ^ (-β * (b.m : ℝ))) * pairingHolderSeminormOn U (1-β) (b.v ω)

theorem seminorm_le (β : ℝ) (ω : ShellSequence d) {U : Set (Vec d)} (h : U ⊆ b.Q 5) :
    seminorm b β U ω ≤ initial b β ω := by
  refine le_trans (mul_le_mul' le_rfl (holder_mono h _ _)) ?_
  unfold initial Expansion.Y localSize holderPairNorm
  exact le_trans (le_trans (le_add_of_nonneg_right zero_le)
    (le_add_of_nonneg_left zero_le)) (le_add_of_nonneg_right zero_le)

theorem energy_le (β : ℝ) (ω : ShellSequence d) :
    energy b.ν b.s (b.Q 5) (b.dw ω) ≤ initial b β ω := by
  have h : energy b.ν b.s (b.Q 5) (b.dw ω) ≤
      energy b.ν b.s (b.Q 5) (b.dv ω) + energy b.ν b.s (b.Q 5) (b.du ω) := by
    unfold energy spatialL2
    rw [← mul_add]
    exact mul_le_mul' le_rfl (eLpNorm_sub_le (f := HilbertVec.ofVec ∘ b.dv ω)
      (g := HilbertVec.ofVec ∘ b.du ω) (by norm_num))
  exact h.trans (add_le_add (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_right zero_le))

theorem interior_le (β : ℝ) {ω : ShellSequence d} (hc : Continuous (b.w ω))
    {u : H1Function (b.Q 5)} (hu : u.toFun = b.w ω) (hg : u.grad = b.dw ω)
    {B : ℝ≥0∞} (h : InteriorBound b.m β b.ν b.s (b.Q 3) u (b.load b.v ω) B) :
    b.Y β 3 b.w b.dw (b.load b.v) ω ≤ B := by
  obtain ⟨v,hv,he,hb⟩ := h
  rw [hu] at he
  have eq := Measure.eqOn_open_of_ae_eq he (Resolvent.killed_openCube_domain 0 _).isOpen
    (hv.mono subset_closure) hc.continuousOn
  rw [localSize, holderPairNorm, hg, holder_eq eq] at hb
  exact hb

end SpontaneousStochasticity.BlockExpansion.Smoothed
