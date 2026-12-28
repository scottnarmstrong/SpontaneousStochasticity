module

public import SpontaneousStochasticity.Deductions.Flux.Stationary
import SpontaneousStochasticity.BlockExpansion.Stationary.Flux
import Mathlib.MeasureTheory.Function.Holder

/-! # Continuity of the gradients and the two-viscosity pairing -/

public section

namespace SpontaneousStochasticity.Deductions.Flux

open Homogenization MeasureTheory Grad Filter BlockExpansion Diffstat
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Continuity uses the estimate with the second viscosity fixed at the point of
continuity, so the L² norm on its right is a fixed finite number. -/
theorem stationaryFullGradient_viscosity_continuous (ht : fluxTestStmt) (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (e : Vec d) :
    Continuous (fun ν : {v : ℝ // 0 < v} =>
      stationaryFullGradient P e (fluxCorrection ht hP hκ ν e)) := by
  let G (ν : {v : ℝ // 0 < v}) := stationaryFullGradient P e (fluxCorrection ht hP hκ ν e)
  change Continuous G
  rw [continuous_iff_continuousAt]
  intro ν
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hcoe : Continuous (Subtype.val : {v : ℝ // 0 < v} → ℝ) := continuous_subtype_val
  have hb : Tendsto (fun x : {v : ℝ // 0 < v} => |ν.1 - x.1| * ‖G ν‖ / x.1) (𝓝 ν) (𝓝 0) := by
    have hc : ContinuousAt (fun x : {v : ℝ // 0 < v} => |ν.1 - x.1| * ‖G ν‖ / x.1) ν :=
      (((continuous_const.sub hcoe).abs.mul continuous_const).continuousAt
        (x := ν)).div hcoe.continuousAt ν.2.ne'
    simpa only [sub_self, abs_zero, zero_mul, zero_div] using hc.tendsto
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hb
  have h := differenceBound ht hP hκ x.1 ν.1 e (solution ht hP hκ x e) (solution ht hP hκ ν e)
  rw [le_div_iff₀ x.2, mul_comm, norm_sub_rev]
  exact h

/-- The L² pairing equals the integral of the affine representatives. -/
theorem integral_fullGradient_inner (e : Vec d) (F H : ShellGradientL2 P) :
    ⟪stationaryFullGradient P e F, stationaryFullGradient P e H⟫_ℝ =
      ∫ w, ⟪HilbertVec.ofVec e + F w, HilbertVec.ofVec e + H w⟫_ℝ ∂P.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_stationaryFullGradient_apply e F, ae_stationaryFullGradient_apply e H]
    with w hF hH
  exact congrArg₂ (inner ℝ) hF hH

private theorem neg_shellSkewOperator_apply
    (κ : ShellSequence d → Vec d → Mat d) (ω : ShellSequence d) (u : HilbertVec d) :
    shellSkewOperator (fun ω x => -κ ω x) ω u = -shellSkewOperator κ ω u := by
  change matToHilbertOperator d (-κ ω 0) u = -matToHilbertOperator d (κ ω 0) u
  rw [map_neg, neg_apply]

private theorem inner_shellSkewOperator_swap
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ω : ShellSequence d) (u v : HilbertVec d) :
    ⟪shellSkewOperator κ ω u, v⟫_ℝ = ⟪shellSkewOperator (fun ω x => -κ ω x) ω v, u⟫_ℝ := by
  have hh := inner_shellSkewOperator_self_eq_zero hκ ω (u + v)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_shellSkewOperator_self_eq_zero hκ ω u,
    inner_shellSkewOperator_self_eq_zero hκ ω v, zero_add, add_zero] at hh
  rw [neg_shellSkewOperator_apply, inner_neg_left]
  exact eq_neg_of_add_eq_zero_left hh

private theorem skewFlux_cross_sub
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν₁ ν₂ : ℝ) (e : Vec d) (F H : ShellGradientL2 P) (ω : ShellSequence d) :
    let E := HilbertVec.ofVec e
    let G (ω : ShellSequence d) := E + F ω
    let K (ω : ShellSequence d) := E + H ω
    let Φ := shellSkewFlux ν₂ κ G
    let Ψ := shellSkewFlux ν₁ (fun ω x => -κ ω x) K
    ⟪Φ ω, H ω⟫_ℝ - ⟪Ψ ω, F ω⟫_ℝ =
      (ν₂ - ν₁) * ⟪G ω, K ω⟫_ℝ - ⟪Φ ω, E⟫_ℝ + ⟪Ψ ω, E⟫_ℝ := by
  intro E G K Φ Ψ
  have h₁ : ⟪Φ ω, K ω⟫_ℝ = ⟪Φ ω, E⟫_ℝ + ⟪Φ ω, H ω⟫_ℝ := inner_add_right ..
  have h₂ : ⟪Ψ ω, G ω⟫_ℝ = ⟪Ψ ω, E⟫_ℝ + ⟪Ψ ω, F ω⟫_ℝ := inner_add_right ..
  have h₃ : ⟪Φ ω, K ω⟫_ℝ - ⟪Ψ ω, G ω⟫_ℝ = (ν₂ - ν₁) * ⟪G ω, K ω⟫_ℝ := by
    change ⟪shellSkewFlux ν₂ κ G ω, K ω⟫_ℝ -
      ⟪shellSkewFlux ν₁ (fun ω x => -κ ω x) K ω, G ω⟫_ℝ = _
    rw [shellSkewFlux, shellSkewFlux, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left,
      inner_shellSkewOperator_swap hκ ω (G ω) (K ω), real_inner_comm (K ω) (G ω)]
    ring
  linarith only [h₁, h₂, h₃]

/-- The change in affine flux between the forward and transpose equations
equals the viscosity increment times their gradient pairing. -/
private theorem cross_meanFlux (ht : fluxTestStmt) (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν₁ ν₂ : ℝ) (e : Vec d) {F H : ShellGradientL2 P}
    (hF : IsShellStationaryGradient P (fun ω => ν₂ • (1 : Mat d) + κ ω 0) e F)
    (hH : IsShellStationaryGradient P (fun ω => ν₁ • (1 : Mat d) + -κ ω 0) e H) :
    let E := HilbertVec.ofVec e
    ⟪E, shellStationaryMeanFlux P ν₂ κ e F⟫_ℝ -
        ⟪E, shellStationaryMeanFlux P ν₁ (fun ω x => -κ ω x) e H⟫_ℝ =
      (ν₂ - ν₁) * ⟪stationaryFullGradient P e F, stationaryFullGradient P e H⟫_ℝ := by
  intro E
  let G (ω : ShellSequence d) := E + F ω
  let K (ω : ShellSequence d) := E + H ω
  let Φ := shellSkewFlux ν₂ κ G
  let Ψ := shellSkewFlux ν₁ (fun ω x => -κ ω x) K
  have hκt := stationarySkewField_neg hκ
  have hG : MemLp G 2 P.toMeasure := (memLp_const E).add (Lp.memLp F)
  have hK : MemLp K 2 P.toMeasure := (memLp_const E).add (Lp.memLp H)
  have hΦ : Integrable Φ P.toMeasure := Stationary.flux_integrable hκ ν₂ e F
  have hΨ : Integrable Ψ P.toMeasure := Stationary.flux_integrable hκt ν₁ e H
  have hpair : Integrable (fun ω => ⟪G ω, K ω⟫_ℝ) P.toMeasure :=
    memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 hG hK)
  let a (ω : ShellSequence d) := (ν₂ - ν₁) * ⟪G ω, K ω⟫_ℝ
  let b (ω : ShellSequence d) := ⟪E, Φ ω⟫_ℝ
  let c (ω : ShellSequence d) := ⟪E, Ψ ω⟫_ℝ
  have he : (fun ω => ⟪Φ ω, H ω⟫_ℝ - ⟪Ψ ω, F ω⟫_ℝ) = (a - b) + c := by
    funext ω
    have h := skewFlux_cross_sub hκ ν₁ ν₂ e F H ω
    change _ = (ν₂ - ν₁) * ⟪G ω, K ω⟫_ℝ - ⟪E, Φ ω⟫_ℝ + ⟪E, Ψ ω⟫_ℝ
    rw [real_inner_comm (Φ ω) E, real_inner_comm (Ψ ω) E]
    exact h
  have ha : Integrable a P.toMeasure := hpair.const_mul _
  have hb : Integrable b P.toMeasure := hΦ.const_inner E
  have hc : Integrable c P.toMeasure := hΨ.const_inner E
  have hi : Integrable (fun ω => ⟪Φ ω, H ω⟫_ℝ - ⟪Ψ ω, F ω⟫_ℝ) P.toMeasure :=
    he ▸ (ha.sub hb).add hc
  have hz := pairedTest ht hP hF.1 hH.1
    (Stationary.solenoidal_of_stationary hP hκ hF)
    (Stationary.solenoidal_of_stationary hP hκt hH)
    (fluxMoment hκ ν₂ e F) (fluxMoment hκt ν₁ e H) hi
  rw [he, integral_add' (ha.sub hb) hc, integral_sub' ha hb] at hz
  change (∫ ω, (ν₂ - ν₁) * ⟪G ω, K ω⟫_ℝ ∂P.toMeasure) -
    (∫ ω, ⟪E, Φ ω⟫_ℝ ∂P.toMeasure) + (∫ ω, ⟪E, Ψ ω⟫_ℝ ∂P.toMeasure) = 0 at hz
  rw [integral_const_mul, integral_inner hΦ, integral_inner hΨ, ← integral_fullGradient_inner] at hz
  change ⟪E, ∫ ω, Φ ω ∂P.toMeasure⟫_ℝ - ⟪E, ∫ ω, Ψ ω ∂P.toMeasure⟫_ℝ = _
  linarith only [hz]

/-- At unit slope the forward-transpose pairing gives the exact
finite difference of effective diffusivity between any two viscosities. -/
theorem effectiveDiffusivity_sub_eq (ht : fluxTestStmt) (hresponse : meanDefectResponseStmt)
    (hlimit : cutoffDefectLimitStmt) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (e : Vec d) (he : vecNormSq e = 1) (ν₁ ν₂ : {v : ℝ // 0 < v}) :
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := fluxCorrection ht hP hκ ν₂ e
    let H := fluxCorrection ht hP (stationarySkewField_neg hκ) ν₁ e
    (effectiveDiffusivity P hP m ν₂ : ℝ) - (effectiveDiffusivity P hP m ν₁ : ℝ) =
      (ν₂.1 - ν₁.1) * ⟪stationaryFullGradient P e F, stationaryFullGradient P e H⟫_ℝ := by
  intro hκ F H
  have hF := solution ht hP hκ ν₂ e
  have hH := solution ht hP (stationarySkewField_neg hκ) ν₁ e
  have hj₂ := signed_meanFlux hresponse hlimit hP ν₂ m false e F hF
  have hj₁ := signed_meanFlux hresponse hlimit hP ν₁ m true e H hH
  have hunit : ⟪HilbertVec.ofVec e, HilbertVec.ofVec e⟫_ℝ = 1 := by
    simpa only [HilbertVec.inner_def, HilbertVec.toVec_ofVec, vecNormSq] using he
  have h := cross_meanFlux ht hP hκ ν₁.1 ν₂.1 e hF hH
  change ⟪HilbertVec.ofVec e, shellStationaryMeanFlux P ν₂.1 (signedSkew m false) e F⟫_ℝ -
      ⟪HilbertVec.ofVec e, shellStationaryMeanFlux P ν₁.1 (signedSkew m true) e H⟫_ℝ = _ at h
  simpa only [hj₂, hj₁, real_inner_smul_right, hunit, mul_one] using h

end SpontaneousStochasticity.Deductions.Flux
