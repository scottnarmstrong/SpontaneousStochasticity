module

public import SpontaneousStochasticity.Deductions.Flux.MeanFlux
import SpontaneousStochasticity.Deductions.Flux.Conditioning
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
import all SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
import all SpontaneousStochasticity.BlockExpansion.Stationary.Flux
import all SpontaneousStochasticity.Diffstat.Gradients

/-! # Stationary gradients of the cutoff and its transpose -/

public section

namespace SpontaneousStochasticity.Deductions.Flux

open Homogenization MeasureTheory Grad Filter BlockExpansion Diffstat
open scoped InnerProductSpace Topology

variable {d : ℕ} {γ cstar ρ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {κ : ShellSequence d → Vec d → Mat d} {ν : ℝ}

/-- Both orientations of the cutoff are stationary skew fields of the same range. -/
theorem signed_stationary (hP : ShellLaw d γ cstar P) (r : ℤ) (adj : Bool) :
    Blocks.IsStationarySkewField P (signedSkew r adj)
      (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r) := by
  have h := Blocks.retainedShellSum_cutoff_isStationarySkewField hP r
  cases adj
  · exact h
  · exact stationarySkewField_neg h

private theorem signed_measurable (r : ℤ) (adj : Bool) :
    @Measurable (ShellSequence d) _ (Shell.lowerSigma r Set.univ) _
      (fun ω => signedSkew r adj ω 0) := by
  have h : @Measurable (ShellSequence d) _ (Shell.lowerSigma r Set.univ) _
      (fun ω => Blocks.retainedShellSum r ∅ ∅ ω 0) :=
    ((continuous_eval_const (0 : Vec d)).measurable.comp
      (Blocks.measurable_retainedShellSum r ∅ ∅)).mono
        (Shell.restrictionSigma_mono (fun _ hk => hk.1) le_rfl) le_rfl
  cases adj
  · exact h
  · exact h.neg

private noncomputable def signedCorrection (ht : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d) : ShellGradientL2 P :=
  let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP r
  if adj then fluxCorrection ht hP (stationarySkewField_neg hκ) ν e
  else fluxCorrection ht hP hκ ν e

private theorem signed_solution (ht : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d) :
    IsShellStationaryGradient P (fun ω => coeff ν r adj ω 0) e
      (signedCorrection ht hP ν r adj e) := by
  cases adj
  · exact solution ht hP (signed_stationary hP r false) ν e
  · exact solution ht hP (signed_stationary hP r true) ν e

/-- Linearity of the flux and uniqueness of the correction give linearity
of the full gradient, including its constant part. -/
theorem fullGradient_linear (ht : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    (hκ : Blocks.IsStationarySkewField P κ ρ) (hν : 0 < ν)
    (H : Vec d → ShellGradientL2 P)
    (hH : ∀ a, IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) a (H a)) :
    IsLinearMap ℝ (fun a => Diffstat.stationaryFullGradient P a (H a)) := by
  have hdiv (a : Vec d) := Stationary.solenoidal_of_stationary hP hκ (hH a)
  have hadd (a b : Vec d) : H (a + b) = H a + H b := by
    apply unique ht hP hκ ν hν (a + b) (hH _)
    apply Stationary.stationary_of_solenoidal hP hκ (Submodule.add_mem _ (hH a).1 (hH b).1)
    refine Stationary.solenoidal_congr hP ?_ (Stationary.solenoidal_add (hdiv a) (hdiv b))
    filter_upwards [Lp.coeFn_add (H a) (H b)] with ω hω
    dsimp only [Pi.add_apply, shellSkewFlux]
    rw [hω, Pi.add_apply, show HilbertVec.ofVec (a + b) =
      HilbertVec.ofVec a + HilbertVec.ofVec b from rfl,
      add_add_add_comm (HilbertVec.ofVec a) (HilbertVec.ofVec b),
      smul_add ν (HilbertVec.ofVec a + H a ω), map_add _ (HilbertVec.ofVec a + H a ω),
      add_add_add_comm (ν • (HilbertVec.ofVec a + H a ω))
        (shellSkewOperator κ ω (HilbertVec.ofVec a + H a ω))]
  have hsmul (c : ℝ) (a : Vec d) : H (c • a) = c • H a := by
    apply unique ht hP hκ ν hν (c • a) (hH _)
    apply Stationary.stationary_of_solenoidal hP hκ (Submodule.smul_mem _ c (hH a).1)
    refine Stationary.solenoidal_congr hP ?_ (Stationary.solenoidal_smul c (hdiv a))
    filter_upwards [Lp.coeFn_smul c (H a)] with ω hω
    dsimp only [Pi.smul_apply, shellSkewFlux]
    rw [hω, Pi.smul_apply, show HilbertVec.ofVec (c • a) = c • HilbertVec.ofVec a from rfl,
      ← smul_add, map_smul, smul_comm ν c, smul_add c (ν • _)]
  constructor
  · intro a b
    rw [hadd]
    exact add_add_add_comm (Lp.const 2 P.toMeasure (HilbertVec.ofVec a))
      (Lp.const 2 P.toMeasure (HilbertVec.ofVec b)) (H a) (H b)
  · intro c a
    rw [hsmul]
    exact (smul_add c (Lp.const 2 P.toMeasure (HilbertVec.ofVec a)) (H a)).symm

/-- The conditional expectation of the correction is stationary and hence
equals the correction by uniqueness. -/
theorem correction_measurable (ht : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d) {F : ShellGradientL2 P}
    (hF : IsShellStationaryGradient P (fun ω => coeff ν r adj ω 0) e F) :
    @AEStronglyMeasurable _ _ _ (Shell.lowerSigma r Set.univ) _
      (⇑F) P.toMeasure := by
  have hκ := signed_stationary hP r adj
  obtain ⟨H, _, hH, hHm⟩ := conditional_stationary hP r hκ (signed_measurable r adj) hF
  rw [← unique ht hP hκ ν.1 ν.2 e hH hF]
  exact hHm

/-- Both orientations of the cutoff have the prescribed mean flux. -/
theorem signed_meanFlux (hresponse : meanDefectResponseStmt) (hlimit : cutoffDefectLimitStmt)
    (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d)
    (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + signedSkew r adj ω 0) e F) :
    shellStationaryMeanFlux P ν.1 (signedSkew r adj) e F =
      (effectiveDiffusivity P hP r ν : ℝ) • HilbertVec.ofVec e := by
  let hκ := signed_stationary hP r adj
  have hs : shellEffectiveConductivity (shellSkewCoeffLaw P ν.1 hκ) =
      (effectiveDiffusivity P hP r ν : ℝ) := by
    cases adj
    · exact (hlimit hP r ν).1.1
    · exact (hlimit hP r ν).2.1
  have hl : Tendsto (shellMeanDefect (shellSkewCoeffLaw P ν.1 hκ)) atTop (𝓝 0) := by
    cases adj
    · exact (hlimit hP r ν).1.2
    · exact (hlimit hP r ν).2.2
  have hpos := hs.symm ▸ (effectiveDiffusivity P hP r ν).2
  exact (meanFlux hresponse hP hκ ν.1 ν.2 e F hF hpos hl).trans (congrArg (· • _) hs)

private theorem stationaryGradients_of_choice (ht : fluxTestStmt)
    (hresponse : meanDefectResponseStmt) (hlimit : cutoffDefectLimitStmt)
    (hP : ShellLaw d γ cstar P) (r : ℤ) (ν : Set.Ioi (0 : ℝ)) (adj : Bool) :
    let F := signedCorrection ht hP ν r adj
    let s := (effectiveDiffusivity P hP r ν : ℝ)
    IsLinearMap ℝ (fun e => stationaryFullGradient P e (F e)) ∧
    ∀ e : Vec d,
      let G := fun ω => HilbertVec.ofVec e + F e ω
      let J := shellSkewFlux ν.1 (signedSkew r adj) G
      IsShellStationaryGradient P (fun ω => coeff ν r adj ω 0) e (F e) ∧
      SolenoidalRealization P J ∧
      (∀ H : ShellGradientL2 P, H ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ →
        SolenoidalRealization P
          (shellSkewFlux ν.1 (signedSkew r adj) (fun ω => HilbertVec.ofVec e + H ω)) →
        H = F e) ∧
      @AEStronglyMeasurable _ _ _ (Shell.lowerSigma r Set.univ) _ G P.toMeasure ∧
      Integrable J P.toMeasure ∧ (∫ ω, J ω ∂P.toMeasure) = s • HilbertVec.ofVec e ∧
      Integrable (fun ω => ‖G ω‖ ^ 2) P.toMeasure ∧
      ν.1 * (∫ ω, ‖G ω‖ ^ 2 ∂P.toMeasure) = s * vecNormSq e := by
  intro F s
  have hκ := signed_stationary hP r adj
  have hsol := signed_solution ht hP ν r adj
  refine ⟨fullGradient_linear ht hP hκ ν.2 F hsol, ?_⟩
  intro e G J
  have hF := hsol e
  have hG : MemLp G 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp (F e))
  have hJ : (∫ ω, J ω ∂P.toMeasure) = s • HilbertVec.ofVec e :=
    signed_meanFlux hresponse hlimit hP ν r adj e (F e) hF
  refine ⟨hF, Stationary.solenoidal_of_stationary hP hκ hF, ?_, ?_,
    Stationary.flux_integrable hκ ν.1 e (F e), hJ,
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG, ?_⟩
  · intro H hH hsolH
    exact unique ht hP hκ ν.1 ν.2 e (Stationary.stationary_of_solenoidal hP hκ hH hsolH) hF
  · exact aestronglyMeasurable_const.add (correction_measurable ht hP ν r adj e hF)
  · calc
      _ = ⟪HilbertVec.ofVec e, ∫ ω, J ω ∂P.toMeasure⟫_ℝ :=
        energy ht hP hκ ν.1 e (F e) hF
      _ = _ := by
        rw [hJ, real_inner_smul_right, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
        rfl

/-- Proposition 4.3. The unique stationary gradient is linear in the slope
and measurable in the lower shells. The effective diffusivity gives
its mean flux and energy in either orientation. -/
theorem stationaryGradients (ht : fluxTestStmt) (hresponse : meanDefectResponseStmt)
    (hlimit : cutoffDefectLimitStmt) : stationaryGradientsStmt :=
  fun _ _ _ _ hP r ν adj => stationaryGradients_of_choice ht hresponse hlimit hP r ν adj

end SpontaneousStochasticity.Deductions.Flux
