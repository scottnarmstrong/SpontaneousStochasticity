module

public import SpontaneousStochasticity.Deductions.Flux.ViscosityPairing
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Rows
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
import all SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
import all SpontaneousStochasticity.Diffstat.Gradients
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The viscosity derivative of the effective diffusivity -/

public section

namespace SpontaneousStochasticity.Deductions.Flux

open Homogenization MeasureTheory Grad Filter Set Diffstat BlockExpansion
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem signed_energy (ht : fluxTestStmt) (hresponse : meanDefectResponseStmt)
    (hlimit : cutoffDefectLimitStmt) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (adj : Bool) (e : Vec d) (he : vecNormSq e = 1)
    (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun w => ν.1 • (1 : Mat d) + signedSkew m adj w 0) e F) :
    ν.1 * (∫ w, ‖HilbertVec.ofVec e + F w‖ ^ 2 ∂P.toMeasure) =
      (effectiveDiffusivity P hP m ν : ℝ) := by
  let hκ := signed_stationary hP m adj
  have hj := signed_meanFlux hresponse hlimit hP ν m adj e F hF
  have hu : ⟪HilbertVec.ofVec e, HilbertVec.ofVec e⟫_ℝ = 1 := by
    simpa only [HilbertVec.inner_def, HilbertVec.toVec_ofVec, vecNormSq] using he
  have h := energy ht hP hκ ν.1 e F hF
  change _ = ⟪HilbertVec.ofVec e, shellStationaryMeanFlux P ν.1 (signedSkew m adj) e F⟫_ℝ at h
  simpa only [hj, real_inner_smul_right, hu, mul_one] using h

private theorem effectiveDiffusivity_viscosity_of_choice (ht : fluxTestStmt)
    (hresponse : meanDefectResponseStmt) (hlimit : cutoffDefectLimitStmt)
    (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (e : Vec d) (he : vecNormSq e = 1) :
    let S (ν : ℝ) := if hν : 0 < ν then (effectiveDiffusivity P hP m ⟨ν, hν⟩ : ℝ) else 0
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    ContDiffOn ℝ 1 S (Ioi 0) ∧
      ∀ ν : {v : ℝ // 0 < v},
        let F := fluxCorrection ht hP hκ ν e
        let H := fluxCorrection ht hP (stationarySkewField_neg hκ) ν e
        HasDerivAt S (∫ w, ⟪HilbertVec.ofVec e + F w, HilbertVec.ofVec e + H w⟫_ℝ ∂P.toMeasure) ν.1 ∧
          ν.1 * (∫ w, ‖HilbertVec.ofVec e + F w‖ ^ 2 ∂P.toMeasure) =
            (effectiveDiffusivity P hP m ν : ℝ) ∧
          ν.1 * (∫ w, ‖HilbertVec.ofVec e + H w‖ ^ 2 ∂P.toMeasure) =
            (effectiveDiffusivity P hP m ν : ℝ) := by
  intro S hκ
  let G (ν : {v : ℝ // 0 < v}) := stationaryFullGradient P e (fluxCorrection ht hP hκ ν e)
  let H (ν : {v : ℝ // 0 < v}) :=
    stationaryFullGradient P e (fluxCorrection ht hP (stationarySkewField_neg hκ) ν e)
  have hG : Continuous G := stationaryFullGradient_viscosity_continuous ht hP hκ e
  have hH : Continuous H :=
    stationaryFullGradient_viscosity_continuous ht hP (stationarySkewField_neg hκ) e
  have hD (ν : ℝ) (hν : 0 < ν) : HasDerivAt S ⟪G ⟨ν, hν⟩, H ⟨ν, hν⟩⟫_ℝ ν := by
    apply hasDerivAt_iff_tendsto_slope.2
    let D (x : ℝ) := if hx : 0 < x then ⟪G ⟨x, hx⟩, H ⟨ν, hν⟩⟫_ℝ else 0
    have hc : ContinuousOn D (Ioi 0) := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun x : {v : ℝ // 0 < v} => D x.1)
      have hd : (fun x : {v : ℝ // 0 < v} => D x.1) = fun x => ⟪G x, H ⟨ν, hν⟩⟫_ℝ :=
        funext fun x => dite_eq_left x.property
      rw [hd]
      exact hG.inner continuous_const
    have hAt := (hc ν hν).continuousAt (isOpen_Ioi.mem_nhds hν)
    have hsub : Tendsto D (𝓝[≠] ν) (𝓝 ⟪G ⟨ν, hν⟩, H ⟨ν, hν⟩⟫_ℝ) := by
      simpa only [D, dite_eq_left hν] using hAt.tendsto.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ x in 𝓝[≠] ν, 0 < x :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hν)
    apply hsub.congr'
    filter_upwards [hpos, self_mem_nhdsWithin] with x hx hne
    have hxn : x - ν ≠ 0 := sub_ne_zero.mpr (fun hh => hne (Set.mem_singleton_iff.mpr hh))
    change (if h : 0 < x then ⟪G ⟨x, h⟩, H ⟨ν, hν⟩⟫_ℝ else 0) = slope S ν x
    rw [dite_eq_left hx, slope_def_field]
    dsimp only [S]
    rw [dite_eq_left hx, dite_eq_left hν, effectiveDiffusivity_sub_eq ht hresponse hlimit hP m e he,
      mul_div_cancel_left₀ _ hxn]
  refine ⟨?_, fun ν => ?_⟩
  · rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun ν hν => (hD ν hν).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero, continuousOn_iff_continuous_domRestrict]
    change Continuous (fun ν : {v : ℝ // 0 < v} => deriv S ν.1)
    have hd : (fun ν : {v : ℝ // 0 < v} => deriv S ν.1) = fun ν => ⟪G ν, H ν⟫_ℝ :=
      funext fun ν => (hD ν ν.property).deriv
    rw [hd]
    exact hG.inner hH
  · have h := hD ν.1 ν.2
    change HasDerivAt S
      ⟪stationaryFullGradient P e (fluxCorrection ht hP hκ ν e),
        stationaryFullGradient P e (fluxCorrection ht hP (stationarySkewField_neg hκ) ν e)⟫_ℝ
      ν.1 at h
    rw [integral_fullGradient_inner] at h
    refine ⟨h, ?_, ?_⟩
    · exact signed_energy ht hresponse hlimit hP m ν false e he _ (solution ht hP hκ ν e)
    · exact signed_energy ht hresponse hlimit hP m ν true e he _
        (solution ht hP (stationarySkewField_neg hκ) ν e)

/-- Proposition 2.3. The effective diffusivity is continuously differentiable
at positive viscosities. The derivative pairs the forward and transpose
gradients, and their energies agree at unit slope. -/
theorem effectiveDiffusivity_viscosity (ht : fluxTestStmt)
    (hresponse : meanDefectResponseStmt) (hlimit : cutoffDefectLimitStmt)
    (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (e : Vec d) (he : vecNormSq e = 1) :
    let S (ν : ℝ) := if hν : 0 < ν then (effectiveDiffusivity P hP m ⟨ν, hν⟩ : ℝ) else 0
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    ContDiffOn ℝ 1 S (Ioi 0) ∧
      ∀ ν : {v : ℝ // 0 < v},
        let F := stationaryCorrection hP hκ ν e
        let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
        HasDerivAt S (∫ w, ⟪HilbertVec.ofVec e + F w, HilbertVec.ofVec e + H w⟫_ℝ ∂P.toMeasure) ν.1 ∧
          ν.1 * (∫ w, ‖HilbertVec.ofVec e + F w‖ ^ 2 ∂P.toMeasure) =
            (effectiveDiffusivity P hP m ν : ℝ) ∧
          ν.1 * (∫ w, ‖HilbertVec.ofVec e + H w‖ ^ 2 ∂P.toMeasure) =
            (effectiveDiffusivity P hP m ν : ℝ) :=
  effectiveDiffusivity_viscosity_of_choice ht hresponse hlimit hP m e he

/-- The derivative and both energy identities at a specified positive viscosity. -/
theorem effectiveDiffusivity_hasDerivAt_energy (ht : fluxTestStmt)
    (hresponse : meanDefectResponseStmt) (hlimit : cutoffDefectLimitStmt)
    (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) (e : Vec d) (he : vecNormSq e = 1) :
    let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
    HasDerivAt S (∫ w, ⟪HilbertVec.ofVec e + F w, HilbertVec.ofVec e + H w⟫_ℝ ∂P.toMeasure) ν.1 ∧
      ν.1 * (∫ w, ‖HilbertVec.ofVec e + F w‖ ^ 2 ∂P.toMeasure) =
        (effectiveDiffusivity P hP m ν : ℝ) ∧
      ν.1 * (∫ w, ‖HilbertVec.ofVec e + H w‖ ^ 2 ∂P.toMeasure) =
        (effectiveDiffusivity P hP m ν : ℝ) :=
  (effectiveDiffusivity_viscosity_of_choice ht hresponse hlimit hP m e he).2 ν

private theorem forms_of_choice (ht : fluxTestStmt) (hresponse : meanDefectResponseStmt)
    (hlimit : cutoffDefectLimitStmt) (hP : ShellLaw d gamma cstar P)
    (ν : Set.Ioi (0 : ℝ)) (m : ℤ) {e : Vec d} (he : vecNormSq e = 1) :
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := fluxCorrection ht hP hκ ν e
    let K := fluxCorrection ht hP (stationarySkewField_neg hκ) ν e
    let G := stationaryFullGradient P e F
    let H := stationaryFullGradient P e K
    DifferentiableAt ℝ (viscosityProfile hP m) ν.1 ∧
      ν.1 * ⟪G, G⟫_ℝ = (effectiveDiffusivity P hP m ν : ℝ) ∧
      ν.1 * ⟪G, H⟫_ℝ = signedDerivative hP m ν := by
  intro hκ F K G H
  obtain ⟨hd, hen, _⟩ :=
    (effectiveDiffusivity_viscosity_of_choice ht hresponse hlimit hP m e he).2 ν
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · rw [integral_fullGradient_inner e F F]
    simp_rw [real_inner_self_eq_norm_sq]
    exact hen
  · rw [signedDerivative, derivWithin_of_isOpen isOpen_Ioi ν.2, integral_fullGradient_inner e F K]
    exact congrArg (ν.1 * ·) hd.deriv.symm

/-- The diagonal and mixed stationary forms on a unit vector give the
diffusivity and its signed viscosity derivative with the viscosity factor. -/
theorem forms (ht : fluxTestStmt) (hresponse : meanDefectResponseStmt)
    (hlimit : cutoffDefectLimitStmt) (hP : ShellLaw d gamma cstar P)
    (ν : Set.Ioi (0 : ℝ)) (m : ℤ) {e : Vec d} (he : vecNormSq e = 1) :
    let G := stationaryFullGradient P e (correction hP ν m false e)
    let H := stationaryFullGradient P e (correction hP ν m true e)
    DifferentiableAt ℝ (viscosityProfile hP m) ν.1 ∧
      ν.1 * ⟪G, G⟫_ℝ = (effectiveDiffusivity P hP m ν : ℝ) ∧
      ν.1 * ⟪G, H⟫_ℝ = signedDerivative hP m ν :=
  forms_of_choice ht hresponse hlimit hP ν m he

end SpontaneousStochasticity.Deductions.Flux
