module

public import SpontaneousStochasticity.Composite.CutoffLimit
public import SpontaneousStochasticity.CoarseObservables.Model
public import Algsuperdiff.Section3.Cutoff.Law
import SpontaneousStochasticity.Composite.CutoffResponse
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Blocks.CutoffMoments

/-! # Cutoff mean defect on the stationary coefficient law -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Section3 Homogenization Homogenization.Book.Ch04 MeasureTheory
open SpontaneousStochasticity.CoarseObservables SpontaneousStochasticity.Grad

/-- The two formalizations of the cutoff coefficient have the same law.
On the regular event they are the same retained shell sum. -/
theorem composite_cutoff_coefficientLaw_eq {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) :
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    shellSkewCoeffLaw P ν.1 hκ = Cutoff.coefficientCutoffLaw (cutoffABKModel P hP ν) m := by
  intro hκ
  let M := cutoffABKModel P hP ν
  let σ := (Cutoff.cutoffSampleLaw M).toMeasure
  let a := fun ω => skewRegCoeff ν.1 (shellSkewContinuous hκ.2.1 ω)
  have hmap : Measure.map (Subtype.val : Cutoff.CutoffSample d → ShellSequence d) σ =
      P.toMeasure := Cutoff.map_cutoffSampleLaw_val M
  have ha : Measurable a := (measurable_skewRegCoeff ν.1).comp (measurable_shellSkewContinuous hκ)
  have hreg : ∀ᵐ ω : ShellSequence d ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).mpr (Model.omegaReg_measure_eq_one P hP)
  have hreg' : ∀ᵐ ω : Cutoff.CutoffSample d ∂σ, ω.1 ∈ OmegaReg d γ := by
    apply (ae_map_iff measurable_subtype_coe.aemeasurable (Model.omegaReg_measurableSet (d := d) γ)).mp
    rwa [hmap]
  change Measure.map a P.toMeasure = Cutoff.coefficientCutoffLaw M m
  rw [← hmap, Measure.map_map ha measurable_subtype_coe, Cutoff.coefficientCutoffLaw_eq_map]
  apply Measure.map_congr
  filter_upwards [hreg'] with ω hω
  apply RegCoeffField.ext
  intro x
  let j : OmegaReg d γ := ⟨ω.1, hω⟩
  have hg : 0 < γ := M.shellPrefix.gamma_pos
  have he : Gauge.cutoffSampleOfOmegaReg hg j = ω := Subtype.ext rfl
  change ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x =
    Cutoff.coefficientCutoff M.nu m ω x
  rw [Blocks.retainedShellSum_eq_abk_cutoff hg j m x, he, Cutoff.coefficientCutoff_apply]
  rfl

/-- The mean defect of either cutoff orientation is of order γ at the
cutoff scale. -/
theorem cutoff_meanDefect_bound (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : {v : ℝ // 0 < v}),
          let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
          shellMeanDefect (shellSkewCoeffLaw P ν.1 hκ) m ≤ C * γ ∧
            shellMeanDefect (shellSkewCoeffLaw P ν.1 (stationarySkewField_neg hκ)) m ≤ C * γ := by
  obtain ⟨C, g, hC, hg, hg₁, hresp⟩ := cutoff_mean_response d cstar hcstar
  refine ⟨C, g, hC, hg, hg₁, ?_⟩
  intro γ hγ hγg P hP m ν hκ
  let M := cutoffABKModel P hP ν
  let Q := originCube d m
  let s := Annealed.sigmaBar M m
  let μ := shellSkewCoeffLaw P ν.1 hκ
  let : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  let e : Vec d := Pi.single 0 1
  have he : vecNormSq e = 1 := by
    unfold vecNormSq vecDot e
    simp [Pi.single_apply, Finset.sum_ite_eq']
  let p := Observable.inverseSqrtLoad s e
  let q := Observable.sqrtLoad s e
  have hμ : μ = Cutoff.coefficientCutoffLaw M m := composite_cutoff_coefficientLaw_eq hP m ν
  have hscope : AEStronglyMeasurable (restrictionResponseJObservableCubeSet Q p q) μ :=
    (shellSkewCoeffLaw_carrier ν.1 ν.2 hκ).aestronglyMeasurable_restrictionResponseJObservableCubeSet Q p q
  rw [hμ, Cutoff.coefficientCutoffLaw_eq_map] at hscope
  have hEq : shellMeanDefect μ m = ∫ ω, Observable.cutoffResponseJ M m m e ω
      ∂(Cutoff.cutoffSampleLaw M).toMeasure := by
    rw [shell_meanDefect_eq_expectedResponse hP hκ ν.1 ν.2 m e he]
    rw [retainedCutoff_shellEffectiveConductivity_eq hP m ν,
      effectiveDiffusivity_eq_sigmaBar P hP m ν]
    change expectedResponseJCubeSet μ Q p q = _
    rw [expectedResponseJCubeSet, hμ, Cutoff.coefficientCutoffLaw_eq_map,
      integral_map (Cutoff.measurable_coefficientCutoff M.nu m).aemeasurable hscope]
    apply integral_congr_ae
    filter_upwards [Observable.ae_forall_cutoffResponseJ_eq_literal M m m] with ω hω
    exact (hω e).symm
  have hb := (hresp γ hγ hγg P hP m ν e he).2
  rw [← hEq] at hb
  exact ⟨hb, (shell_meanDefect_adjoint ν.1 hκ m).2.trans_le hb⟩

end SpontaneousStochasticity.Composite
