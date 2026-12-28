module

public import SpontaneousStochasticity.Grad.StationaryMeanFlux
public import SpontaneousStochasticity.Blocks.ClassMembership
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
import SpontaneousStochasticity.Grad.AnnealedIntegrability
import SpontaneousStochasticity.CoarseObservables.Annealed
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Gauge.Recentered
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Homogenization.CoarseGraining.CoarseBounds.AeBridge
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # The retained cutoff and the effective diffusivity -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book.Ch04 Algsuperdiff.Section3.Cutoff MeasureTheory Filter
open scoped Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- At the origin, the level-zero stationary cutoff is the anchored
stream on the common regular carrier. -/
theorem anchoredStream_origin_eq_retainedCutoff
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) :
    anchoredStream hg j 0 = Blocks.retainedShellSum 0 ∅ ∅ j.1 0 :=
  (Gauge.anchoredStream_zero_eq_cutoff_zero hg j).trans
    (Blocks.retainedShellSum_eq_abk_cutoff hg.1 j 0 0).symm

private theorem retainedCutoff_annealed_entries (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) (Q : TriadicCube d) (i j : BlockCoord d) :
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let μ := shellSkewCoeffLaw P ν.1 hκ
    let U := openCubeSet Q
    letI : CompactSpace (closure U) := isCompact_iff_compactSpace.1
      (CoarseObservables.cutoff_isCompact_closure_openCubeSet Q)
    blockMatEntry (annealedBlockMatrix μ (cubeSet Q)) i j =
      ∫ ω, toFullBlockMat (coarseBlockMatrix U (CoarseObservables.localCutoffCoeff U ω m ν.1)) i j ∂P.toMeasure := by
  let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
  let μ := shellSkewCoeffLaw P ν.1 hκ
  let U := openCubeSet Q
  let a (ω : ShellSequence d) := skewRegCoeff ν.1 (shellSkewContinuous hκ.2.1 ω)
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (CoarseObservables.cutoff_isCompact_closure_openCubeSet Q)
  have ha : Measurable a := (measurable_skewRegCoeff ν.1).comp (measurable_shellSkewContinuous hκ)
  have hI := RestrictionLawCarrier.integrable_blockMatEntry_coarseBlockMatrix_cubeSet_of_integrable_coarseFullBlockMatrixAtCube
    (integrable_shell_coarseBlocks hP hκ ν.1 ν.2 Q) i j
  have hreg : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d gamma :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).mpr (Model.omegaReg_measure_eq_one P hP)
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : NeZero d := ⟨by omega⟩
  have hg : 0 < gamma := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.gamma_pos
  have hEq : blockMatEntry (annealedBlockMatrix μ (cubeSet Q)) i j =
      ∫ r, blockMatEntry (coarseBlockMatrix (cubeSet Q) r.toFun) i j ∂μ := by
    cases i <;> cases j <;> rfl
  change blockMatEntry (annealedBlockMatrix μ (cubeSet Q)) i j = _
  rw [hEq, show μ = Measure.map a P.toMeasure from rfl, integral_map ha.aemeasurable hI.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hreg] with ω hω
  let c := Gauge.cutoffSampleOfOmegaReg hg ⟨ω, hω⟩
  have hlocal := CoarseObservables.localCutoffCoeff_ae_eq_abk_cutoff
    (U := U) (measurableSet_openCubeSet Q) c m ν.1
  have hf : (a ω).toFun = (coefficientCutoff ν.1 m c).toFun := by
    funext x
    change ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x = _
    rw [coefficientCutoff_apply, Blocks.retainedShellSum_eq_abk_cutoff hg ⟨ω, hω⟩ m x]
  have hRepr : (a ω).toFun =ᵐ[volumeMeasureOn U] (coefficientCutoff ν.1 m c).toFun :=
    Eventually.of_forall (congrFun hf)
  have hae : (a ω).toFun =ᵐ[volumeMeasureOn U] CoarseObservables.localCutoffCoeff U ω m ν.1 :=
    hRepr.trans hlocal.symm
  rw [coarseBlockMatrix_cubeSet_eq_openCubeSet_of_triadicCube, coarseBlockMatrix_congr_of_ae_eq hae]
  rfl

/-- Lemma 4.2: for the flows with a cutoff the two scalars converge to the effective diffusivity and
its inverse. -/
theorem retainedCutoff_annealed_scalar_limits (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) :
    let μ := shellSkewCoeffLaw P ν.1 (Blocks.retainedShellSum_cutoff_isStationarySkewField hP m)
    let s := (effectiveDiffusivity P hP m ν : ℝ)
    Tendsto (fun n : ℕ => shellAnnealedB μ (n : ℤ)) atTop (𝓝 s) ∧
      Tendsto (fun n : ℕ => shellAnnealedInverseStar μ (n : ℤ)) atTop (𝓝 s⁻¹) := by
  let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
  let μ := shellSkewCoeffLaw P ν.1 hκ
  let s := (effectiveDiffusivity P hP m ν : ℝ)
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : NeZero d := ⟨by omega⟩
  let i : Fin d := 0
  have h := CoarseObservables.annealed_localCutoff_tendsto_shellLaw P hP m ν
  have h₁ := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h (Sum.inl i)) (Sum.inl i)
  have h₂ := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h (Sum.inr i)) (Sum.inr i)
  have h₁eq (n : ℕ) :
      shellAnnealedB μ (n : ℤ) = blockMatEntry
        (annealedBlockMatrix μ (cubeSet (originCube d (n : ℤ)))) (Sum.inl i) (Sum.inl i) := by
    change _ = annealedBAtScale μ (n : ℤ) i i
    rw [(shell_annealed_scalar_blocks hP hκ ν.1 ν.2 n).1]
    simp [μ]
  have h₂eq (n : ℕ) :
      shellAnnealedInverseStar μ (n : ℤ) = blockMatEntry
        (annealedBlockMatrix μ (cubeSet (originCube d (n : ℤ)))) (Sum.inr i) (Sum.inr i) := by
    change _ = annealedSigmaStarInvAtScale μ (n : ℤ) i i
    rw [(shell_annealed_scalar_blocks hP hκ ν.1 ν.2 n).2.1]
    simp [μ]
  constructor
  · convert h₁ using 2
    · rename_i n
      exact (h₁eq n).trans (retainedCutoff_annealed_entries hP m ν _ _ _)
    · simp [toFullBlockMat, Homogenization.Book.Ch02.blockDiag]
  · convert h₂ using 2
    · rename_i n
      exact (h₂eq n).trans (retainedCutoff_annealed_entries hP m ν _ _ _)
    · simp [toFullBlockMat, Homogenization.Book.Ch02.blockDiag]

/-- At the retained cutoff, the general effective conductivity equals
the diffusivity, by uniqueness of the common annealed limit. -/
theorem retainedCutoff_shellEffectiveConductivity_eq (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) :
    let μ := shellSkewCoeffLaw P ν.1 (Blocks.retainedShellSum_cutoff_isStationarySkewField hP m)
    shellEffectiveConductivity μ = (effectiveDiffusivity P hP m ν : ℝ) := by
  let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
  let μ := shellSkewCoeffLaw P ν.1 hκ
  let s := effectiveDiffusivity P hP m ν
  have h := (retainedCutoff_annealed_scalar_limits hP m ν).2
  have hl := (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).2.1.comp
    (tendsto_natCast_atTop_atTop (R := ℤ))
  have hs : (s : ℝ)⁻¹ ≠ 0 := inv_ne_zero s.2.ne'
  have hu : Tendsto (fun n : ℕ => shellAnnealedStar μ (n : ℤ)) atTop (𝓝 (s : ℝ)) := by
    have hinv := (continuousAt_inv₀ hs).tendsto.comp h
    change Tendsto (fun n : ℕ => (shellAnnealedInverseStar μ (n : ℤ))⁻¹) atTop (𝓝 ((s : ℝ)⁻¹)⁻¹) at hinv
    rw [inv_inv] at hinv
    exact hinv
  exact tendsto_nhds_unique hl hu

/-- The mean defect of the retained cutoff tends to zero on the
positive scales used by the annealed cutoff theorem. -/
theorem retainedCutoff_meanDefect_nat_tendsto_zero (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) :
    let μ := shellSkewCoeffLaw P ν.1 (Blocks.retainedShellSum_cutoff_isStationarySkewField hP m)
    Tendsto (fun n : ℕ => shellMeanDefect μ (n : ℤ)) atTop (𝓝 0) := by
  let μ := shellSkewCoeffLaw P ν.1 (Blocks.retainedShellSum_cutoff_isStationarySkewField hP m)
  let s := (effectiveDiffusivity P hP m ν : ℝ)
  have he : shellEffectiveConductivity μ = s := retainedCutoff_shellEffectiveConductivity_eq hP m ν
  obtain ⟨hb, hr⟩ := retainedCutoff_annealed_scalar_limits hP m ν
  have hs : s ≠ 0 := (effectiveDiffusivity P hP m ν).2.ne'
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have h := (((hb.div_const s).add (hr.const_mul s)).sub htwo).div_const 2
  change Tendsto (fun n : ℕ => (shellAnnealedB μ (n : ℤ) / s +
    s * shellAnnealedInverseStar μ (n : ℤ) - 2) / 2) atTop (𝓝 ((s / s + s * s⁻¹ - 2) / 2)) at h
  rw [div_self hs, mul_inv_cancel₀ hs, show ((1 : ℝ) + 1 - 2) / 2 = 0 by norm_num] at h
  change Tendsto (fun n : ℕ => shellMeanDefect μ (n : ℤ)) atTop (𝓝 0)
  simpa only [shellMeanDefect, he] using h

/-- The mean flux of the stationary retained cutoff is the effective
diffusivity applied to the slope. -/
theorem retainedCutoff_stationary_meanFlux (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P
      (fun ω => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω 0) e F) :
    shellStationaryMeanFlux P ν.1 (fun ω x => Blocks.retainedShellSum m ∅ ∅ ω x) e F =
      (effectiveDiffusivity P hP m ν : ℝ) • HilbertVec.ofVec e := by
  let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
  let μ := shellSkewCoeffLaw P ν.1 hκ
  have hNat := retainedCutoff_meanDefect_nat_tendsto_zero hP m ν
  have htoNat : Tendsto Int.toNat atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n : ℤ)] with z hz
    omega
  have hlim : Tendsto (shellMeanDefect μ) atTop (𝓝 0) := by
    refine (hNat.comp htoNat).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with z hz
    rw [Function.comp_apply, Int.toNat_of_nonneg hz]
  have h := shell_stationary_meanFlux_eq hP hκ ν.1 ν.2 e F hF hlim
  rw [retainedCutoff_shellEffectiveConductivity_eq hP m ν] at h
  exact h

end SpontaneousStochasticity.Grad
