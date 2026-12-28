module

public import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Oscillation
import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Load
import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Smoothing
import SpontaneousStochasticity.Radial.Comparison
import SpontaneousStochasticity.Fixed.DefectMeasurability
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport

/-! # The two applications of radial comparison in Lemma 4.13 -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.LocalEstimates

open Homogenization MeasureTheory Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Section4.Support Algsuperdiff.Section3.Cutoff
open Gauge Radial CoarseObservables ZeroTraceNegativeNorm FractionalNecas
open scoped Convolution

variable [NeZero d]

noncomputable def defect (ν : Set.Ioi (0 : ℝ)) (m k : ℤ) (s : ℝ) (z : Vec d)
    (adj : Bool) (ω : ShellSequence d) :=
  HomogenizationErrorOnCube (originCube d k) (1/32) .infinity (.finite 2)
    (centeredFamily ν m z adj ω) (scalarMatrix s)

private theorem comparison_coeff (hP : ShellLaw d γ cstar P) (hg : 0 < γ)
    (ω : OmegaReg d γ) (ν : Set.Ioi (0 : ℝ)) (m k : ℤ) (z : Vec d) (adj : Bool) (s : ℝ) :
    let Q := originCube d k
    let j := if adj then negateOmegaReg ω else ω
    let a := coefficientCutoffCoeffOn (cutoffABKModel P hP ν) m
      (cutoffSampleOfOmegaReg hg (translateOmegaReg z j)) Q
    (coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg j)).toFun = coeff ν m adj ω.1 ∧
    HomogenizationErrorOnCube Q (1/32) .infinity (.finite 2)
      (rootPointwiseCoeffFamily Q a) (scalarMatrix s) = defect ν m k s z adj ω.1 := by
  intro Q j a
  let b := centeredFamily ν m z adj ω.1
  have ha (x : Vec d) : a.toCoeffField x = coeff ν m adj ω.1 (x+z) := by
    obtain ⟨hp, hn, _, _⟩ := radial_cutoff_coeffs_translate P hP hg ω ν z m k x
    unfold coeff signedSkew
    rw [Blocks.retainedShellSum_eq_abk_cutoff hg ω]
    cases adj
    · exact hp
    · rw [ite_eq_left rfl, ← sub_eq_add_neg]
      exact hn
  constructor
  · funext x
    have hh := ha (x-z)
    dsimp only [a] at hh
    rw [coefficientCutoffCoeffOn_toCoeffField, coefficientCutoff_apply, cutoff_translate_omegaReg,
      sub_add_cancel] at hh
    exact hh
  have hr : CoeffOn.AEEq ((rootPointwiseCoeffFamily Q a).coeffOn Q) (b.coeffOn Q) := by
    refine (rootPointwiseCoeffFamily_root_aeeq Q a).trans ?_
    refine ae_restrict_of_forall_mem (measurableSet_openCubeSet Q) fun x _ => ?_
    rw [ha]
    cases adj
    · rfl
    · change _ = ν.1 • (1 : Mat d) + (Blocks.retainedShellSum m ∅ ∅ ω.1 (x + z)).transpose
      rw [Blocks.retainedShellSum_skew]
      rfl
  unfold defect
  apply Fixed.fixed_defect_eq_of_agree_on_root
  intro R hsub
  have he : ((rootPointwiseCoeffFamily Q a).coeffOn Q).toCoeffField
      =ᵐ[volume.restrict (openCubeSet R)] (b.coeffOn Q).toCoeffField :=
    (show _ =ᵐ[volume.restrict (openCubeSet Q)] _ from hr).filter_mono
      (ae_mono (Measure.restrict_mono_set _ hsub))
  exact ((rootPointwiseCoeffFamily Q a).restrictsTo_of_subset hsub).trans
    (he.trans (b.restrictsTo_of_subset hsub).symm)

omit [NeZero d] in
private theorem flux_eq {ζ : Vec d → ℝ} (h : IsKernel ζ) (m : ℤ) (z : Vec d)
    (a : CoeffField d) (g : Vec d → Vec d) {s : ℝ} (hs : 0 < s) :
    let Q := cube z (m+1)
    let F := fun x => HilbertVec.ofVec (matVecMul (a x - scalarMatrix s) (g x))
    ‖fluxError ζ m s a g z‖ₑ = (ENNReal.ofReal s)⁻¹ *
      ‖(radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator F) z‖ₑ := by
  intro Q F
  have he := smooth_convolution h m (fun x => matVecMul (a x - scalarMatrix s) (g x)) z
    (cube_open z (m+1)).measurableSet (cube_mono z (by omega))
  unfold fluxError
  rw [← he, ← ofReal_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hs, ofReal_norm]
  rfl

omit [NeZero d] in
private theorem osc_eq {ζ : Vec d → ℝ} (h : IsKernel ζ) (m : ℤ) (z : Vec d)
    (w : H1Function (cube z (m+3))) :
    let Q := cube z (m+3)
    let V := cube z (m+2)
    let M := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator w.toFun
    let μ := necasCubeMeasure z ((3 : ℝ) ^ (m+2))
    osc m V w.toFun = (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ *
      eLpNorm (fun x => w.toFun x - volumeAverage V w.toFun) 2 μ ∧
    spatialL2 V (smooth ζ m w.grad) =
      eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i))) 2 μ := by
  intro Q V M μ
  dsimp only [μ]
  rw [cube_measure_eq, osc, zpow_neg, ENNReal.ofReal_inv_of_pos (by positivity)]
  refine ⟨rfl, eLpNorm_congr_ae ?_⟩
  refine Measure.ae_smul_measure ?_ _
  exact ae_restrict_of_forall_mem (cube_open z _).measurableSet fun x hx =>
    (derivative_eq h z m w x hx).symm

private theorem budget_le (z : Vec d) (k : ℤ)
    (a : CoeffOn (cubeDomain (originCube d k))) {ν s B D : ℝ} (hν : 0 < ν)
    (hs : 0 < s) (hD : 0 ≤ D) (hB : 1 ≤ B)
    (w : H1Function (cube z k)) (F : Vec d → Vec d) (L : ℝ≥0∞)
    (hdef : HomogenizationErrorOnCube (originCube d k) (1/32) .infinity (.finite 2)
      (rootPointwiseCoeffFamily (originCube d k) a) (scalarMatrix s) ≤ D)
    (hl : (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ ((3/8 : ℝ) * (k : ℝ))) *
      eLpNorm (cubeEuclideanWspKernel ⟨3/8, by norm_num, by norm_num⟩ FiniteLpExponent.two F)
        2 ((necasCubeMeasure z ((3 : ℝ) ^ k)).prod (volume.restrict (cube z k))) ≤
        ENNReal.ofReal B * L) :
    radialPhysicalBudget z k a ν s w F ≤ ENNReal.ofReal B *
      (ENNReal.ofReal D * energy ν s (cube z k) w.grad + ENNReal.ofReal (1+D^2) * L) := by
  let E := ENNReal.ofReal (HomogenizationErrorOnCube (originCube d k) (1/32) .infinity (.finite 2)
    (rootPointwiseCoeffFamily (originCube d k) a) (scalarMatrix s))
  have he : E ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal hdef
  have he2 : 1 + E ^ 2 ≤ ENNReal.ofReal (1+D^2) := by
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow hD]
    gcongr
  have hb : 1 ≤ ENNReal.ofReal B := ENNReal.one_le_ofReal.mpr hB
  dsimp only [radialPhysicalBudget]
  rw [mul_add (ENNReal.ofReal B), mul_assoc (1 + E ^ 2), mul_assoc (1 + E ^ 2)]
  refine add_le_add (le_trans ?_ (le_mul_of_one_le_left zero_le hb))
    ((mul_le_mul' he2 hl).trans_eq (mul_left_comm _ _ _))
  rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hν.le hs.le) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.sqrt_eq_rpow, cube_measure_eq]
  exact mul_le_mul' he le_rfl

/-- The flux and oscillation bounds with the normalized load and any
upper bound on the defect on the comparison cube. -/
theorem radial_bounds (hd : 2 ≤ d) {ζ : Vec d → ℝ} (h : IsKernel ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P), 0 < γ → γ ≤ 1/32 → ∀ (ω : OmegaReg d γ)
    (ν : Set.Ioi (0 : ℝ)) (m k : ℤ), k ≤ m+3 → ∀ (z : Vec d) (adj : Bool) (β D : ℝ),
    0 < β → β ≤ 1/4 → 0 ≤ D →
    let s := (effectiveDiffusivity P hP m ν : ℝ)
    let Q := cube z k
    let V := cube z (m+2)
    let A := coeff ν m adj ω.1
    defect ν m k s z adj ω.1 ≤ D →
    ∀ (w : H1Function Q) (F : Vec d → Vec d), Loaded A β w F →
    let b := ENNReal.ofReal D * energy ν s Q w.grad + ENNReal.ofReal (1+D^2) * loadSize m β s Q F
    (k = m+1 → ‖fluxError ζ m s A w.grad z‖ₑ ≤ ENNReal.ofReal C * b) ∧
    (k = m+3 → osc m V w.toFun ≤ ENNReal.ofReal C *
      (spatialL2 V (smooth ζ m w.grad) + b)) := by
  obtain ⟨T, hT, ht⟩ := exists_radial_cutoff_comparison d hd ζ h.1 h.2.1 h.2.2.1
    (fun e => h.2.2.2.1 e) h.2.2.2.2.1 h.2.2.2.2.2
  obtain ⟨B, hB, hl⟩ := fractional_load d
  have hb : 0 < B := zero_lt_one.trans_le hB
  refine ⟨(T.toReal+1)*B, by positivity, ?_⟩
  intro γ cstar P hP hg hg' ω ν m k hk z adj β D hβ hβ' hD s Q V A hdef w F hw b
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  obtain ⟨hf, hf', hgk, hload⟩ := hl m k hk z β s hβ hβ' hs F hw.1
  obtain ⟨ha, he⟩ := comparison_coeff hP hg ω ν m k z adj s
  have hbud := budget_le z k _ ν.2 hs hD hB w F _ (he.trans_le hdef) hload
  obtain ⟨htr, hv⟩ := radial_physical_laplace_replacement z k hs w hf
  have H := ht P hP ⟨hg,hg'⟩ ω ν adj m k z F hf' hgk w
  dsimp only at H
  rw [ha] at H
  obtain ⟨_, hflux, hosc⟩ := H _ hw.2 hv htr
  have hT' : T ≤ ENNReal.ofReal (T.toReal+1) :=
    (ENNReal.ofReal_toReal hT.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  rw [ENNReal.ofReal_mul (by positivity)]
  constructor
  · intro hk'
    subst k
    rw [flux_eq h m z A w.grad hs, mul_assoc]
    exact (hflux rfl).trans (mul_le_mul' hT' hbud)
  · intro hk'
    subst k
    rw [(osc_eq h m z w).1, (osc_eq h m z w).2, mul_assoc, mul_add (ENNReal.ofReal B)]
    exact ((hosc rfl).2).trans (mul_le_mul' hT' (add_le_add
      (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hB)) hbud))

end SpontaneousStochasticity.BlockExpansion.LocalEstimates
