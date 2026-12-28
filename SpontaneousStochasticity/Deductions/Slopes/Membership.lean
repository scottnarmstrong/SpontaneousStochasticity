module

public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
import SpontaneousStochasticity.Deductions.Slopes.PhysicalSubsequence
import SpontaneousStochasticity.Fixed.FieldShellMeasurable
import SpontaneousStochasticity.Grad.AnnealedAdjoint
import SpontaneousStochasticity.Grad.StationaryMeanFlux
import SpontaneousStochasticity.Grad.StationaryExistence
import SpontaneousStochasticity.Grad.SkewFieldFlux
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section4.Provider.ExcessDecay.HarmonicReplacement
import Homogenization.Sobolev.PotentialSolenoidalL2Recovery

/-! # The flux and energy identities for the admitted stationary gradients -/

public section

namespace SpontaneousStochasticity.Deductions.Slopes

open Homogenization MeasureTheory Filter Grad Fixed BlockExpansion Interfaces.Fixed
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem gradient_memLp (e : Vec d) (F : ShellGradientL2 P) :
    MemLp (fun ω => HilbertVec.ofVec e + F ω) 2 P.toMeasure :=
  (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)

private theorem flux_solenoidal (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F) :
    SolenoidalRealization P (shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)) := by
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  have hm : Measurable G := measurable_const.add (Lp.stronglyMeasurable F).measurable
  filter_upwards [ae_stationary_gradient_flux_divergence_free hP hκ ν e F hF,
    ae_memLp_two_shellSkewFlux hP hκ ν hm (gradient_memLp e F)] with ω hd hL
  intro M
  let U : Set (Vec d) := triadicCube d M
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))).isFiniteMeasure_restrict_volume
  have hmL := (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (hL M)
  exact ⟨hmL, IsSolenoidalOn.of_test_of_contDiff_of_memVectorL2 hmL (triadicCube d M).isOpen (hd M)⟩

private theorem solenoidal_sub {J₁ J₂ : ShellSequence d → HilbertVec d}
    (h₁ : SolenoidalRealization P J₁) (h₂ : SolenoidalRealization P J₂) :
    SolenoidalRealization P (fun ω => J₁ ω - J₂ ω) := by
  filter_upwards [h₁, h₂] with ω h₁ h₂
  intro M
  refine ⟨(h₁ M).1.sub (h₂ M).1, fun ψ => ?_⟩
  let g (J : ShellSequence d → HilbertVec d) (x : Vec d) := (shellRealization J ω x).toVec
  change (∫ x in (triadicCube d M : Set (Vec d)),
    vecDot (g J₁ x - g J₂ x) (ψ.toH1Function.grad x)) = 0
  rw [Algsuperdiff.Section4.Provider.ExcessDecay.integral_vecDot_sub_left_split
    (h₁ M).1 (h₂ M).1 (fun _ => rfl) ψ]
  exact sub_eq_zero.mpr (((h₁ M).2 ψ).trans ((h₂ M).2 ψ).symm)

private theorem single_flux_test (htest : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) {G : ShellSequence d → HilbertVec d} (hG : MemLp G 2 P.toMeasure)
    {J : ShellSequence d → HilbertVec d} {F : ShellGradientL2 P}
    (hF : F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (heq : J =ᵐ[P.toMeasure] shellSkewFlux ν κ G) (hJ : SolenoidalRealization P J)
    (hpair : Integrable (fun ω => ⟪J ω, F ω⟫_ℝ) P.toMeasure) :
    (∫ ω, ⟪J ω, F ω⟫_ℝ ∂P.toMeasure) = 0 := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  obtain ⟨q, hq₁, hq, hq₂⟩ := exists_testing_exponent hd
  have hm := (memLp_shellSkewFlux hκ ν hG hq₁.le hq₂).ae_eq heq.symm
  have h := (htest d hd γ cstar P hP q hq hq₂).2 1 (fun _ => F) (fun _ => J)
    (fun _ => ⟨hF, hm, hJ⟩)
  simpa only [Fin.sum_univ_one] using h (by simpa only [Fin.sum_univ_one] using hpair)

private theorem inner_flux_self {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : ℝ)
    (G : ShellSequence d → HilbertVec d) (ω : ShellSequence d) :
    ⟪shellSkewFlux ν κ G ω, G ω⟫_ℝ = ν * ‖G ω‖ ^ 2 := by
  rw [shellSkewFlux, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    inner_shellSkewOperator_self_eq_zero hκ, add_zero]

/-- Testing the difference flux with its own potential gradient determines
a stationary gradient uniquely at its prescribed affine slope. -/
theorem stationary_gradient_unique (htest : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v}) (e : Vec d)
    {F₁ F₂ : ShellGradientL2 P}
    (h₁ : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F₁)
    (h₂ : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F₂) : F₁ = F₂ := by
  let D := F₁ - F₂
  let G (F : ShellGradientL2 P) (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  let J (ω : ShellSequence d) := shellSkewFlux ν κ (G F₁) ω - shellSkewFlux ν κ (G F₂) ω
  have hJ : SolenoidalRealization P J :=
    solenoidal_sub (flux_solenoidal hP hκ ν e F₁ h₁) (flux_solenoidal hP hκ ν e F₂ h₂)
  have heq : J =ᵐ[P.toMeasure] shellSkewFlux ν κ D := by
    filter_upwards [Lp.coeFn_sub F₁ F₂] with ω hω
    simp only [J, shellSkewFlux, G, D, hω, Pi.sub_apply, smul_add, smul_sub, map_add, map_sub]
    abel
  have hinner : (fun ω => ⟪J ω, D ω⟫_ℝ) =ᵐ[P.toMeasure] fun ω => ν.1 * ‖D ω‖ ^ 2 :=
    heq.mono fun ω hω => (congrArg (fun q => ⟪q, D ω⟫_ℝ) hω).trans (inner_flux_self hκ ν D ω)
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable D)).1 (Lp.memLp D)
  have hz := single_flux_test htest hP hκ ν (Lp.memLp D) (Submodule.sub_mem _ h₁.1 h₂.1)
    heq hJ ((hsq.const_mul ν.1).congr hinner.symm)
  rw [integral_congr_ae hinner, integral_const_mul, mul_eq_zero] at hz
  have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq).1 (hz.resolve_left ν.2.ne')
  apply Lp.ext
  filter_upwards [hzero, Lp.coeFn_sub F₁ F₂] with ω hω hDiff
  change ‖D ω‖ ^ 2 = 0 at hω
  have hD : D ω = 0 :=
    norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hω))
  exact sub_eq_zero.mp (hDiff.symm.trans hD)

private theorem energy_from_flux (htest : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F) :
    let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
    let J := shellSkewFlux ν κ G
    Integrable J P.toMeasure ∧
      ν * (∫ ω, ‖G ω‖ ^ 2 ∂P.toMeasure) = ⟪∫ ω, J ω ∂P.toMeasure, HilbertVec.ofVec e⟫_ℝ := by
  intro G J
  have hG := gradient_memLp e F
  have hJ : Integrable J P.toMeasure := by
    simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using
      memLp_shellSkewFlux hκ ν hG (q := 1) le_rfl one_lt_two
  refine ⟨hJ, ?_⟩
  have hsq := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  have he : (fun ω => ⟪J ω, F ω⟫_ℝ) =
      fun ω => ν * ‖G ω‖ ^ 2 - ⟪J ω, HilbertVec.ofVec e⟫_ℝ := by
    funext ω
    have hh := inner_flux_self hκ ν G ω
    change ⟪J ω, HilbertVec.ofVec e + F ω⟫_ℝ = _ at hh
    rw [inner_add_right] at hh
    linarith only [hh]
  have hi : Integrable (fun ω => ⟪J ω, F ω⟫_ℝ) P.toMeasure := by
    rw [he]
    exact (hsq.const_mul ν).sub (hJ.inner_const (HilbertVec.ofVec e))
  have hz := single_flux_test htest hP hκ ν hG hF.1 (EventuallyEq.refl _ _)
    (flux_solenoidal hP hκ ν e F hF) hi
  rw [he, integral_sub (hsq.const_mul ν) (hJ.inner_const _), integral_const_mul] at hz
  have heq : (∫ ω, ⟪J ω, HilbertVec.ofVec e⟫_ℝ ∂P.toMeasure) =
      ⟪∫ ω, J ω ∂P.toMeasure, HilbertVec.ofVec e⟫_ℝ := by
    simpa only [real_inner_comm] using integral_inner hJ (HilbertVec.ofVec e)
  exact (sub_eq_zero.mp hz).trans heq

private theorem flux_eq_matVecMul {κ : ShellSequence d → Vec d → Mat d} (ν : ℝ)
    (G : ShellSequence d → HilbertVec d) (ω : ShellSequence d) :
    shellSkewFlux ν κ G ω =
      HilbertVec.ofVec (matVecMul (ν • (1 : Mat d) + κ ω 0) (G ω).toVec) := by
  rw [← shellSkewFlux_toVec ν κ G ω, HilbertVec.ofVec_toVec]

private theorem cutoff_conductivity (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v})
    (r : ℤ) (adj : Bool) (hκ : Blocks.IsStationarySkewField P (signedSkew r adj)
      (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r)) :
    shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) = effectiveDiffusivity P hP r ν := by
  let hK := Blocks.retainedShellSum_cutoff_isStationarySkewField hP r
  have he := retainedCutoff_shellEffectiveConductivity_eq hP r ν
  cases adj
  · exact he
  · exact (congrArg shellEffectiveConductivity (shellSkewCoeffLaw_neg_eq ν hK)).trans he

/-- At the admitted fields the stationary gradient uses the entering
shells. Its expected flux and energy are determined by the scalar
reference conductivity. -/
theorem stationary_membership (htest : fluxTestStmt) (hgrad : stationaryGradientsStmt)
    (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) {m r : ℤ}
    {κ : ShellSequence d → Vec d → Mat d} {G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}}
    (hfield : isFixedCutoffField γ m r κ G)
    (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
    (e : Vec d) (he : vecNormSq e = 1) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F)
    (hlim : Tendsto (shellMeanDefect (shellSkewCoeffLaw P ν hκ)) atTop (𝓝 0)) :
    let g (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
    let j (ω : ShellSequence d) := HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + κ ω 0) (g ω).toVec)
    let s := shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ)
    F ∈ lpMeas (HilbertVec d) ℝ G.1 2 P.toMeasure ∧
      Integrable j P.toMeasure ∧ (∫ ω, j ω ∂P.toMeasure) = s • HilbertVec.ofVec e ∧
        ν.1 * (∫ ω, ‖g ω‖ ^ 2 ∂P.toMeasure) = s := by
  intro g j s
  obtain ⟨hshift, hm⟩ := fixed_field_entering_shells hfield
  obtain ⟨F₀, _, hF₀m, hF₀, _⟩ := exists_shell_stationary_gradient hP G hshift hκ (hm 0) ν.1 ν.2 e
  have hrel := stationary_gradient_unique htest hP hκ ν e hF hF₀
  refine ⟨hrel.symm ▸ shellPotentialSpace_le_lpMeas G hshift hF₀m, ?_⟩
  have hj : j = shellSkewFlux ν κ g := funext fun ω => (flux_eq_matVecMul ν g ω).symm
  change Integrable j _ ∧ (∫ ω, j ω ∂P.toMeasure) = s • _ ∧ _
  rw [hj]
  by_cases hpure : ∃ adj, κ = signedSkew r adj
  · obtain ⟨adj, rfl⟩ := hpure
    have H := (hgrad d γ cstar P hP r ν adj).2 e
    have hFeq := H.2.2.1 F hF.1 (flux_solenoidal hP hκ ν e F hF)
    have hS : s = (effectiveDiffusivity P hP r ν : ℝ) := cutoff_conductivity hP ν r adj hκ
    rw [hS]
    dsimp only [g]
    rw [hFeq]
    exact ⟨H.2.2.2.2.1, H.2.2.2.2.2.1, by simpa only [he, mul_one] using H.2.2.2.2.2.2.2⟩
  · obtain ⟨hJ, hE⟩ := energy_from_flux htest hP hκ ν e F hF
    have hmean := shell_stationary_meanFlux_eq hP hκ ν.1 ν.2 e F hF hlim
    refine ⟨hJ, hmean, hE.trans ?_⟩
    change ⟪shellStationaryMeanFlux P ν κ e F, HilbertVec.ofVec e⟫_ℝ = s
    rw [hmean, real_inner_smul_left, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
    change s * vecNormSq e = s
    rw [he, mul_one]

end SpontaneousStochasticity.Deductions.Slopes
