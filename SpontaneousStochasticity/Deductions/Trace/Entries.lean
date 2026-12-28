module

public import SpontaneousStochasticity.Deductions.Trace.Uniform
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
import all SpontaneousStochasticity.BlockExpansion.Matrix.Entries
import SpontaneousStochasticity.BlockExpansion.Matrix.Products
import SpontaneousStochasticity.BlockExpansion.Matrix.Basis
import SpontaneousStochasticity.BlockExpansion.Matrix.Annealed
import SpontaneousStochasticity.Energy.Kernels
import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.LocalBlock.PairingLinear
import SpontaneousStochasticity.Pairing.Law

/-! # Second moments and means with a common affine multiplier -/

public section

namespace SpontaneousStochasticity.Deductions.Trace

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open BlockExpansion
open Interfaces.Dirmean Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open BlockExpansion.Matrix PairingScaling Grad Diffstat
open scoped InnerProductSpace

variable {m : ℤ} {ν : Set.Ioi (0 : ℝ)} {R B : ℝ} {χ : Vec d → ℝ}

/-- The weighted stationary pairing identity used in Proposition 5.3. -/
@[expose] def MixedAverage : Prop :=
  ∀ {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (m j : ℤ) (e e' : Vec d) (_he : vecNormSq e = 1) (_he' : vecNormSq e' = 1)
    {ψ : Vec d → ℝ} {C : ℝ} (_hC : 0 ≤ C) (_hψ : isDirichletCellBump j C ψ),
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ j)
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e'
    let He := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
    let f := fun ω => ν.1 * volumeAverage U
      (fun x => ψ x * vecDot (e + (shellRealization F ω x).toVec) (e' + (shellRealization H ω x).toVec))
    Integrable f P.toMeasure ∧
    (∫ ω, f ω ∂P.toMeasure) =
      (3 : ℝ) ^ (-(d : ℤ)) * vecDot e e' * ν.1 *
        ∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec e + He ω⟫_ℝ ∂P.toMeasure

private theorem signed_mean (mixed : MixedAverage) (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (hB : 0 ≤ B) (hχ : isDirichletCellBump m B χ) (i j : Fin d) :
    let s := effectiveDiffusivity P hP m ν
    let W := fun ω => weighted m ν s χ (gradient hP ν m false (basisVec i) ω)
      (gradient hP ν m true (basisVec j) ω)
    Integrable W P.toMeasure ∧
    (∫ ω, W ω ∂P.toMeasure) =
      scalarMatrix ((3 : ℝ)^(-(d : ℤ)) * (signedDerivative hP m ν / s.1)) i j := by
  intro s W
  let f := fun ω => ν.1 * volumeAverage (cube (0 : Vec d) m)
    (fun x => χ x * vecDot (gradient hP ν m false (basisVec i) ω x)
      (gradient hP ν m true (basisVec j) ω x))
  have he : W = fun ω => s.1⁻¹ * f ω := by
    funext ω
    unfold W f weighted
    ring
  obtain ⟨hi,hmean⟩ := mixed hP ν m m
    (basisVec i) (basisVec j) (vecNormSq_basisVec i) (vecNormSq_basisVec j) hB hχ
  have hd := ((Diffstat.effectiveDiffusivity_hasDerivAt_energy hP m ν
    (basisVec i) (vecNormSq_basisVec i)).1.hasDerivWithinAt (s := Set.Ioi 0)).derivWithin
    (uniqueDiffOn_Ioi _ _ ν.2)
  change (∫ ω, f ω ∂P.toMeasure) = _ at hmean
  rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul, hmean, ← hd, vecDot_basisVec_left, basisVec_apply,
    scalarMatrix, _root_.Matrix.smul_apply, smul_eq_mul, _root_.Matrix.one_apply]
  unfold signedDerivative viscosityProfile
  ring

open Interfaces.Common

/-- Proposition 5.3. Control each matrix entry using the affine oscillation
estimate and the weighted mixed pairing identity. -/
theorem entry_bounds (mixed : MixedAverage) (hf : cutoffFieldsStmt) (hl : localEstimatesStmt)
    (hb : belowCutoffStmt) (hg : mollifiedGradientStmt) (hp : pairingStmt)
    (hd : 2 ≤ d) (hc : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∀ B : ℝ, 0 < B → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ δ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (χ : Vec d → ℝ) (hχ : isDirichletCellBump (m+0) B χ),
      let s := effectiveDiffusivity P hP m ν
      let ρ := localPairingFourthMoment hP R m ν
      let M := LocalBlock.localBlock_cellMatrix m 0 ν s B χ hχ
      let t := (3 : ℝ) ^ (-(d : ℤ)) * (signedDerivative hP m ν / s.1)
      ρ < ∞ ∧
      (∀ y, ∃ K : ShellSequence d → ℝ, (∀ ω, 0 ≤ K ω) ∧ Moment P 16 C K ∧
        ∀ᵐ ω ∂P.toMeasure, ∀ (b : Bool) (p : Vec d) (u : H1Function (cube y (m+2))),
          isDirichletCellPotential _ (coeff ν m b ω) p u →
          ContinuousOn u.toFun (closure (cube y (m+1))) →
          holderPairNorm m (R * Real.sqrt γ) s (cube y (m+1)) u.toFun 0 ≤
            ENNReal.ofReal (K ω * vecNorm p)) ∧
      ∀ i j, eLpNorm (fun ω => M ω i j) 2 P.toMeasure ≤ ENNReal.ofReal (C * ρ.toReal) ∧
        |(∫ ω, M ω i j ∂P.toMeasure) - scalarMatrix t i j| ≤ C * Real.sqrt γ * ρ.toReal := by
  let : NeZero d := ⟨by omega⟩
  intro R hR B hB
  obtain ⟨ζ,hζ⟩ := Energy.exists_block_radial_kernel d
  obtain ⟨L,δ₁,hL,h₁,H₁⟩ := Trace.uniform hf hl hd hc (ζ := ζ) hζ R hR
  obtain ⟨D,δ₂,hD,h₂,H₂⟩ := comparison hf hl hb hg hd hc (ζ := ζ) hζ R hR
  obtain ⟨_,δ₃,_,h₃,hδ,hβ,H₃⟩ := hp d cstar hc hd R hR
  let C := max L (max (B*(L*L)) (B*(D*D)+B*(L*D)))
  refine ⟨C,min (min δ₁ δ₂) δ₃,lt_max_of_lt_left hL,by positivity,
    (min_le_right _ _).trans hδ,?_⟩
  intro γ hγ hsmall P hP ν m χ hχ s ρ M t
  rw [le_min_iff, le_min_iff] at hsmall
  have hR' : 0 ≤ R := by
    obtain ⟨_,_,_,_,_,h,_⟩ := hR
    exact zero_le_one.trans h
  have hβ₀ := mul_nonneg hR' (Real.sqrt_nonneg γ)
  have hβ' : R * Real.sqrt γ < 1 / 2 :=
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall.2) hR').trans hβ).trans_lt (by norm_num)
  obtain ⟨hX,_,hX',hρ,_⟩ := H₃ γ hγ hsmall.2 P hP m ν 0
  have hρ' : ρ < ∞ := hρ.trans_lt ENNReal.ofReal_lt_top
  have hx := score_bound hP hX hX' hρ'
  have hu := H₁ γ hγ hsmall.1.1 P hP ν m
  refine ⟨hρ',fun y => ?_,fun i j => ?_⟩
  · obtain ⟨K,hK,h⟩ := hu y
    refine ⟨K,hK.nn,?_,h.mono fun ω hω b p u hw => (hω b p u hw).bound⟩
    rw [Moment, ENNReal.ofReal_ofNat]
    exact (hK.enlarge (le_max_left _ _)).norm
  · obtain ⟨K,hK,h⟩ := hu 0
    have H := entries hγ hP ν hχ K h
    have hχ' : isDirichletCellBump m B χ := by simpa only [add_zero] using hχ
    have hm : Measurable M :=
      (LocalBlock.localBlock_cellMatrix_measurable m 0 ν s B χ hχ).mono
        (Shell.restrictionSigma_le_ambient _ _) le_rfl
    have hij : Measurable (fun ω => M ω i j) :=
      (measurable_pi_iff.mp (measurable_pi_iff.mp hm i) j)
    have h2 := local_second hB.le hK hx hij (by
      filter_upwards [H] with ω hω
      obtain ⟨u,v,_,_,hu',hv',he⟩ := hω.2 i j
      unfold M s
      rw [he]
      exact product_bound hP hβ₀ hβ' hB.le hχ' hω.1 (hK.nn ω) (hK.nn ω) hu' hv')
    have hBC : B*(L*L) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    refine ⟨h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBC
      ENNReal.toReal_nonneg)),?_⟩
    have hi := (memLp_iff.mpr (h2.trans_lt ENNReal.ofReal_lt_top)).integrable (by norm_num)
    obtain ⟨_,E,_,he,hp₁⟩ := H₂ γ hγ hsmall.1.2 P hP ν m false (basisVec i) (unit_basis i)
    obtain ⟨Y,F,hy,hf',hp₂⟩ := H₂ γ hγ hsmall.1.2 P hP ν m true (basisVec j) (unit_basis j)
    obtain ⟨hj,hw⟩ := signed_mean mixed hP ν hB.le hχ' i j
    unfold t
    rw [← hw]
    have hDC : B*(D*D)+B*(L*D) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    refine (mean_estimate hB.le hK hx hy he hf' hi hj ?_).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC (Real.sqrt_nonneg _))
        ENNReal.toReal_nonneg)
    filter_upwards [H,hp₁,hp₂] with ω hω h₁' h₂'
    obtain ⟨u,v,hu₀,hv₀,hu',_,heq⟩ := hω.2 i j
    obtain ⟨w,hw',_,hd₁⟩ := h₁'
    obtain ⟨z,hz',hz,hd₂⟩ := h₂'
    unfold M s
    rw [heq, weighted_difference hχ' _ _ w z u v hw' hz']
    exact (abs_add_le _ _).trans (add_le_add
      (product_bound hP hβ₀ hβ' hB.le hχ' hω.1 (he.nn ω) (hy.nn ω) (hd₁ u hu₀) hz)
      (product_bound hP hβ₀ hβ' hB.le hχ' hω.1 (hK.nn ω) (hf'.nn ω) hu' (hd₂ v hv₀)))

end SpontaneousStochasticity.Deductions.Trace
