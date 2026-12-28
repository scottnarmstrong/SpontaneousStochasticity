module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Deductions.Mixed.SignReversal
import SpontaneousStochasticity.BlockExpansion.Stationary.Flux
import SpontaneousStochasticity.Dirmean.StationaryAverage
import SpontaneousStochasticity.Dirmean.BumpAverage
import SpontaneousStochasticity.Dirmean.PatchTest
import Mathlib.MeasureTheory.Function.Holder

/-! # Polarization of the stationary viscosity derivative and its cell average -/

public section

namespace SpontaneousStochasticity.Deductions.Mixed

open Homogenization MeasureTheory Grad Diffstat BlockExpansion
open Algsuperdiff.Frozen.Assumptions
open Interfaces.Dirmean
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The diagonal viscosity derivative and both energy formulas of Proposition 2.3. -/
@[expose] def DiagonalDerivative : Prop :=
  ∀ {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (m : ℤ) (ν : {v : ℝ // 0 < v}) (e : Vec d)
    (_he : vecNormSq e = 1),
    let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
    HasDerivAt S (∫ w, ⟪HilbertVec.ofVec e + F w, HilbertVec.ofVec e + H w⟫_ℝ ∂P.toMeasure) ν.1 ∧
      ν.1 * (∫ w, ‖HilbertVec.ofVec e + F w‖ ^ 2 ∂P.toMeasure) =
        (effectiveDiffusivity P hP m ν : ℝ) ∧
      ν.1 * (∫ w, ‖HilbertVec.ofVec e + H w‖ ^ 2 ∂P.toMeasure) =
        (effectiveDiffusivity P hP m ν : ℝ)

/-- Reversing all shells carries each correction to the correction of the opposite sign. -/
theorem correction_negate (hstat : stationaryGradientsStmt) (hP : ShellLaw d γ cstar P)
    (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (adj : Bool) (e : Vec d) :
    (⇑(correction hP ν m (!adj) e) : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      (correction hP ν m adj e) ∘ ShellField.negateSequence := by
  let T := ShellField.negateSequence (d := d)
  let hT := Shell.measurePreserving_negate hP
  let F := correction hP ν m adj e
  let H := Lp.compMeasurePreserving T hT F
  have hF : IsShellStationaryGradient P (fun ω => coeff ν m adj ω 0) e F :=
    ((hstat d γ cstar P hP m ν adj).2 e).1
  have hG := stationaryGradient_comp_negateSequence hP _ e F hF
  change IsShellStationaryGradient P ((fun ω => coeff ν m adj ω 0) ∘ T) e H at hG
  have hcoeff : (fun ω => coeff ν m adj ω 0) ∘ T = fun ω => coeff ν m (!adj) ω 0 := by
    funext ω
    cases adj <;> simp only [Function.comp_apply, T, coeff, signedSkew, Bool.not_false,
      Bool.not_true, ite_true, ite_false, Bool.false_eq_true, retainedShellSum_negateSequence, neg_neg]
  rw [hcoeff] at hG
  have hκ : Blocks.IsStationarySkewField P (signedSkew m (!adj))
      (Real.sqrt (d : ℝ) * (3 : ℝ) ^ m) := by
    cases adj
    · exact stationarySkewField_neg (Blocks.retainedShellSum_cutoff_isStationarySkewField hP m)
    · exact Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
  have hsol := BlockExpansion.Stationary.solenoidal_of_stationary hP hκ hG
  have hu := ((hstat d γ cstar P hP m ν (!adj)).2 e).2.2.1 H hG.1 hsol
  rw [← hu]
  exact Lp.coeFn_compMeasurePreserving F hT

private noncomputable def full (hP : ShellLaw d γ cstar P) (m : ℤ) (ν : Set.Ioi (0 : ℝ))
    (adj : Bool) (e : Vec d) : ShellGradientL2 P :=
  stationaryFullGradient P e (correction hP ν m adj e)

private theorem full_inner_integral (hP : ShellLaw d γ cstar P)
    (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (p q : Vec d) :
    ⟪full hP m ν false p, full hP m ν true q⟫_ℝ =
      ∫ ω, ⟪HilbertVec.ofVec p + correction hP ν m false p ω,
        HilbertVec.ofVec q + correction hP ν m true q ω⟫_ℝ ∂P.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_stationaryFullGradient_apply p (correction hP ν m false p),
    ae_stationaryFullGradient_apply q (correction hP ν m true q)] with ω hp hq
  exact congrArg₂ (inner ℝ) hp hq

private theorem mixed_symm (hstat : stationaryGradientsStmt) (hP : ShellLaw d γ cstar P)
    (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (p q : Vec d) :
    ⟪full hP m ν false p, full hP m ν true q⟫_ℝ =
      ⟪full hP m ν false q, full hP m ν true p⟫_ℝ := by
  rw [full_inner_integral, full_inner_integral]
  let T := ShellField.negateSequence (d := d)
  let hT := Shell.measurePreserving_negate hP
  let f (ω : ShellSequence d) := ⟪HilbertVec.ofVec q + correction hP ν m false q ω,
    HilbertVec.ofVec p + correction hP ν m true p ω⟫_ℝ
  have hf : StronglyMeasurable f :=
    (stronglyMeasurable_const.add (Lp.stronglyMeasurable _)).inner
      (stronglyMeasurable_const.add (Lp.stronglyMeasurable _))
  have he : (∫ ω, f (T ω) ∂P.toMeasure) = ∫ ω, f ω ∂P.toMeasure :=
    (integral_map hT.measurable.aemeasurable
      (hT.map_eq.symm ▸ hf.aestronglyMeasurable)).symm.trans
        (congrArg (fun μ => ∫ ω, f ω ∂μ) hT.map_eq)
  change _ = ∫ ω, f ω ∂P.toMeasure
  rw [← he]
  apply integral_congr_ae
  filter_upwards [correction_negate hstat hP m ν true p,
    correction_negate hstat hP m ν false q] with ω hp hq
  change correction hP ν m false p ω = correction hP ν m true p (T ω) at hp
  change correction hP ν m true q ω = correction hP ν m false q (T ω) at hq
  dsimp only [f]
  rw [hp, hq, real_inner_comm]

private theorem mixed_diagonal (hstat : stationaryGradientsStmt) (hdiag : DiagonalDerivative)
    (hP : ShellLaw d γ cstar P) (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (p : Vec d) :
    let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
    ⟪full hP m ν false p, full hP m ν true p⟫_ℝ = deriv S ν.1 * vecNormSq p := by
  intro S
  have hlin (adj : Bool) : IsLinearMap ℝ (full hP m ν adj) :=
    (hstat d γ cstar P hP m ν adj).1
  by_cases hp : p = 0
  · rw [hp, (hlin false).map_zero, inner_zero_left, vecNormSq, vecDot_zero_left, mul_zero]
  have hpos : 0 < vecNormSq p := lt_of_le_of_ne (vecNormSq_nonneg p)
    (Ne.symm (fun h => hp (vecNormSq_eq_zero h)))
  let r := Real.sqrt (vecNormSq p)
  have hr : r ^ 2 = vecNormSq p := Real.sq_sqrt hpos.le
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  let e := r⁻¹ • p
  have he : vecNormSq e = 1 := by
    rw [show e = r⁻¹ • p from rfl, vecNormSq_smul, inv_pow, ← hr]
    exact inv_mul_cancel₀ (pow_ne_zero _ hr0)
  have hpe : r • e = p := by rw [show e = r⁻¹ • p from rfl, smul_smul, mul_inv_cancel₀ hr0, one_smul]
  have hd := (hdiag hP m ν e he).1.deriv
  change deriv S ν.1 = ∫ ω, ⟪HilbertVec.ofVec e + correction hP ν m false e ω,
    HilbertVec.ofVec e + correction hP ν m true e ω⟫_ℝ ∂P.toMeasure at hd
  rw [← full_inner_integral] at hd
  calc
    _ = ⟪full hP m ν false (r • e), full hP m ν true (r • e)⟫_ℝ := by rw [hpe]
    _ = r ^ 2 * deriv S ν.1 := by
      rw [(hlin false).2, (hlin true).2, real_inner_smul_left, real_inner_smul_right, ← hd]
      ring
    _ = _ := by rw [hr, mul_comm]

/-- Polarization gives the mixed stationary form at arbitrary slopes, with the
actual derivative of the effective diffusivity as its scalar coefficient. -/
theorem stationary_mixed_derivative (hstat : stationaryGradientsStmt) (hdiag : DiagonalDerivative)
    (hP : ShellLaw d γ cstar P) (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (p q : Vec d) :
    let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν p
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν q
    (∫ ω, ⟪HilbertVec.ofVec p + F ω, HilbertVec.ofVec q + H ω⟫_ℝ ∂P.toMeasure) =
      deriv S ν.1 * vecDot p q := by
  intro S hκ F H
  change (∫ ω, ⟪HilbertVec.ofVec p + correction hP ν m false p ω,
    HilbertVec.ofVec q + correction hP ν m true q ω⟫_ℝ ∂P.toMeasure) = _
  rw [← full_inner_integral]
  have hlin (adj : Bool) : IsLinearMap ℝ (full hP m ν adj) :=
    (hstat d γ cstar P hP m ν adj).1
  have hp := mixed_diagonal hstat hdiag hP m ν p
  have hq := mixed_diagonal hstat hdiag hP m ν q
  have hadd := mixed_diagonal hstat hdiag hP m ν (p + q)
  change ⟪full hP m ν false (p + q), full hP m ν true (p + q)⟫_ℝ =
    deriv S ν.1 * vecNormSq (p + q) at hadd
  rw [(hlin false).1, (hlin true).1, inner_add_left, inner_add_right, inner_add_right,
    mixed_symm hstat hP m ν q p, hp, hq] at hadd
  simp only [vecNormSq, vecDot_add_left, vecDot_add_right, vecDot_comm q p] at hadd
  linarith only [hadd]

/-- At one viscosity the stationary pairing between two unit slopes is
their dot product times the effective viscosity derivative. -/
theorem dirichlet_stationary_mixed_mean (hstat : stationaryGradientsStmt) (hdiag : DiagonalDerivative)
    (hP : ShellLaw d γ cstar P)
    (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (e e' : Vec d) (he : vecNormSq e = 1) (he' : vecNormSq e' = 1) :
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e'
    let He := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
    (∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec e' + H ω⟫_ℝ ∂P.toMeasure) =
      vecDot e e' * ∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec e + He ω⟫_ℝ ∂P.toMeasure := by
  intro hκ F H He
  rw [stationary_mixed_derivative hstat hdiag hP m ν e e',
    stationary_mixed_derivative hstat hdiag hP m ν e e]
  have heq : vecDot e e = vecDot e' e' := he.trans he'.symm
  rw [heq, show vecDot e' e' = 1 from he', mul_one, mul_comm]

/-- The stationary spatial pairing has the derivative mean of the source
formula, including the cell-weight average. -/
theorem dirichlet_stationary_pairing_average (hstat : stationaryGradientsStmt)
    (hdiag : DiagonalDerivative) (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (m j : ℤ) (e e' : Vec d) (he : vecNormSq e = 1) (he' : vecNormSq e' = 1)
    {ψ : Vec d → ℝ} {C : ℝ} (hC : 0 ≤ C) (hψ : isDirichletCellBump j C ψ) :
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
        ∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec e + He ω⟫_ℝ ∂P.toMeasure := by
  intro U hκ F H He f
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (Resolvent.killed_openCube_domain 0 ((3 : ℝ) ^ j)).isFiniteMeasure_restrict_volume
  let g (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  let h (ω : ShellSequence d) := HilbertVec.ofVec e' + H ω
  let t (ω : ShellSequence d) := ⟪g ω, h ω⟫_ℝ
  have hg : StronglyMeasurable g := stronglyMeasurable_const.add (Lp.stronglyMeasurable F)
  have hh : StronglyMeasurable h := stronglyMeasurable_const.add (Lp.stronglyMeasurable H)
  have ht : Integrable t P.toMeasure :=
    memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1
      ((memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F))
      ((memLp_const (HilbertVec.ofVec e')).add (Lp.memLp H)))
  have ht' : Measurable t := (hg.inner hh).measurable
  have heq : f = fun ω => ν.1 * volumeAverage U (fun x => ψ x * shellRealization t ω x) := by
    funext ω
    apply congrArg (fun h => ν.1 * volumeAverage U h)
    funext x
    congr 1
    rw [show shellRealization t ω x = ⟪shellRealization g ω x, shellRealization h ω x⟫_ℝ from rfl,
      HilbertVec.inner_def]
    rfl
  have ⟨hi, hI⟩ := Dirmean.dirichlet_stationary_weighted_average hP U ht' ht hψ.1.continuous.measurable
    (fun x => (Dirmean.dirichlet_bump_pointwise hC hψ x).1)
  have hmean := dirichlet_stationary_mixed_mean hstat hdiag hP m ν e e' he he'
  change (∫ ω, t ω ∂P.toMeasure) = _ at hmean
  rw [heq]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hI, hmean, Dirmean.dirichlet_cell_bump_average hψ]
  ring

end SpontaneousStochasticity.Deductions.Mixed
