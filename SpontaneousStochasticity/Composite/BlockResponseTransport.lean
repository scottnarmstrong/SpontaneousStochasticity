module

public import SpontaneousStochasticity.Composite.BlockClass
public import SpontaneousStochasticity.Grad.SkewCoefficientLaw
public import Homogenization.Book.Ch04.CoeffFamily
public import SpontaneousStochasticity.Composite.BlockTileSensitivity
public import SpontaneousStochasticity.Blocks.FieldSymmetry
public import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Blocks.SignedAgreement
import Algsuperdiff.Section3.Provider.Multiscale.JCarrierRescale

/-! # The real-space neutral coefficient and its unit-cube response -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section3.Provider.BadEvents Homogenization Homogenization.Book MeasureTheory
open SpontaneousStochasticity.Grad SpontaneousStochasticity.Blocks

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The compatible triadic family of the retained neutral coefficient. -/
@[expose] noncomputable def composite_neutralBlockFamily (ν : {v : ℝ // 0 < v})
    (m h h₀ : ℤ) (j : ShellSequence d) : Ch02.TriadicCoeffFamily d :=
  let k := retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ j
  Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField (skewRegCoeff ν.1 k)
    (skewRegCoeff_locallyUniformlyElliptic ν.1 ν.2 k
      (retainedShellSum_skew (m + h) (Finset.Ioc m (m + h₀)) ∅ j))

private theorem composite_neutralBlockFamily_apply (ν : {v : ℝ // 0 < v})
    (m h h₀ : ℤ) (j : ShellSequence d) (Q : TriadicCube d) (x : Vec d) :
    ((composite_neutralBlockFamily ν m h h₀ j).coeffOn Q).toCoeffField x =
      ν.1 • (1 : Mat d) + retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ j x := by
  simp only [composite_neutralBlockFamily, Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField,
    Ch04.coeffOnOfAEEllipticOn_toCoeffField]
  rfl

private theorem neutral_dilate_family_ae_eq (Q : TriadicCube d) (ν : {v : ℝ // 0 < v})
    (m h h₀ : ℤ) (j : ShellSequence d) :
    let F := composite_neutralBlockFamily ν m h h₀
      (ShellField.translateSequence (triadicCubeShift Q) j)
    ((Ch02.TriadicCoeffFamily.dilate (-Q.scale) F).coeffOn (originCube d 0)).toCoeffField
        =ᵐ[volumeMeasureOn (openCubeSet (originCube d 0))]
      (fun y : Vec d => ν.1 • (1 : Mat d) +
        retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ j
          (((3 : ℝ) ^ Q.scale) • y + triadicCubeShift Q)) := by
  intro F
  have hdil := (Ch02.TriadicCoeffFamily.isDilation_dilate (-Q.scale) F (originCube d Q.scale)).coeff_ae_eq
  rw [dilateCube_neg_originCube Q.scale] at hdil
  refine hdil.trans ?_
  apply Filter.Eventually.of_forall
  intro y
  have hy : Ch02.undilateVec (-Q.scale) y = ((3 : ℝ) ^ Q.scale) • y := by
    simp [Ch02.undilateVec, Ch02.triadicDilationFactor]
  rw [Ch02.dilateCoeffField, hy]
  dsimp only [F]
  rw [composite_neutralBlockFamily_apply, retainedShellSum_translate]

private theorem neutral_response_translate (Q : TriadicCube d) (ν : {v : ℝ // 0 < v})
    (m h h₀ : ℤ) (j : ShellSequence d) (p q : Vec d) :
    let F := composite_neutralBlockFamily ν m h h₀ j
    let Ft := composite_neutralBlockFamily ν m h h₀
      (ShellField.translateSequence (triadicCubeShift Q) j)
    Ch02.responseJ (Ch02.cubeDomain Q) (F.coeffOn Q) p q =
      Ch02.responseJ (Ch02.cubeDomain (originCube d Q.scale)) (Ft.coeffOn (originCube d Q.scale)) p q := by
  intro F Ft
  rw [Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ,
    Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ]
  change ResponseJ (openCubeSet Q) p q _ = ResponseJ (openCubeSet (originCube d Q.scale)) p q _
  rw [openCubeSet_eq_translateSet_originCube_of_triadicCube Q, ResponseJ_translateSet_eq_translateCoeffField]
  congr 1
  funext x
  change (F.coeffOn Q).toCoeffField (x + triadicCubeShift Q) =
    (Ft.coeffOn (originCube d Q.scale)).toCoeffField x
  dsimp only [F, Ft]
  rw [composite_neutralBlockFamily_apply, composite_neutralBlockFamily_apply, retainedShellSum_translate]

/-- The neutral coefficient's scalar response on each physical cube equals
the response of its rescaled perturbation on the unit cube. -/
theorem composite_neutralBlock_response_unitCube {d : ℕ} {gamma : ℝ}
    (M : ABKModel d) (hg : 0 < gamma) (Q : TriadicCube d) (m h h₀ : ℤ)
    (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h) (j : OmegaReg d gamma) (p q : Vec d) :
    let ω := Gauge.cutoffSampleOfOmegaReg hg j
    let a := unitRescaledCutoffCoeff M Q m ω
    let k := incrementUnitCube₂ Q (m + h₀) (m + h) ω
    let F := composite_neutralBlockFamily ⟨M.nu, M.nu_pos⟩ m h h₀ j.1
    Ch02.responseJ (Ch02.cubeDomain Q) (F.coeffOn Q) p q =
      Ch02.responseJ (Ch02.cubeDomain (originCube d 0))
        (perturbCoeffOn (Ch02.cubeDomain (originCube d 0)) a k.toLInfSkewMatrixFieldOn 1) p q := by
  intro ω a k F
  let ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  let Ft := composite_neutralBlockFamily ν m h h₀
    (ShellField.translateSequence (triadicCubeShift Q) j.1)
  let A := (Ch02.TriadicCoeffFamily.dilate (-Q.scale) Ft).coeffOn (originCube d 0)
  rw [neutral_response_translate Q ν m h h₀ j.1 p q,
    ← Algsuperdiff.Section3.Provider.Multiscale.responseJ_originCube_dilate]
  apply Ch02.responseJ_eq_ofAEEq
  have hA := neutral_dilate_family_ae_eq Q ν m h h₀ j.1
  have hk := composite_neutralBlock_unitCube_eq M hg Q m h h₀ hh j
  filter_upwards [hA, hk] with y hAy hky
  change A.toCoeffField y = _
  rw [hAy, hky, neutralBlockCoefficient_eq_retained hg M.nu m h h₀ hh₀ hh]

/-- Reversing all shells turns the neutral coefficient into its transpose
on the common regularity event. -/
theorem composite_neutralBlock_adjoint {d : ℕ} {gamma : ℝ} (hg : 0 < gamma)
    (Q : TriadicCube d) (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ)
    (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h) (j : OmegaReg d gamma) :
    let F := composite_neutralBlockFamily ν m h h₀
    Ch02.CoeffOn.AEEq ((F (Gauge.negateOmegaReg j).1).coeffOn Q)
      ((F j.1).coeffOn Q).transpose := by
  intro F
  let j' := Gauge.negateOmegaReg j
  let ω := Gauge.cutoffSampleOfOmegaReg hg j
  have he : Gauge.cutoffSampleOfOmegaReg hg j' = Cutoff.negateCutoffSample ω := Subtype.ext rfl
  have hinc (x : Vec d) :
      Cutoff.finiteShellIncrement j'.1 (m + h₀) (m + h) x =
        -Cutoff.finiteShellIncrement j.1 (m + h₀) (m + h) x := by
    simp only [j', Gauge.negateOmegaReg, Cutoff.finiteShellIncrement_apply, Cutoff.shellReg, ShellField.forgetShell_apply,
      ShellField.negateSequence_apply, ShellField.negate_apply, Finset.sum_neg_distrib]
  apply Filter.Eventually.of_forall
  intro x
  rw [Ch02.CoeffOn.transpose_apply]
  dsimp only [F]
  rw [composite_neutralBlockFamily_apply, composite_neutralBlockFamily_apply,
    ← neutralBlockCoefficient_eq_retained hg ν.1 m h h₀ hh₀ hh j',
    ← neutralBlockCoefficient_eq_retained hg ν.1 m h h₀ hh₀ hh j]
  rw [neutralBlockCoefficient, neutralBlockCoefficient, he, hinc]
  have hcut := congrArg (fun a : RegCoeffField d => a x)
    (Cutoff.coefficientCutoff_negateCutoffSample_eq_adjoint ν.1 m ω)
  rw [adjointReg_apply] at hcut
  rw [hcut]
  unfold matTranspose
  rw [Matrix.transpose_add]
  congr 1
  apply Matrix.ext
  intro i k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Cutoff.finiteShellIncrement_apply,
    Cutoff.shellReg, ShellField.forgetShell_apply, Matrix.sum_apply]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ => (congrFun (congrFun ((j.1 n).skew x) i) k).symm

end SpontaneousStochasticity.Composite
