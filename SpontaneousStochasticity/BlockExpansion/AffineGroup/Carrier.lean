module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
public import SpontaneousStochasticity.Affine.OpenCubeApproximation
public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingResponse
import SpontaneousStochasticity.Fixed.PhysicalCarrier
import SpontaneousStochasticity.Fixed.DefectMeasurability
import all SpontaneousStochasticity.Fixed.DirichletObservables
import SpontaneousStochasticity.Blocksetup.CutoffEllipticity

/-! # The translated cutoff and affine Dirichlet solutions -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.AffineGroup

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing
open Interfaces.Dirmean Interfaces.Blocksetup Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Homogenization.Book.Ch03.ABK26

noncomputable abbrev defect [NeZero d] (ν : Set.Ioi (0 : ℝ)) (m j : ℤ) (z : Vec d) (b : Bool)
    (s : ℝ) (ω : ShellSequence d) :=
  HomogenizationErrorOnCube (originCube d j) (1/32) .infinity (.finite 2)
    (centeredFamily ν m z b ω) (scalarMatrix s)

theorem signedContinuous (m : ℤ) (b : Bool) (ω : ShellSequence d) :
    Continuous (signedSkew m b ω) := by
  cases b
  · exact (Blocks.retainedShellSum m ∅ ∅ ω).continuous
  · exact (Blocks.retainedShellSum m ∅ ∅ ω).continuous.neg

theorem signedTranspose (m : ℤ) (b : Bool) (ω : ShellSequence d) (x : Vec d) :
    (signedSkew m b ω x).transpose = -signedSkew m b ω x := by
  cases b <;> simp [signedSkew, Blocks.retainedShellSum_skew]

theorem symmetric (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (b : Bool) (ω : ShellSequence d) (x : Vec d) :
    symmPart (coeff ν m b ω x) = ν.val • (1 : Mat d) :=
  Fixed.fixed_symmPart_viscous_skew _ _ (signedTranspose m b ω x)

theorem centered_apply (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (z : Vec d) (b : Bool)
    (ω : ShellSequence d) (Q : TriadicCube d) (x : Vec d) :
    ((centeredFamily ν m z b ω).coeffOn Q).toCoeffField x = coeff ν m b ω (x + z) := by
  cases b
  · exact Blocksetup.block_centeredCoeff_apply _ _ _ _ _ _
  · change ν.val • (1 : Mat d) + (Blocks.retainedShellSum m ∅ ∅ ω (x + z)).transpose =
      ν.val • (1 : Mat d) + -Blocks.retainedShellSum m ∅ ∅ ω (x + z)
    rw [Blocks.retainedShellSum_skew]

theorem root_defect [NeZero d] (Q : TriadicCube d) (a : TriadicCoeffFamily d) (s : ℝ) :
    HomogenizationErrorOnCube Q (1/32) .infinity (.finite 2)
      (rootPointwiseCoeffFamily Q (a.coeffOn Q)) (scalarMatrix s) =
      HomogenizationErrorOnCube Q (1/32) .infinity (.finite 2) a (scalarMatrix s) := by
  let b := rootPointwiseCoeffFamily Q (a.coeffOn Q)
  apply Fixed.fixed_defect_eq_of_agree_on_root
  intro R hR
  have he : (b.coeffOn Q).toCoeffField =ᵐ[volume.restrict (openCubeSet R)]
      (a.coeffOn Q).toCoeffField :=
    (show (b.coeffOn Q).toCoeffField =ᵐ[volume.restrict (openCubeSet Q)] _ from
      rootPointwiseCoeffFamily_root_aeeq Q (a.coeffOn Q)).filter_mono
        (ae_mono (Measure.restrict_mono_set _ hR))
  exact (b.restrictsTo_of_subset hR).trans (he.trans (a.restrictsTo_of_subset hR).symm)

theorem physical_defect [NeZero d] (ν : Set.Ioi (0 : ℝ)) (m j : ℤ) (z : Vec d) (b : Bool)
    (s : ℝ) (ω : ShellSequence d) {L : ℝ} (hL : ν.val ≤ L)
    (ha : IsEllipticFieldOn ν.val L (cube z j) (coeff ν m b ω)) :
    Affine.openCubeAffineDefect ν.2 hL ha s = defect ν m j z b s ω := by
  apply Fixed.fixed_defect_eq_of_agree_on_root
  intro R hR
  let a := Affine.centeredAffineCoeffFamily ν.2 hL ha
  filter_upwards [a.restrictsTo_of_subset hR, ae_restrict_mem (measurableSet_openCubeSet R)]
    with x hax hx
  exact hax.trans ((Affine.centered_affine_coeff_apply ν.2 hL ha (hR hx)).trans
    (centered_apply ν m z b ω R x).symm)

/-- The affine correction on a translated cell is bounded by the local
defect times one plus the defect, for every slope and either sign. -/
theorem corrector (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Set.Ioi (0 : ℝ)) (m j : ℤ) (z : Vec d) (b : Bool)
      (s : ℝ), 0 < s → ∀ (ω : ShellSequence d) (p : Vec d),
      let D := defect ν m j z b s ω
      0 ≤ D ∧ ∃ u : H1Function (cube z j), isDirichletCellPotential _ (coeff ν m b ω) p u ∧
        ((3 : ℝ) ^ j)⁻¹ * normalizedL2On (cube z j) (fun x => u.toFun x - vecDot p x) ≤
          C * vecNorm p * D * (1 + D) := by
  obtain ⟨C, hC, h⟩ := Affine.exists_openCube_affine_corrector_decay d
  refine ⟨C, hC, ?_⟩
  intro ν m j z b s hs ω p D
  obtain ⟨L, hL, ha⟩ := Fixed.exists_fixed_skew_elliptic_on_openCube ν _
    (signedContinuous m b ω) (signedTranspose m b ω) z j
  change IsEllipticFieldOn ν.val L (cube z j) (coeff ν m b ω) at ha
  obtain ⟨l, u, hl, hg, ht, hw, _⟩ := Affine.affine_dirichlet_value_has_lift ν.2 ha p
  have he := physical_defect ν m j z b s ω hL ha
  refine ⟨(Affine.openCube_affine_defect_nonneg ν.2 hL ha hs).trans_eq he, u,
    ⟨⟨l, hl, hg, ht⟩, hw⟩, ?_⟩
  have hh := (h z j _ _ s ν.2 hs ν.2 hL ha (fun x _ => symmetric ν m b ω x)
    u l p hg hw ht).2
  rw [← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)] at hh
  simp only [hl] at hh
  rw [he] at hh
  exact hh

end SpontaneousStochasticity.BlockExpansion.AffineGroup
