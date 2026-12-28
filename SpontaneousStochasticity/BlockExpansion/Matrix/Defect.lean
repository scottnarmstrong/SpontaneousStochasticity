module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingResponse
import SpontaneousStochasticity.BlockExpansion.Matrix.Basis
import SpontaneousStochasticity.BlockExpansion.Matrix.Control
import SpontaneousStochasticity.Fixed.PhysicalCarrier
import SpontaneousStochasticity.Fixed.DefectMeasurability
import SpontaneousStochasticity.Affine.OpenCubeApproximation
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import Algsuperdiff.Section4.Provider.Regularity.RootAssemblyChain

/-! # The common defect for the affine and radial comparisons -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Matrix

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open Interfaces.Dirmean Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Homogenization.Book.Ch03.ABK26

variable [NeZero d]

noncomputable abbrev err (ν s : Set.Ioi (0 : ℝ)) (m j : ℤ)
    (b : Bool) (ω : ShellSequence d) :=
  HomogenizationErrorOnCube (originCube d j) (1/32) .infinity (.finite 2)
    (centeredFamily ν m 0 b ω) (scalarMatrix s.1)

omit [NeZero d] in
theorem family_apply (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (b : Bool) (ω : ShellSequence d)
    (Q : TriadicCube d) (x : Vec d) :
    ((centeredFamily ν m 0 b ω).coeffOn Q).toCoeffField x = coeff ν m b ω x := by
  cases b
  · change ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω (x + 0) = _
    rw [add_zero]
    rfl
  · change ν.1 • (1 : Mat d) + (Blocks.retainedShellSum m ∅ ∅ ω (x + 0)).transpose = _
    rw [add_zero, Blocks.retainedShellSum_skew]
    rfl

theorem root_error (Q : TriadicCube d) (a : TriadicCoeffFamily d) (s : ℝ) :
    HomogenizationErrorOnCube Q (1/32) .infinity (.finite 2)
      (rootPointwiseCoeffFamily Q (a.coeffOn Q)) (scalarMatrix s) =
    HomogenizationErrorOnCube Q (1/32) .infinity (.finite 2) a (scalarMatrix s) := by
  apply Fixed.fixed_defect_eq_of_agree_on_root
  intro R hR
  let A := rootPointwiseCoeffFamily Q (a.coeffOn Q)
  have he : ∀ᵐ x ∂volume.restrict (openCubeSet Q),
      (A.coeffOn Q).toCoeffField x = (a.coeffOn Q).toCoeffField x :=
    rootPointwiseCoeffFamily_root_aeeq Q (a.coeffOn Q)
  filter_upwards [A.restrictsTo_of_subset hR, a.restrictsTo_of_subset hR,
    ae_restrict_of_ae_restrict_of_subset hR he] with x hx hy hz
  exact hx.trans (hz.trans hy.symm)

omit [NeZero d] in
theorem coeff_symm (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (b : Bool) (ω : ShellSequence d) (x : Vec d) :
    symmPart (coeff ν m b ω x) = ν.1 • (1 : Mat d) :=
  Resolvent.killed_viscous_symmPart (signed_skew m b ω x) ν

/-- The affine-trace error is quadratic at worst in the defect of the physical cube. -/
theorem affine_error (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν s : Set.Ioi (0 : ℝ)) (m : ℤ)
      (b : Bool) (ω : ShellSequence d) (e : Vec d), vecNorm e = 1 →
      ∀ u : H1Function (cube (0 : Vec d) (m+2)),
      isDirichletCellPotential _ (coeff ν m b ω) e u →
      let E := |err ν s m (m+2) b ω|
      ENNReal.ofReal ((3 : ℝ) ^ (-m)) * spatialL2 (cube (0 : Vec d) (m+2))
        (fun x => u.toFun x - vecDot e x) ≤ ENNReal.ofReal (C * E * (1+E)) := by
  obtain ⟨C,hC,h⟩ := Affine.exists_openCube_affine_corrector_decay d
  refine ⟨9*C, by positivity, ?_⟩
  intro ν s m b ω e he u hu E
  let j := m+2
  have hc : Continuous (signedSkew m b ω) := by
    cases b
    · exact (Blocks.retainedShellSum m ∅ ∅ ω).continuous
    · exact (Blocks.retainedShellSum m ∅ ∅ ω).continuous.neg
  obtain ⟨L,hL,ha⟩ := Fixed.exists_fixed_skew_elliptic_on_openCube ν _ hc (signed_skew m b ω) 0 j
  have heq : Affine.openCubeAffineDefect ν.2 hL ha s = err ν s m j b ω := by
    apply Fixed.fixed_defect_eq_of_agree_on_root
    intro R hR
    let A := Affine.centeredAffineCoeffFamily ν.2 hL ha
    filter_upwards [A.restrictsTo_of_subset hR, ae_restrict_mem (measurableSet_openCubeSet R)]
      with x hx hy
    refine hx.trans ((Affine.centered_affine_coeff_apply ν.2 hL ha (hR hy)).trans ?_)
    rw [family_apply, add_zero]
    rfl
  obtain ⟨⟨l,hl,hg,ht⟩,hw⟩ := hu
  have hh := (h 0 j (fun x => ν.1 • (1 : Mat d) + signedSkew m b ω x) ν s ν.2 s.2 ν.2 hL ha
    (fun x _ => coeff_symm ν m b ω x) u l e hg hw ht).2
  have hp := Affine.openCube_affine_defect_nonneg ν.2 hL ha s.2
  have he' : Real.sqrt (vecNormSq e) = 1 := by rw [← vecNorm_sq_eq_vecNormSq, he, one_pow, Real.sqrt_one]
  have hE : E = Affine.openCubeAffineDefect ν.2 hL ha s := by
    rw [heq]
    exact abs_of_nonneg (heq ▸ hp)
  rw [he', mul_one, ← hE] at hh
  have hm : MemLp (fun x => u.toFun x - vecDot e x) 2 (volume.restrict (cube (0 : Vec d) j)) := by
    simpa only [H1Function.sub_toFun, hl] using (u-l).memL2
  obtain ⟨h0,hf⟩ := cube_volume (0 : Vec d) j
  change _ * eLpNorm _ 2 (normalizedVolumeMeasureOn _) ≤ _
  rw [Algsuperdiff.Section4.Provider.Regularity.eLpNormTwo_eq_ofReal_normalizedL2On h0 hf hm,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [hl] at hh
  have hscale : (3 : ℝ) ^ (-m) = 9 * ((3 : ℝ) ^ j)⁻¹ := by
    rw [zpow_neg, show j = m+2 from rfl, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
    ring
  rw [hscale, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 9)).trans_eq (by ring)

end SpontaneousStochasticity.BlockExpansion.Matrix
