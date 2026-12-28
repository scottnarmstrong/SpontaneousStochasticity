module

public import SpontaneousStochasticity.Fixed.Depth
public import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Fixed.DefectMeasurability
import SpontaneousStochasticity.Defect.CubeCarrier
import SpontaneousStochasticity.CoarseObservables.Annealed
import SpontaneousStochasticity.CoarseObservables.MatrixContinuity
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport

/-! # The finite-range coefficient on the cubes used in affine descent -/

public section

namespace SpontaneousStochasticity.Fixed

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad
open scoped Matrix.Norms.Elementwise

/-- On each bounded translated cube a continuous skew perturbation of a
positive scalar matrix has ellipticity lower bound equal to its viscosity. -/
theorem exists_fixed_skew_elliptic_on_openCube {d : ℕ} (ν : {v : ℝ // 0 < v})
    (κ : Vec d → Mat d) (hκ : Continuous κ) (hskew : ∀ x, matTranspose (κ x) = -κ x)
    (z : Vec d) (j : ℤ) :
    ∃ L : ℝ, ν.1 ≤ L ∧ IsEllipticFieldOn ν.1 L (openCube z ((3 : ℝ) ^ j))
      (fun x => ν.1 • (1 : Mat d) + κ x) := by
  let Q := originCube d j
  let U := openCube z ((3 : ℝ) ^ j)
  let a : CoeffField d := fun x => ν.1 • (1 : Mat d) + κ x
  have hU : U = translateSet z (openCubeSet Q) :=
    ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube z j
  have hc : Continuous (fun x => κ (x + z)) := hκ.comp (continuous_id.add continuous_const)
  obtain ⟨K, hK⟩ :=
    (CoarseObservables.cutoff_isCompact_closure_openCubeSet Q).exists_bound_of_continuousOn hc.continuousOn
  let L : ℝ := ((d : ℝ) * (d : ℝ) * (ν.1 + K) ^ 2 + ν.1 ^ 2) / ν.1
  refine ⟨L, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ ν.2).2
    rw [← pow_two]
    exact le_add_of_nonneg_left (show 0 ≤ (d : ℝ) * (d : ℝ) * (ν.1 + K) ^ 2 by positivity)
  · classical
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k => ?_
    have ha : Continuous a := continuous_const.add hκ
    have hm : Measurable (fun x => a x i k) :=
      ((continuous_apply k).comp ((continuous_apply i).comp ha)).measurable
    have hmu : MeasurableSet U := by
      rw [hU]
      convert (measurableSet_openCubeSet Q).preimage (measurable_id.sub_const z) using 1
      ext x
      exact mem_translateSet_iff_sub_mem
    exact hm.ite hmu measurable_const
  · intro x hx
    change x ∈ U at hx
    have hx' : x - z ∈ openCubeSet Q := by
      rwa [hU, mem_translateSet_iff_sub_mem] at hx
    have hk : ‖κ x‖ ≤ K := by
      simpa only [sub_add_cancel] using hK (x - z) (subset_closure hx')
    exact CoarseObservables.cutoff_ellipticMatrix ν.1 ν.2 K (κ x) (hskew x) hk

/-- The order-two error in physical affine descent agrees exactly with
the sample observable used in the fixed-range defect theorem. -/
theorem fixed_physical_defect_eq {d : ℕ} [NeZero d] {P : ProbabilityMeasure (ShellSequence d)}
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (ω : ShellSequence d) (z : Vec d) (j : ℤ) (s : ℝ)
    {l L : ℝ} (hl : 0 < l) (hL : l ≤ L)
    (ha : IsEllipticFieldOn l L (openCube z ((3 : ℝ) ^ j))
      (fun x => ν.1 • (1 : Mat d) + κ ω x)) :
    Affine.openCubeAffineDefect hl hL ha s =
      HomogenizationErrorOnCube (originCube d j) (1 / 32) .infinity (.finite 2)
        (Defect.finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω)) (scalarMatrix s) := by
  apply fixed_defect_eq_of_agree_on_root
  intro R hR
  let Q := originCube d j
  let A := Affine.centeredAffineCoeffFamily hl hL ha
  let B := Defect.finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω)
  filter_upwards [A.restrictsTo_of_subset hR, ae_restrict_mem (measurableSet_openCubeSet R)]
    with x hAx hx
  calc
    (A.coeffOn R).toCoeffField x = (A.coeffOn Q).toCoeffField x := hAx
    _ = ν.1 • (1 : Mat d) + κ ω (x + z) :=
      Affine.centered_affine_coeff_apply hl hL ha (hR hx)
    _ = (B.coeffOn R).toCoeffField x :=
      ((Defect.finiteCutoff_shifted_openCube_carrier hκ ν j z ω).2 R x).symm

end SpontaneousStochasticity.Fixed
