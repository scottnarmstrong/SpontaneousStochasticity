module

public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import Homogenization.Book.Ch02.MultiscaleEllipticity
import SpontaneousStochasticity.Viscous.Data.Series
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.ContinuousCoeffResolvent
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeCoeffField

/-! # The cell coefficient for the anchored stream and its reversal -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence

private noncomputable def scalarSkewCoeffOn {d : ℕ} (U : Domain d)
    {ν : ℝ} (hν : 0 < ν) (k : CoeffField d)
    (hk : ∀ x, matTranspose (k x) = -k x) (hcont : Continuous k) :
    CoeffOn U := by
  let a : CoeffField d := fun x => ν • (1 : Mat d) + k x
  have hs (x : Vec d) : symmPart (a x) = ν • (1 : Mat d) := by
    change symmPart (ν • (1 : Mat d) + k x) = _
    rw [symmPart_add_of_transpose_eq_neg (hk x)]
    simp [symmPart_eq_smul_add_transpose, matTranspose, ← add_smul, smul_smul]
    congr 1
    ring
  have ha : Continuous (fun x => a x - ν • (1 : Mat d)) := by
    have he (x : Vec d) : a x - ν • (1 : Mat d) = k x := add_sub_cancel_left _ _
    simp_rw [he]
    exact hcont
  let Λ := domainEllipticUpper U.isDomain hν hs ha.continuousOn
  have hEll : IsEllipticFieldOn ν Λ (U : Set (Vec d)) a :=
    isEllipticFieldOn_domainEllipticUpper U.isDomain hν hs ha.continuousOn
  have hνΛ : ν ≤ Λ := by
    obtain ⟨x₀, hx₀⟩ := U.nonempty
    exact (hEll.2 x₀ hx₀).2.1
  refine ⟨a, ν, Λ, hν, hνΛ, ?_, ?_⟩
  · intro i j
    have hm : Measurable (fun x => a x i j) :=
      ((continuous_const.add hcont).matrix_elem i j).measurable
    have heq : (fun x => restrictCoeffField (U : Set (Vec d)) a x i j) =
        (U : Set (Vec d)).indicator (fun x => a x i j) := by
      funext x
      by_cases hx : x ∈ (U : Set (Vec d)) <;> simp [restrictCoeffField, hx]
    rw [heq]
    exact (hm.indicator U.measurableSet).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem U.measurableSet] with x hx
    exact hEll.2 x hx

/-- The coefficient on the open cell for the chosen stream sign. Taking
`reverse = true` uses the adjoint coefficient. -/
noncomputable def anchoredCellCoeff {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (U : Domain d) (ν : {v : ℝ // 0 < v}) (reverse : Bool) : CoeffOn U :=
  if reverse then
    (scalarSkewCoeffOn U ν.2 (anchoredStream hgamma j)
      (Viscous.anchoredStream_skew hgamma j) (Viscous.anchoredStream_continuous hgamma j)).transpose
  else
    scalarSkewCoeffOn U ν.2 (anchoredStream hgamma j)
      (Viscous.anchoredStream_skew hgamma j) (Viscous.anchoredStream_continuous hgamma j)

/-- Read out the prescribed coefficient on either sign over the frozen stream. -/
theorem anchoredCellCoeff_apply {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (U : Domain d) (ν : {v : ℝ // 0 < v}) (reverse : Bool) (x : Vec d) :
    (anchoredCellCoeff hgamma j U ν reverse).toCoeffField x =
      ν.1 • (1 : Mat d) + (if reverse then -anchoredStream hgamma j x else anchoredStream hgamma j x) := by
  have hbase :
      (scalarSkewCoeffOn U ν.2 (anchoredStream hgamma j)
        (Viscous.anchoredStream_skew hgamma j) (Viscous.anchoredStream_continuous hgamma j)).toCoeffField x =
          ν.1 • (1 : Mat d) + anchoredStream hgamma j x := rfl
  cases reverse with
  | false =>
    simpa only [anchoredCellCoeff, Bool.false_eq_true, ite_false] using hbase
  | true =>
    simp only [anchoredCellCoeff, ite_true, CoeffOn.transpose_apply, hbase,
      matTranspose, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
    rw [show Matrix.transpose (anchoredStream hgamma j x) = -anchoredStream hgamma j x
      from Viscous.anchoredStream_skew hgamma j x]

end SpontaneousStochasticity.Cellpair
