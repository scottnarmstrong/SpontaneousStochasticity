module

public import SpontaneousStochasticity.Defect.LocalDefect
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Finite
import Homogenization.Book.Ch04.Theorems.WidetildeTheta

/-! # Measurability of the full fixed-cutoff defect -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book.Ch02 MeasureTheory

/-- The order-two error is nonnegative by its finite outer exponent. -/
theorem finiteCutoff_defect_nonneg {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) {s : ℝ} (hs : 0 < s) (s₀ : ℝ) :
    0 ≤ Book.Ch02.HomogenizationErrorOnCube Q s .infinity (.finite 2) F (scalarMatrix s₀) := by
  unfold Book.Ch02.HomogenizationErrorOnCube Book.Ch02.HomogenizationError Book.Ch02.HomogenizationErrorFinite
  have hw (j : ℕ) : 0 ≤ Book.Ch02.geometricWeight s 2 j := by
    rw [geometricWeight_eq_old]
    exact Homogenization.geometricWeight_nonneg j (by positivity)
  exact Real.rpow_nonneg (tsum_nonneg fun j => mul_nonneg (hw j) (Real.rpow_nonneg
    (Real.rpow_nonneg (finsetSupReal_nonneg _ _ (fun R _ => normalizedBlockResponseMax_nonneg R F _)) _) _)) _

/-- The order-two fixed-cutoff error is a.e. strongly measurable on
the original shell space. -/
theorem finiteCutoff_defect_aestronglyMeasurable {d : ℕ} [NeZero d]
    {P : ProbabilityMeasure (ShellSequence d)} {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (Q : TriadicCube d) {s : ℝ} (hs : 0 < s) (s₀ : {v : ℝ // 0 < v}) :
    AEStronglyMeasurable (fun ω => HomogenizationErrorOnCube Q s .infinity (.finite 2)
      (finiteRangeCoeffFamily hκ ν ω) (scalarMatrix s₀)) P.toMeasure := by
  let F := finiteRangeCoeffFamily hκ ν
  let D := fun R ω => normalizedBlockResponseMax R (F ω) (scalarMatrix s₀)
  let H := fun (j : ℕ) ω => maxDescendantNormalizedBlockResponseAtScale Q
    (Q.scale - (j : ℤ)) (F ω) (scalarMatrix s₀)
  let η := fun ω => HomogenizationErrorOnCube Q s .infinity (.finite 2) (F ω) (scalarMatrix s₀)
  have hD (R : TriadicCube d) : AEMeasurable (D R) P.toMeasure := by
    obtain ⟨Y, hY, he⟩ := finiteCutoff_exists_local_defect hκ ν R s₀
    have hres : Measurable (fun (ω : ShellSequence d) (x : cubeSet R) => κ ω x.1) :=
      Measurable.of_eval (fun x => (measurable_pi_apply x.1).comp hκ.1)
    exact (hY.mono hres.comap_le le_rfl).aemeasurable.congr he.symm
  have hH (j : ℕ) : AEMeasurable (H j) P.toMeasure := by
    let T := descendantsAtScale Q (Q.scale - (j : ℤ))
    have hT : T.Nonempty := descendantsAtScale_nonempty Q (sub_le_self _ (Int.natCast_nonneg j))
    have he : H j = T.sup' hT D := by
      funext ω
      rw [Finset.sup'_apply]
      exact Book.Ch04.RestrictionLawCarrier.finsetSupReal_eq_sup' T hT (fun R => D R ω)
    rw [he]
    exact Book.Ch04.RestrictionLawCarrier.aemeasurable_finset_sup' hT (fun R _ => hD R)
  have hSum : AEMeasurable (fun ω => ∑' j, Book.Ch02.geometricWeight s 2 j * H j ω) P.toMeasure := by
    refine aemeasurable_of_tendsto_metrizable_ae (Filter.atTop : Filter ℕ)
      (f := fun N ω => ∑ j ∈ Finset.range N, Book.Ch02.geometricWeight s 2 j * H j ω)
      (fun N => Finset.aemeasurable_fun_sum _ (fun j _ => (hH j).const_mul _)) ?_
    exact Filter.Eventually.of_forall fun ω => HasSum.tendsto_sum_nat
      (summable_geometricWeight_two_mul_maxDescendantNormalizedBlockResponseAtScale
        Q (F ω) (scalarMatrix s₀) hs).hasSum
  have hη (ω : ShellSequence d) : η ω = Real.sqrt (∑' j, Book.Ch02.geometricWeight s 2 j * H j ω) := by
    rw [← homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q hs]
    exact (Real.sqrt_sq (finiteCutoff_defect_nonneg Q (F ω) hs s₀)).symm
  exact ((Real.continuous_sqrt.measurable.comp_aemeasurable hSum).congr
    (Filter.Eventually.of_forall fun ω => (hη ω).symm)).aestronglyMeasurable

end SpontaneousStochasticity.Defect
