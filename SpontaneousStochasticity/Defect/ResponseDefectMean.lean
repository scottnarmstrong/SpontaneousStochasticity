module

public import SpontaneousStochasticity.Defect.SampleResponse
public import Homogenization.Book.Ch05.Theorems.Section53.WeakNormsMaximizer.EnergyDefect
import SpontaneousStochasticity.Defect.AverageIntegrals
import Homogenization.Deterministic.WeakNormInterfaces.Definitions

/-! # The expected subadditivity defect on an exact descendant partition -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book MeasureTheory Grad
open Homogenization.Book.Ch05.Section53

/-- The subadditivity defect in the recursion is nonnegative sample by
sample. Its mean is the difference of the mean responses at the two scales. -/
theorem finiteCutoff_integral_response_partition_defect {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (Q : TriadicCube d) (j : ℕ) (e : Vec d) (he : vecNormSq e = 1) :
    let _a := fun ω => skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
    let _ha := fun ω => skewRegCoeff_locallyUniformlyElliptic ν ν.2
      (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)
    let μ := shellSkewCoeffLaw P ν hκ
    let s := Real.sqrt (shellEffectiveConductivity μ)
    let D := fun ω => JUpperBoundWeakNorms.responseJPartitionDefectOnFamilyAtDepth
      (finiteRangeCoeffFamily hκ ν ω) Q j (s⁻¹ • e) (s • e)
    (∀ ω, 0 ≤ D ω) ∧ Integrable D P.toMeasure ∧
      (∫ ω, D ω ∂P.toMeasure) = shellMeanDefect μ (Q.scale - (j : ℤ)) - shellMeanDefect μ Q.scale := by
  intro a ha μ s D
  let J := fun R ω => Ch04.restrictionResponseJObservableCubeSet R (s⁻¹ • e) (s • e) (a ω)
  have hJ (R : TriadicCube d) := finiteCutoff_integral_sample_response hP hκ ν R e he
  have heq : D = fun ω => descendantsAverage Q j (fun R => J R ω) - J Q ω := by
    funext ω
    exact (WeakNormsMaximizer.descendantsAverage_restrictionResponseJObservableCubeSet_sub_eq_responseJPartitionDefectOnDependentFamily
      (a ω) (ha ω) Q j (s⁻¹ • e) (s • e)).symm
  have h := finiteCutoff_integral_descendantsAverage Q j J (fun R _ => (hJ R).1)
  have hD (ω : ShellSequence d) : 0 ≤ D ω :=
    WeakNormsMaximizer.responseJPartitionDefectOnFamilyAtDepth_nonneg _ Q j _ _
  refine ⟨hD, heq ▸ h.1.sub (hJ Q).1, ?_⟩
  rw [heq, integral_sub h.1 (hJ Q).1, h.2, (hJ Q).2]
  congr 1
  calc
    _ = descendantsAverage Q j (fun _ => shellMeanDefect μ (Q.scale - (j : ℤ))) := by
      dsimp only [descendantsAverage]
      congr 1
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [(hJ R).2, scale_eq_sub_of_mem_descendantsAtDepth hR]
    _ = _ := descendantsAverage_const_eq Q j _

end SpontaneousStochasticity.Defect
