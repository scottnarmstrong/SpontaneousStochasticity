module

public import SpontaneousStochasticity.Gaussian.Noise.Isonormal
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# The isonormal Gaussian process

Each linear functional of a finite vector of isonormal variables is almost everywhere an
isonormal variable. Hence all finite marginals are Gaussian. Orthogonality of test families
gives zero cross covariance and therefore independence of the two processes.

Ported from RegularityStructures@280380b2cd1323a557c76c2b7483bd234ff4b651: RegularityStructures/Probability/WhiteNoiseExists.lean
Ported from GlobalPhi43-dev@8447fb2d8ced59db5d3d898d875a6fc1300e4f96: GlobalPhi43/Markov/WhiteNoiseIndependence.lean
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal ProbabilityTheory

namespace SpontaneousStochasticity.Gaussian

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (b : HilbertBasis ι ℝ H)

private theorem isonormalValue_linearCombination_ae {J : Type*} [Fintype J]
    (a : J → ℝ) (f : J → H) :
    (fun ω ↦ ∑ j, a j * isonormalValue b (f j) ω) =ᵐ[noiseLaw ι]
      isonormalValue b (∑ j, a j • f j) := by
  let L := isonormalL2 b
  have hLp : (∑ j, a j • L (f j)) = L (∑ j, a j • f j) := by
    simp only [map_sum, map_smul]
  change _ =ᵐ[noiseLaw ι] ⇑(L (∑ j, a j • f j))
  rw [← hLp]
  refine ((Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ a j • L (f j))).trans ?_).symm
  filter_upwards [eventuallyEq_sum (s := Finset.univ)
    (fun j _ ↦ Lp.coeFn_smul (a j) (L (f j)))] with ω hω
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L, isonormalValue] using hω

private theorem hasGaussianLaw_isonormalTuple [Countable ι] {J : Type*} [Fintype J]
    (f : J → H) :
    HasGaussianLaw (fun ω j ↦ isonormalValue b (f j) ω) (noiseLaw ι) := by
  classical
  let X := fun ω j ↦ isonormalValue b (f j) ω
  have hX : Measurable X := Measurable.of_eval fun j ↦ measurable_isonormalValue b (f j)
  refine ⟨hX.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let a : J → ℝ := fun j ↦ (L.comp (.single ℝ (fun _ : J ↦ ℝ) j)) 1
  have hlinear : L ∘ X = fun ω ↦ ∑ j, a j * X ω j := by
    funext ω
    calc
      L (X ω) = ∑ j, (L.comp (.single ℝ (fun _ : J ↦ ℝ) j)) (X ω j) :=
        (ContinuousLinearMap.sum_comp_single ℝ (fun _ : J ↦ ℝ) L (X ω)).symm
      _ = ∑ j, a j * X ω j := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [a, smul_eq_mul, mul_one, one_mul, mul_comm] using
          (L.comp (.single ℝ (fun _ : J ↦ ℝ) j)).map_smul (X ω j) (1 : ℝ)
  refine ⟨0, (‖∑ j, a j • f j‖ ^ 2).toNNReal, ?_⟩
  rw [Measure.map_map L.continuous.measurable hX, hlinear,
    Measure.map_congr (isonormalValue_linearCombination_ae b a f)]
  exact map_isonormalValue_eq_gaussianReal b _

/-- All finite families of isonormal variables are jointly Gaussian. -/
theorem isGaussianProcess_isonormalValue [Countable ι] :
    IsGaussianProcess (isonormalValue b) (noiseLaw ι) where
  hasGaussianLaw s := hasGaussianLaw_isonormalTuple b (fun j : s ↦ (j : H))

/-- Isonormal variables indexed by two orthogonal families form independent processes. -/
theorem indepFun_isonormal_of_orthogonal [Countable ι] {J K : Type*}
    (f : J → H) (g : K → H) (horth : ∀ j k, ⟪f j, g k⟫_ℝ = 0) :
    IndepFun (fun ω j ↦ isonormalValue b (f j) ω) (fun ω k ↦ isonormalValue b (g k) ω)
      (noiseLaw ι) := by
  have hp : IsGaussianProcess
      (Sum.elim (fun j ↦ isonormalValue b (f j)) (fun k ↦ isonormalValue b (g k)))
      (noiseLaw ι) := by
    have heq : isonormalValue b ∘ Sum.elim f g =
        Sum.elim (fun j ↦ isonormalValue b (f j)) (fun k ↦ isonormalValue b (g k)) := by
      funext i
      cases i <;> rfl
    rw [← heq]
    exact (isGaussianProcess_isonormalValue b).comp_right (Sum.elim f g)
  apply hp.indepFun_of_covariance_eq_zero
    (fun j ↦ (measurable_isonormalValue b (f j)).aemeasurable)
    (fun k ↦ (measurable_isonormalValue b (g k)).aemeasurable)
  intro j k
  rw [covariance_eq_sub (memLp_isonormalValue b (f j)) (memLp_isonormalValue b (g k)),
    integral_isonormalValue b (f j), zero_mul, sub_zero]
  exact (integral_mul_isonormalValue b (f j) (g k)).trans (horth j k)

end SpontaneousStochasticity.Gaussian
