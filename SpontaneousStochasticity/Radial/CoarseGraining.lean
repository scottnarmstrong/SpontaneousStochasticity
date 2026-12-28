module

public import Algsuperdiff.Section4.Provider.Homogenization.HomCGDischargeAssembly

/-! # Forced local coarse-graining at the radial comparison orders -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03 Homogenization.Book.Ch03.ABK26
open scoped ENNReal

/-- The centered-cube smooth-dual bound at the radial orders. The full
smooth dual on each leg permits restriction to mean-free tests on the
same-trace gradient leg. The forcing term still uses the library's overlapping
positive Besov seminorm. -/
theorem exists_radial_coarseGraining_smoothDual (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    let s₁ : FractionalOrder := ⟨1 / 16, by norm_num, by norm_num⟩
    let s : FractionalOrder := ⟨1 / 8, by norm_num, by norm_num⟩
    let s₂ : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (k : ℤ) (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain (originCube d k)))
        (σ : ℝ) (hσ : 0 < σ) (g : Vec d → Vec d),
        MemCubeEuclideanFullWsp (originCube d k) s₂ FiniteLpExponent.two g →
        ∀ w v : H1Function (openCubeSet (originCube d k)),
        IsForcedEquation (originCube d k) a w g →
        IsScalarForcedEquation (originCube d k) σ v g →
        HasH10Difference (originCube d k) w v →
        ENNReal.ofReal ((3 : ℝ) ^ (-s.1 * (k : ℝ))) *
            centeredCubeFluxComparisonSmoothDualLHS k a σ w v s FiniteLpExponent.two ≤
          localCoarseGrainingLpRHS C (originCube d k) (k - 1)
            (by change k - 1 ≤ k; omega) a σ hσ g w s₁ s s₂ FiniteLpExponent.two := by
  have hp : (2 : ℝ≥0∞) ≤ FiniteLpExponent.two.exponent := by
    rw [FiniteLpExponent.two_exponent]
  obtain ⟨C, hC, hcompare⟩ :=
    Algsuperdiff.Section4.Provider.Homogenization.exists_printedCoarseGrainingFiniteP_smoothDual
      d hd FiniteLpExponent.two hp
  refine ⟨C, hC, ?_⟩
  intro k a σ hσ g hg w v hw hv htrace
  exact hcompare k (k - 1) (by omega) _ _ _
    (by norm_num) (by norm_num) a σ hσ g hg w v hw hv htrace

end SpontaneousStochasticity.Radial
