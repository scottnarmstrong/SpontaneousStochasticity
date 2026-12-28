module

public import Algsuperdiff.Section4.Provider.ExcessDecay.HarmonicReplacement
public import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseGrainingP2
public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingDefinitions
public import Algsuperdiff.Section4.Support.Dirichlet

/-! # The matched-trace scalar replacements for radial comparison -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Support
open MeasureTheory

/-- The existing Dirichlet replacement, evaluated at the negative of the
load in the library's weak convention, has the source sign and trace. -/
theorem radial_forced_replacement_spec {d : ℕ} [NeZero d] (Q : TriadicCube d)
    {σ : ℝ} (hσ : 0 < σ) (w : H1Function (openCubeSet Q))
    {g : Vec d → Vec d} (hg : MemVectorL2 (openCubeSet Q) g) :
    let v := forcedReplacement (Q := Q) (scalarComparator hσ) w hg.neg
    HasH10Difference Q w v ∧ IsScalarForcedEquation Q σ v g := by
  dsimp only
  constructor
  · exact ⟨dirichletCorrector (Q := Q) (scalarComparator hσ) w hg.neg,
      Filter.Eventually.of_forall (dirichletCorrector_toFun_eq_sub (Q := Q) (scalarComparator hσ) w hg.neg)⟩
  · intro φ
    have hv := isConstantCoeffForcedEquation_forcedReplacement (Q := Q) (scalarComparator hσ) w hg.neg φ
    simpa only [Book.Ch02.cubeDomain_coe, scalarComparator_matrix, Pi.neg_apply, vecDot_neg_left,
      integral_neg] using hv

/-- The same replacement with zero load is weakly harmonic and has the
prescribed trace. -/
theorem radial_harmonic_replacement_spec {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (w : H1Function (openCubeSet Q)) :
    let h₀ : MemVectorL2 (openCubeSet Q) (0 : Vec d → Vec d) := by
      exact MemLp.zero
    let v := forcedReplacement (Q := Q) (scalarComparator (d := d) (show (0 : ℝ) < 1 by norm_num)) w h₀
    HasH10Difference Q w v ∧ IsWeaklyHarmonicOn (openCubeSet Q) v := by
  have h₀ : MemVectorL2 (openCubeSet Q) (0 : Vec d → Vec d) := MemLp.zero
  have h := radial_forced_replacement_spec Q (show (0 : ℝ) < 1 by norm_num) w h₀
  refine ⟨by simpa only [neg_zero] using h.1, ?_⟩
  intro φ
  have hh := h.2 φ
  have hvzero (b : Vec d) : vecDot 0 b = 0 := by simp [vecDot]
  simp_rw [matVecMul_scalarMatrix] at hh
  simpa only [one_smul, Pi.zero_apply, hvzero, integral_zero, neg_zero] using hh

end SpontaneousStochasticity.Radial
