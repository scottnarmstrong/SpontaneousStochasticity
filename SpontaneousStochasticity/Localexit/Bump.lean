module

public import SpontaneousStochasticity.Localexit.GoodCube
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Smooth target bumps and the containing unit cube -/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization
open scoped BoundedContinuousFunction

variable {d : ℕ}

private noncomputable def targetBumpData (z : Vec d) : ContDiffBump (HilbertVec.ofVec z) :=
  ⟨1 / 64, 1 / 32, by norm_num, by norm_num⟩

/-- Smooth bump equal to one on the half-radius ball and supported in the target ball. -/
noncomputable def goodCubeBump (z : Vec d) (x : Vec d) : ℝ :=
  targetBumpData z (HilbertVec.ofVec x)

theorem goodCubeBump_contDiff (z : Vec d) : ContDiff ℝ (⊤ : ℕ∞) (goodCubeBump z) :=
  (targetBumpData z).contDiff.comp (HilbertVec.continuousLinearEquivVec d).symm.contDiff

theorem goodCubeBump_nonneg (z x : Vec d) : 0 ≤ goodCubeBump z x :=
  (targetBumpData z).nonneg

theorem goodCubeBump_le_one (z x : Vec d) : goodCubeBump z x ≤ 1 :=
  (targetBumpData z).le_one

theorem goodCubeBump_eq_one (z x : Vec d) (hx : euclideanDist x z ≤ 1 / 64) :
    goodCubeBump z x = 1 := by
  apply (targetBumpData z).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_eq_norm, ← euclideanDist_eq_norm_sub_ofVec]
  exact hx

theorem goodCubeBump_eq_zero (z x : Vec d) (hx : x ∉ goodCubeBall z) :
    goodCubeBump z x = 0 := by
  apply (targetBumpData z).zero_of_le_dist
  rw [dist_eq_norm, ← euclideanDist_eq_norm_sub_ofVec]
  exact le_of_not_ge hx

/-- The restriction of the target bump to the cube, as a killed-resolvent datum. -/
noncomputable def goodCubeBumpDatum (y z : Vec d) : openCube y 1 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => goodCubeBump z x.1,
      (goodCubeBump_contDiff z).continuous.comp continuous_subtype_val⟩ 1 fun x x' => by
    change dist (goodCubeBump z x.1) (goodCubeBump z x'.1) ≤ 1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith only [goodCubeBump_nonneg z x.1, goodCubeBump_nonneg z x'.1,
      goodCubeBump_le_one z x.1, goodCubeBump_le_one z x'.1]

theorem goodCubeBumpDatum_apply (y z : Vec d) (x : openCube y 1) :
    goodCubeBumpDatum y z x = goodCubeBump z x.1 := by
  unfold goodCubeBumpDatum
  rfl

theorem goodCubeBall_subset_openCube (y : Vec d) :
    goodCubeBall y ⊆ openCube y 1 := by
  intro x hx
  have he : ‖x - y‖ ≤ euclideanDist x y := by
    exact (HilbertVec.norm_le_norm_ofVec _).trans_eq (euclideanNorm_eq_norm_ofVec _).symm
  rw [SpontaneousStochasticity.Classical.openCube_eq_supBall y zero_lt_one,
    Metric.mem_ball, dist_eq_norm]
  exact he.trans_lt (lt_of_le_of_lt hx (by norm_num))

/-- The two possible target centers are at Euclidean distance at most (1/8) from (y). -/
theorem goodCube_target_dist {e ξ : Vec d} (he : euclideanNorm e = 1)
    (hξ : ξ ∈ ({0, (1 / 8 : ℝ) • e} : Set (Vec d))) :
    euclideanNorm ξ ≤ 1 / 8 := by
  rcases hξ with h | h
  · rw [show ξ = 0 from h, euclideanNorm_zero]
    norm_num
  · rw [show ξ = (1 / 8 : ℝ) • e from h, euclideanNorm_smul, he]
    norm_num

end SpontaneousStochasticity.Localexit
