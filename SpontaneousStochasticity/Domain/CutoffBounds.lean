module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Mathlib.Analysis.Distribution.TestFunction
public import Homogenization.Sobolev.WeakDerivatives
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Energyform.CubeLimits
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Cutoff bounds and a smallest centered cube for the support -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Function Homogenization Set TopologicalSpace
open scoped Distributions

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A bound for the cutoff and its coordinate derivatives, including the
Euclidean Lipschitz bound needed by the Fourier multiplier theorem. -/
theorem domain_cutoff_smooth_bounds (ζ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖ζ x‖ ≤ M) ∧
      (∀ x y : E, ‖ζ (WithLp.ofLp y) - ζ (WithLp.ofLp x)‖ ≤ M * ‖y - x‖ ^ (1 : ℝ)) ∧
      ∀ i : Fin d, (∀ x, ‖fderiv ℝ (⇑ζ) x (basisVec i)‖ ≤ M) ∧
        Continuous (fun x => fderiv ℝ (⇑ζ) x (basisVec i)) ∧
        support (fun x => fderiv ℝ (⇑ζ) x (basisVec i)) ⊆ tsupport (⇑ζ) := by
  let e : E ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let b : E → ℝ := ζ ∘ e
  have hb : ContDiff ℝ (⊤ : ℕ∞) b := ζ.contDiff.comp e.contDiff
  have hbcs : HasCompactSupport b := ζ.hasCompactSupport.comp_homeomorph e.toHomeomorph
  obtain ⟨K, hK⟩ := hb.lipschitzWith_of_hasCompactSupport hbcs (by simp)
  obtain ⟨C, hC⟩ := ζ.hasCompactSupport.exists_bound_of_continuous ζ.continuous
  obtain ⟨D, hD⟩ := (ζ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (ζ.contDiff.continuous_fderiv (by simp))
  let M : ℝ := max (K : ℝ) (max C D)
  have hk : (K : ℝ) ≤ M := le_max_left _ _
  have hm : 0 ≤ M := K.2.trans hk
  refine ⟨M, hm, fun x => (hC x).trans ((le_max_left _ _).trans (le_max_right _ _)),
    ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · intro x y
    rw [Real.rpow_one]
    exact (by simpa only [dist_eq_norm] using hK.dist_le_mul y x : ‖b y - b x‖ ≤ (K : ℝ) * ‖y - x‖).trans
      (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  · intro x
    have hu : ‖basisVec i‖ ≤ 1 := by
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun j => by
        by_cases h : j = i <;> simp [basisVec_apply, h])
    calc
      _ ≤ ‖fderiv ℝ (⇑ζ) x‖ * ‖basisVec i‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (⇑ζ) x‖ := mul_le_of_le_one_right (norm_nonneg _) hu
      _ ≤ M := (hD x).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (ζ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  · exact subset_closure.trans (tsupport_fderiv_apply_subset ℝ (basisVec i))

/-- The smallest positive-index centered cube containing a compact set
is contained in every admissible domain that contains the set. -/
theorem domain_smallest_centered_cube (K : Set (Vec d)) (hK : IsCompact K) :
    ∃ M : ℕ+, K ⊆ (triadicCube d M : Set (Vec d)) ∧
      ∀ m : ℕ+, K ⊆ (triadicCube d m : Set (Vec d)) →
        (triadicCube d M : Set (Vec d)) ⊆ (triadicCube d m : Set (Vec d)) := by
  have hex : ∃ n : ℕ, K ⊆ (triadicCube d ⟨n + 1, Nat.succ_pos n⟩ : Set (Vec d)) :=
    (Energyform.eventually_subset_energyform_triadicCube hK).exists
  classical
  refine ⟨⟨Nat.find hex + 1, Nat.succ_pos _⟩, Nat.find_spec hex, ?_⟩
  intro m hm
  have hpos : 0 < m.val := m.2
  have hcast : m.val - 1 + 1 = m.val := by omega
  have hn : Nat.find hex ≤ m.val - 1 := Nat.find_min' hex (by
    obtain h : (⟨m.val - 1 + 1, Nat.succ_pos (m.val - 1)⟩ : ℕ+) = m := Subtype.ext hcast
    simpa only [h] using hm)
  change openCube (0 : Vec d) ((3 : ℝ) ^ (Nat.find hex + 1)) ⊆
    openCube 0 ((3 : ℝ) ^ m.val)
  rw [Classical.openCube_eq_supBall 0 (by positivity), Classical.openCube_eq_supBall 0 (by positivity)]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num))

end SpontaneousStochasticity.Domain
