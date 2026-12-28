module

public import SpontaneousStochasticity.Radial.Mollifier
public import SpontaneousStochasticity.Statements.Defs.OpenCube
import Mathlib.Analysis.Calculus.ContDiff.Operations
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The rescaled kernel is supported strictly in the base cube -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Radial

/-- At the origin, the reflected mass-one kernel gives a compactly
supported smooth test on the base cube. -/
theorem block_mollifier_origin_support {d : ℕ} (m : ℤ)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ)
    (hs : tsupport ζ ⊆ {y | euclideanNorm y < (1 / 2 : ℝ)}) :
    let k := fun x => radialMollifier ζ m (-x)
    ContDiff ℝ (⊤ : ℕ∞) k ∧ HasCompactSupport k ∧
      tsupport k ⊆ openCube (0 : Vec d) ((3 : ℝ) ^ m) := by
  intro k
  let r := (3 : ℝ) ^ m
  have hr : 0 < r := by dsimp only [r]; positivity
  let H : Vec d ≃ₜ Vec d := (Homeomorph.neg (Vec d)).trans
    (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
  have hH (x : Vec d) : H x = r⁻¹ • (-x) := rfl
  have hscale : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => r⁻¹ • -x) := by
    fun_prop
  have he : k = (fun _ => (r ^ d)⁻¹) * (ζ ∘ H) := rfl
  have hK : ContDiff ℝ (⊤ : ℕ∞) k := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x => (r ^ d)⁻¹ * ζ (r⁻¹ • -x))
    exact contDiff_const.mul (hζ.comp hscale)
  refine ⟨hK, ?_, ?_⟩
  · rw [he]
    exact (hcs.comp_homeomorph H).mul_left
  · have hfac : tsupport k ⊆ H ⁻¹' tsupport ζ := by
      rw [he, ← tsupport_comp_eq_preimage ζ H]
      exact tsupport_mul_subset_right
    intro x hx
    have hu := hs (hfac hx)
    change euclideanNorm (H x) < _ at hu
    rw [hH, euclideanNorm_smul, euclideanNorm_neg, abs_of_nonneg (inv_nonneg.mpr hr.le),
      ← div_eq_inv_mul] at hu
    have hn := (div_lt_iff₀ hr).mp hu
    have hp : ‖x‖ ≤ euclideanNorm x := by
      rw [euclideanNorm_eq_norm_ofVec]
      exact HilbertVec.norm_le_norm_ofVec _
    rw [Classical.openCube_eq_supBall 0 hr, Metric.mem_ball, dist_zero_right]
    exact hp.trans_lt (by linarith only [hn])

end SpontaneousStochasticity.Energy
