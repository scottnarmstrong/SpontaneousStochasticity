module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Homogenization.Ambient.Euclidean

/-! # Interior regularity at the cutoff with zero load -/

public section

namespace SpontaneousStochasticity.BlockExpansion.BelowCutoff

open Homogenization MeasureTheory Filter Interfaces.Common
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ} {γ cstar R : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Holdercut CutoffRegularity

theorem cube_ball (z : Vec d) (r : ℤ) :
    cube z r = Metric.ball z ((3 : ℝ) ^ r / 2) :=
  Classical.openCube_eq_supBall z (by positivity)

theorem cube_domain (z : Vec d) (r : ℤ) : IsOpenBoundedConvexDomain (cube z r) :=
  Resolvent.killed_openCube_domain z _

theorem cube_mono (z : Vec d) {n r : ℤ} (h : n ≤ r) : cube z n ⊆ cube z r := by
  rw [cube_ball, cube_ball]
  exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) h) (by norm_num))

theorem center_mem (z : Vec d) (r : ℤ) : z ∈ cube z r := by
  rw [cube_ball]
  exact Metric.mem_ball_self (by positivity)

/-- The two interior estimates at depth X for a loss of exponent b. -/
@[expose] def Interior (R b : ℝ) (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (z : Vec d)
    (X : ℕ) (ω : ShellSequence d) : Prop :=
  ∀ adj : Bool, ∀ u : H1Function (cube z r),
    IsDivFormWeakSolutionOn (coeff ν r adj ω) (cube z r) u 0 →
    (∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (cube z (r-1))] u.toFun ∧
      ContinuousOn v (cube z (r-1)) ∧ ∀ x ∈ cube z (r-1), ∀ y ∈ cube z (r-1),
        (3 : ℝ) ^ ((1-b) * (r : ℝ)) * |v x - v y| ≤
          R * 3 ^ (b * (X : ℝ) / 2) * Classical.normalizedCubeOscillation (cube z r) u.toFun *
            euclideanDist x y ^ (1-b)) ∧
    ∀ n : ℤ, n ≤ r - X → ∀ s : ℝ,
      blockNormalizedEnergy ν s (cube z n) u.grad ≤ R * 3 ^ (b * ((r : ℝ) - n)) *
        blockNormalizedEnergy ν s (cube z r) u.grad

private theorem zero_data (U : Set (Vec d)) : holdercutDataSeminorm U 0 = 0 := by
  simp [holdercutDataSeminorm]

/-- Proposition 2.2 at the actual cutoff, with the same depth in both estimates. -/
theorem regularity [NeZero d] (hR : isCutoffPairingRegularityConstant d cstar R) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 / 32 ∧ R * Real.sqrt g ≤ 1 / 4 ∧
    ∀ {γ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}, ShellLaw d γ cstar P →
      0 < γ → γ ≤ g → ∀ (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (z : Vec d) (b : ℝ),
      R * Real.sqrt γ ≤ b → b < 1 →
      ∃ X : ShellSequence d → ℕ, Measurable X ∧
        (∀ k : ℕ, P.toMeasure {ω | k ≤ X ω} ≤
          ENNReal.ofReal (R * Real.exp (-(b ^ 2 * ((k : ℝ) - R)) / (R * γ)))) ∧
        ∀ᵐ ω ∂P.toMeasure, Interior R b ν r z (X ω) ω := by
  obtain ⟨k, C, g, _, _, _, hg, hg', hcap, h⟩ := hR
  refine ⟨g, hg, hg', hcap, ?_⟩
  intro γ P hP hγ hsmall ν r z b hb hb'
  obtain ⟨_, _, hm, _, ht, hw⟩ := h hP hsmall r z ν (1-b) (by linarith) (by linarith)
  refine ⟨_, hm, by simpa only [sub_sub_cancel] using ht, ?_⟩
  filter_upwards [hw] with ω hω
  obtain ⟨_, hj, H⟩ := hω
  intro adj u hu
  have he : coeff ν r adj ω = fun x => ν.1 • (1 : Mat d) +
      (if !adj then (1 : ℝ) else -1) •
        Algsuperdiff.Section3.Cutoff.cutoff r (Gauge.cutoffSampleOfOmegaReg hγ ⟨ω,hj⟩) x := by
    funext x
    unfold coeff signedSkew
    rw [Blocks.retainedShellSum_eq_abk_cutoff hγ (j := ⟨ω,hj⟩)]
    cases adj <;> simp
  rw [he] at hu
  have hi := cube_mono z (show r - 1 ≤ r by omega)
  obtain ⟨⟨v, hv, hc, _, hvb⟩, hE⟩ := H (!adj) (some r) (by simp) 0
    (by rw [zero_data]; exact ENNReal.zero_lt_top) u hu (cube z (r-1)) (.inl rfl)
  rw [Set.inter_eq_left.mpr hi] at hv
  refine ⟨⟨v, hv, hc, ?_⟩, ?_⟩
  · simpa only [holdercutEstimateDatum, zero_data, ENNReal.toReal_zero, mul_zero, add_zero,
      sub_sub_cancel] using hvb
  · intro n hn s
    have Hn := hE z ⟨center_mem _ _, center_mem _ _⟩ n hn
    have hnr : n ≤ r := by omega
    simp only [Classical.truncatedOpenCube, Set.inter_eq_left.mpr (cube_mono z hnr),
      zero_data, ENNReal.toReal_zero, mul_zero, add_zero, sub_sub_cancel] at Hn
    have hν : 0 < Real.sqrt ν.1 := Real.sqrt_pos.mpr ν.2
    rw [mul_left_comm _ (Real.sqrt ν.1)] at Hn
    have hh := le_of_mul_le_mul_left Hn hν
    unfold blockNormalizedEnergy
    rw [mul_left_comm _ (Real.sqrt (ν.1 / s))]
    simp only [← euclideanNorm_eq_norm_ofVec]
    exact mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)

end SpontaneousStochasticity.BlockExpansion.BelowCutoff
