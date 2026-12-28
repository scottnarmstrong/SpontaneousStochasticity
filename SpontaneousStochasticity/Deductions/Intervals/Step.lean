module

import SpontaneousStochasticity.Deductions.Intervals.Boundary
import SpontaneousStochasticity.Deductions.Intervals.Cutoff
import SpontaneousStochasticity.Deductions.Intervals.Comparison
public import SpontaneousStochasticity.Deductions.Intervals.Event
import SpontaneousStochasticity.Sharp.Dyadic.Gaussian
import SpontaneousStochasticity.Gauss.Observations
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-! # Comparison on one prescribed interval and the short final step -/

public section

namespace SpontaneousStochasticity.Deductions.Intervals

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp Sharp.Dyadic Gauss PathResults
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ} {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1/32} {hd : 2 ≤ d}
  {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)} {z x : Vec d} {l a R r N : ℝ} {s : ℝ≥0}

/-- Step 2 of Proposition 2.10. The two Laplacians in Lemma 9.1 cost the
inverse interval length, and the observation is smoothed at that length. -/
theorem one_interval (point : pointwiseComparisonStmt) (images : dirichletHeatStmt)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ) (ν : Ioi (0:ℝ))
      (z : Vec d) (l a R r N : ℝ) (s : ℝ≥0), 0 < r → r ≤ l → 0 < R →
      0 < a → 0 < s → a*(s:ℝ) = r^2 → 0 ≤ N →
      CubeControl hd hg j ν z l a s (N*s) →
      ∀ x ∈ openCube z (l/9), ∀ g : Vec d →ᵇ ℝ,
      (∀ y, |g y| ≤ 1) → (∀ y w, |g y-g w| ≤ R⁻¹*euclideanDist y w) →
      let F := heat (r^2) g
      |transition (livePathLawFor hd hg j ν) s F x - heat (r^2) F x| ≤
        K*N*(r/R) + 6*γ^4 := by
  obtain ⟨D,hD,hcut⟩ := gaussian_cutoff d
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨D*(2*d+(d:ℝ)^2), by positivity, ?_⟩
  intro γ hg j ν z l a R r N s hr hrl hR ha hs he hN hctrl x hx g hb hLip F
  have hl := hr.trans_le hrl
  obtain ⟨χ,f,hf,hone,hχ,hfχ,h1,h2⟩ := hcut z l r R hr hrl hR g hLip
  obtain ⟨G,hG,hgn⟩ := hctrl.green
  have hpoint := point_bound point images hd hl ha hG (mul_nonneg hN s.2) hgn
    (show 0 < (s:ℝ) from hs) hf (by positivity) (by positivity) h1 h2
    (cube_mono _ (by linarith : l/9 ≤ l) hx)
  have he' : (N*(s:ℝ)) * (2*a*(d*(D*r/R)/r^2) +
      (s:ℝ)*a^2*((d:ℝ)^2*(D*r/R)/r^4)) = D*(2*d+(d:ℝ)^2)*N*(r/R) := by
    have hs' : (s:ℝ) ≠ 0 := ne_of_gt hs
    have haa : a = r^2/(s:ℝ) := (eq_div_iff hs').mpr he
    rw [haa]
    field_simp
  have hpoint' := hpoint.trans_eq he'
  have h := remove_boundaries (F := F) images hd hl ha (show 0 < (s:ℝ) from hs)
    (heat_measurable g.continuous.measurable (sq_nonneg r)) (heat_bound hb _)
    hf hχ hfχ hone hx (hctrl.exit x hx) hctrl.gaussian (pow_nonneg hg.1.le _)
  rw [he] at h
  exact h.trans (add_le_add hpoint' le_rfl)

private theorem cube_diameter {w : Vec d} (_hd : 0 < d) (hl : 0 < l)
    (hx : x ∈ openCube z (l/3)) (hw : w ∈ openCube z (l/3)) :
    euclideanDist w x ≤ d*(l/3) := by
  rw [Classical.openCube_eq_supBall z (by positivity), Metric.mem_ball, dist_eq_norm] at hx hw
  have hn : ‖w-x‖ ≤ l/3 := by
    calc
      ‖w-x‖ = ‖(w-z)+(z-x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖w-z‖+‖z-x‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_sub_rev z x]; linarith
  unfold euclideanDist
  exact (euclideanNorm_le_dimension_mul_norm _).trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))

/-- The last physical interval is estimated directly by its cube diameter
and the probability of escape. -/
theorem short_step (hd : 2 ≤ d) (hl : 0 < l) (hR : 0 < R)
    (hctrl : CubeControl hd hg j ν z l a s N) (hx : x ∈ openCube z (l/9))
    (g : Vec d →ᵇ ℝ) (hb : ∀ y, |g y| ≤ 1)
    (hLip : ∀ y w, |g y-g w| ≤ R⁻¹*euclideanDist y w) :
    |transition (livePathLawFor hd hg j ν) s g x - g x| ≤ d*(l/3)/R + 2*γ^4 := by
  let L := livePathLawFor hd hg j ν
  let μ := (L x).toMeasure
  have hm := measurable_survival (cube_open z (by positivity : 0 < l/3)) (s:ℝ)
  have h := gaussian_integral_sub_le_exception μ (F := fun w => g (w (s:ℝ).toNNReal))
    (G := fun _ => g x) (obs_integrable (L x) s g.continuous.measurable hb)
    (integrable_const _) hm.compl (delta := d*(l/3)/R) (b := 2) (by positivity) (by norm_num)
    (by
      intro w hw
      have hy : w (s:ℝ).toNNReal ∈ openCube z (l/3) :=
        stays (notMem_compl_iff.mp hw) (le_rfl : (s:ℝ) ≤ s)
      refine (hLip _ _).trans ?_
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (cube_diameter (by omega : 0 < d) hl
        (cube_mono _ (by linarith : l/9 ≤ l/3) hx) hy) (inv_nonneg.mpr hR.le))
    (fun w _ => (abs_sub _ _).trans (by linarith [hb (w (s:ℝ).toNNReal),hb x]))
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  refine h.trans ?_
  have hex : (μ (survival (openCube z (l/3)) s)ᶜ).toReal ≤ γ^4 :=
    ENNReal.toReal_le_of_le_ofReal (pow_nonneg hg.1.le 4) (hctrl.exit x hx)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hex (by norm_num : (0:ℝ) ≤ 2))

end

end SpontaneousStochasticity.Deductions.Intervals
