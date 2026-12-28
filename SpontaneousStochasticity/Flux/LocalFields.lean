module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Homogenization.Sobolev.PotentialSolenoidalL2
import Homogenization.Sobolev.PotentialSolenoidalL2Recovery
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Homogenization.Book.Ch02.Dilation
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Trace.Density
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Local fields on real dilates

The positive triadic cubes exhaust physical space. They supply the
square-integrable data and distributional identities on every real dilate.
-/

public section

namespace SpontaneousStochasticity.Flux

open Homogenization MeasureTheory
open scoped ENNReal Pointwise

variable {d : ℕ}

local notation "Q₀" => openCube (0 : Vec d) 1

/-- Positive dilates of the unit cube inside the triadic exhaustion. -/
theorem flux_dilate_eq_openCube {R : ℝ} (hR : 0 < R) : R • Q₀ = openCube (0 : Vec d) R := by
  rw [Classical.openCube_eq_supBall (0 : Vec d) zero_lt_one,
    Classical.openCube_eq_supBall (0 : Vec d) hR]
  rw [_root_.smul_ball hR.ne' (0 : Vec d) (1 / 2), smul_zero, Real.norm_of_nonneg hR.le]
  ring_nf

private theorem exists_flux_dilate_subset_triadic (R : ℝ) (hR : 0 < R) :
    ∃ M : ℕ+, R • Q₀ ⊆ triadicCube d M := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (show (1 : ℝ) < 3 by norm_num)
  let M : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hside : R ≤ (3 : ℝ) ^ (M : ℕ) := by
    exact hn.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  refine ⟨M, ?_⟩
  rw [flux_dilate_eq_openCube hR]
  change openCube (0 : Vec d) R ⊆ openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))
  rw [Classical.openCube_eq_supBall (0 : Vec d) hR,
    Classical.openCube_eq_supBall (0 : Vec d) (by positivity)]
  exact Metric.ball_subset_ball (by linarith)

section

variable {w : Vec d → ℝ} {G : Vec d → Vec d}
  (h : ∀ M : ℕ+, MemScalarL2 (triadicCube d M) w ∧
    GradMemL2On (triadicCube d M) G ∧ HasWeakGradientOn (triadicCube d M) w G)

/-- Local weak-gradient data on the triadic exhaustion yield the Sobolev
potential on every positive real dilate, with its given representatives. -/
@[expose] def fluxPotentialOnDilate
    {R : ℝ} (hR : 0 < R) : H1Function (R • Q₀) where
  toFun := w
  grad := G
  memL2 := by
    obtain ⟨M, hM⟩ := exists_flux_dilate_subset_triadic R hR
    exact memL2On_mono hM (h M).1
  gradMemL2 := by
    obtain ⟨M, hM⟩ := exists_flux_dilate_subset_triadic R hR
    exact gradMemL2On_mono hM (h M).2.1
  hasWeakGradient := by
    obtain ⟨M, hM⟩ := exists_flux_dilate_subset_triadic R hR
    refine (h M).2.2.restrict ?_ hM
    rw [flux_dilate_eq_openCube hR, Classical.openCube_eq_supBall (0 : Vec d) hR]
    exact Metric.isOpen_ball

/-- The potential preserves the supplied scalar representative. -/
theorem fluxPotentialOnDilate_toFun
    {R : ℝ} (hR : 0 < R) : (@fluxPotentialOnDilate d w G h R hR).toFun = w := rfl

/-- The potential preserves the supplied gradient representative. -/
theorem fluxPotentialOnDilate_grad
    {R : ℝ} (hR : 0 < R) : (@fluxPotentialOnDilate d w G h R hR).grad = G := rfl

end

/-- A locally square-integrable distributionally solenoidal flux stays
square-integrable and solenoidal after real dilation to the unit cube. -/
theorem flux_local_mem_and_solenoidal_rescale {F : Vec d → Vec d}
    (h : ∀ M : ℕ+, MemVectorL2 (triadicCube d M) F ∧
      ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ triadicCube d M →
        ∫ x in (triadicCube d M : Set (Vec d)),
          vecDot (F x) (fun i => fderiv ℝ ψ x (basisVec i)) = 0)
    {R : ℝ} (hR : 0 < R) :
    MemVectorL2 Q₀ (fun x => F (R • x)) ∧ IsSolenoidalOn Q₀ (fun x => F (R • x)) := by
  obtain ⟨M, hM⟩ := exists_flux_dilate_subset_triadic R hR
  have hF : MemVectorL2 (R • Q₀) F := (h M).1.mono_measure (Measure.restrict_mono hM le_rfl)
  have hQ := Trace.trace_openCube_domain (0 : Vec d) R
  have hfin : IsFiniteMeasure (volumeMeasureOn (R • Q₀)) := by
    rw [flux_dilate_eq_openCube hR]
    exact hQ.isFiniteMeasure_restrict_volume
  let : IsFiniteMeasure (volumeMeasureOn (R • Q₀)) := hfin
  have ho : IsOpen (R • Q₀) := by rw [flux_dilate_eq_openCube hR]; exact hQ.isOpen
  have hdiv : IsSolenoidalOn (R • Q₀) F := by
    refine IsSolenoidalOn.of_test_of_contDiff_of_memVectorL2 hF ho ?_
    intro ψ hψ hψc hψs
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (triadicCube d M).isOpen.measurableSet hM
      (f := fun x => vecDot (F x) (fun i => fderiv ℝ ψ x (basisVec i))) ?_]
    · exact (h M).2 ψ hψ hψc (hψs.trans hM)
    · intro x hx
      have hDx : fderiv ℝ ψ x = 0 := by
        by_contra hne
        exact hx.2 (hψs (support_fderiv_subset ℝ hne))
      simp [hDx, vecDot]
  refine ⟨?_, Homogenization.Book.Ch02.IsSolenoidalOn.undilateSet hR rfl hdiv⟩
  have hFmap : MemLp F 2 (Measure.map (fun x : Vec d => R • x) (volume.restrict Q₀)) := by
    rw [map_smul_volume_restrict hR]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  exact hFmap.comp_of_map (continuous_const_smul R).measurable.aemeasurable

end SpontaneousStochasticity.Flux
