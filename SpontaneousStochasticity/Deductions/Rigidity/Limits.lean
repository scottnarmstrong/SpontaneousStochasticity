module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
import SpontaneousStochasticity.Deductions.Rigidity.CellTests
import SpontaneousStochasticity.Cellpair.Projection
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The sequential limits of the scaled gradient tests -/

public section

namespace SpontaneousStochasticity.Deductions.Rigidity

open Cellpair CurrentResults Filter Homogenization MeasureTheory Yaglom
open scoped ENNReal Topology

/-- The open cells miss only null faces of the centered cube. -/
theorem full_cell_measure (d : ℕ) (M : ℕ+) (l : ℕ) :
    volume.restrict (⋃ T ∈ cellsAt d M l, openCubeSet T) =
      volume.restrict (triadicCube d M : Set (Vec d)) := by
  rw [triadicCube_eq_cellpair_openCubeSet]
  exact Measure.restrict_congr_set
    (ae_eq_openCubeSet_iUnion_cellpair_descendants (originCube d (M : ℤ)) (M.val + l)).symm

/-- A fixed scale first eliminates the energy term. The remaining term
vanishes as the cell side tends to zero. -/
theorem ordered_test_limit {p e r : ℕ → ℝ} {a E F T D : ℝ} (ha : a < 1)
    (he : Tendsto e atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ i l, |p i| ≤
      (E * (r l) ^ (-a / 2) * e i + F * (r l) ^ (1 - a)) * (T + r l * D)) :
    Tendsto p atTop (𝓝 0) := by
  have ha' : 0 < 1 - a := sub_pos.mpr ha
  have hpow : Tendsto (fun l => (r l) ^ (1 - a)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow ha'.ne'] using
      (Real.continuous_rpow_const ha'.le).continuousAt.tendsto.comp hr
  have hfine : Tendsto (fun l => F * (r l) ^ (1 - a) * (T + r l * D)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (hpow.const_mul F).mul (tendsto_const_nhds.add (hr.mul_const D))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨l, hl⟩ := (hfine.eventually (gt_mem_nhds hε)).exists
  have hfixed : Tendsto
      (fun i => (E * (r l) ^ (-a / 2) * e i + F * (r l) ^ (1 - a)) * (T + r l * D))
      atTop (𝓝 (F * (r l) ^ (1 - a) * (T + r l * D))) := by
    simpa only [mul_zero, zero_add] using
      ((he.const_mul (E * (r l) ^ (-a / 2))).add
        (tendsto_const_nhds (x := F * (r l) ^ (1 - a)))).mul_const (T + r l * D)
  apply eventually_atTop.mp
  filter_upwards [hfixed.eventually (gt_mem_nhds hl)] with i hi
  simpa only [Real.dist_eq, sub_zero] using (hbound i l).trans_lt hi

/-- The smooth gradient pairings tend to zero when the dyadic budgets and
source norms are bounded and the energy vanishes. -/
theorem smooth_test_limit {d : ℕ} (hd : 2 ≤ d) {γ a : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (ha : 0 < a) (ha' : a ≤ 1 / 2) (k : OmegaReg d γ)
    (M : ℕ+) (ν : ℕ → PosReal) (K : ℕ → ℝ) (A : ℝ) (B : ℝ → ℝ)
    (hA : 0 ≤ A) (hK : ∀ i, 1 ≤ K i)
    (hb : ∀ i, GradientBounds hg k (ν i) M (K i) a A B)
    {K₀ : ℝ} (hK₀ : ∀ i, K i ≤ K₀)
    (v : ℕ → H1Function (triadicCube d M : Set (Vec d)))
    (j : ℕ → CurrentWithDivergence (triadicCube d M))
    {L : ℝ} (hL : ∀ i, ‖(j i).1.2‖ ≤ L)
    (he : Tendsto (fun i => Real.sqrt (currentEnergy hg k (ν i) (v i) (j i)).toReal)
      atTop (𝓝 0))
    (ψ : Vec d → Vec d) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Tendsto (fun i => ∫ x in (triadicCube d M : Set (Vec d)), vecDot ((v i).grad x) (ψ x))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := cellTests d hd a ha ha'
  let r (l : ℕ) := (3 : ℝ) ^ (-(l : ℤ))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, zpow_neg, zpow_natCast, ← inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3 : ℝ)⁻¹) (by norm_num))
  let μ := volume.restrict (triadicCube d M : Set (Vec d))
  apply ordered_test_limit (a := a) (E := C * A * Real.sqrt K₀) (F := C * A * K₀ * L)
    (T := (eLpNorm ψ 2 μ).toReal) (D := (eLpNorm (fderiv ℝ ψ) 2 μ).toReal)
    (by linarith only [ha']) he hr
  intro i l
  have h := hc γ hg k M (ν i) (K i) A B (hK i) hA (hb i) (v i) (j i) l
    (cellsAt d M l) (fun _ hx => hx) ψ hψ
  dsimp only at h
  have henergy : energyOn hg k (ν i) (v i) (j i) (⋃ T ∈ cellsAt d M l, openCubeSet T) =
      currentEnergy hg k (ν i) (v i) (j i) := by
    unfold energyOn
    rw [full_cell_measure]
    rfl
  rw [henergy, full_cell_measure, ← Lp.norm_def] at h
  have hKpos : 0 ≤ K₀ := zero_le_one.trans ((hK i).trans (hK₀ i))
  let e := Real.sqrt (currentEnergy hg k (ν i) (v i) (j i)).toReal
  have hr₀ : 0 ≤ r l := by dsimp only [r]; positivity
  have h1 : Real.sqrt (K i) * (r l) ^ (-a / 2) * e ≤
      Real.sqrt K₀ * (r l) ^ (-a / 2) * e :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hK₀ i)) (Real.rpow_nonneg hr₀ _))
      (Real.sqrt_nonneg _)
  have h2 : K i * (r l) ^ (1 - a) * ‖(j i).1.2‖ ≤ K₀ * L * (r l) ^ (1 - a) := by
    calc
      _ = (K i * ‖(j i).1.2‖) * (r l) ^ (1 - a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (hK₀ i) (hL i) (norm_nonneg _) hKpos) (Real.rpow_nonneg hr₀ _)
  have htest₀ : 0 ≤ (eLpNorm ψ 2 μ).toReal + r l * (eLpNorm (fderiv ℝ ψ) 2 μ).toReal :=
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg hr₀ ENNReal.toReal_nonneg)
  exact (h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hC.le hA)) htest₀)).trans_eq (by
      dsimp only [e, r]
      ring)

end SpontaneousStochasticity.Deductions.Rigidity
