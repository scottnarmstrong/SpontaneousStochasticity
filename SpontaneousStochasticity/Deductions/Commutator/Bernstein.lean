module

public import SpontaneousStochasticity.Deductions.Commutator.Bands
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-! # Coordinate derivatives on bounded frequency shells -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open TemperedDistribution LineDeriv
open scoped SchwartzMap RealInnerProductSpace Real

local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

@[expose] def symbol (m ξ : E) : ℂ := (2 * π * Complex.I) * Complex.ofReal ⟪ξ, m⟫

theorem symbol_bound {m ξ : E} (hm : ‖m‖ ≤ 1) {l : ℕ} (h : ξ ∈ shell l) :
    ‖symbol m ξ‖ ≤ 4 * π * (2 : ℝ) ^ l := by
  unfold symbol
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hi := (norm_inner_le_norm (𝕜 := ℝ) ξ m).trans (mul_le_of_le_one_right (norm_nonneg ξ) hm)
  calc
    _ ≤ 2 * π * (2 : ℝ) ^ (l+1) := by
      exact mul_le_mul_of_nonneg_left (hi.trans h.2.le) (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem band_mul_bound (u : L²) (l : ℕ) {a : E → ℂ} {C : ℝ} (_hc : 0 ≤ C)
    (ha : ∀ ξ ∈ shell l, ‖a ξ‖ ≤ C) :
    ∀ᵐ ξ ∂volume, ‖a ξ * (𝓕 (band u l)) ξ‖ ≤ C * ‖(𝓕 (band u l)) ξ‖ := by
  filter_upwards [fourier_band u l] with ξ h
  by_cases hx : ξ ∈ shell l
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ha ξ hx) (norm_nonneg _)
  · simp [h, hx]

theorem derivative_of_symbol {u v : L²} {m : E}
    (hv : (𝓕 v : L²) =ᵐ[volume] fun ξ => symbol m ξ * (𝓕 u) ξ) :
    lineDerivOp m (ι₂ u) = ι₂ v := by
  apply (fourierEquiv ℂ 𝓢'(E, ℂ)).injective
  change 𝓕 (lineDerivOp m (Lp.toTemperedDistribution u)) = 𝓕 (Lp.toTemperedDistribution v)
  rw [TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq]
  ext φ
  have hg : (fun ξ : E => Complex.ofReal ⟪ξ, m⟫).HasTemperateGrowth := by fun_prop
  rw [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [hv] with ξ h
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, h]
  simp only [symbol, smul_eq_mul]
  ring

/-- Bernstein's estimate on a sharp band, including the Fourier normalization. -/
theorem bernstein (u : L²) (l : ℕ) {m : E} (hm : ‖m‖ ≤ 1) :
    ∃ v : L², lineDerivOp m (ι₂ (band u l)) = ι₂ v ∧
      (𝓕 v : L²) =ᵐ[volume] (fun ξ => symbol m ξ * (𝓕 (band u l)) ξ) ∧
      ‖v‖ ≤ 4 * π * (2 : ℝ) ^ l * ‖band u l‖ := by
  have hb := band_mul_bound u l (by positivity : 0 ≤ 4 * π * (2 : ℝ) ^ l)
    (fun _ hx => symbol_bound hm hx)
  have hc : Continuous (symbol m) := by unfold symbol; fun_prop
  have hf := (Lp.memLp (𝓕 (band u l) : L²)).of_le_mul
    (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) hb
  let v : L² := 𝓕⁻ (hf.toLp _)
  have hv : (𝓕 v : L²) =ᵐ[volume] fun ξ => symbol m ξ * (𝓕 (band u l)) ξ := by
    unfold v
    rw [FourierTransform.fourier_fourierInv_eq]
    exact hf.coeFn_toLp
  refine ⟨v, derivative_of_symbol hv, hv, ?_⟩
  rw [← Lp.norm_fourier_eq v, ← Lp.norm_fourier_eq (band u l)]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hv, hb] with ξ hx hy
  rwa [hx]

end

end SpontaneousStochasticity.Deductions.Commutator
