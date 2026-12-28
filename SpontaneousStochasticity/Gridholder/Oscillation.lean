module

public import SpontaneousStochasticity.Classical.CampanatoAverages
public import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.TriadicLattice
import SpontaneousStochasticity.Gridholder.Geometry
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison

/-! # Grid oscillation and its transfer to every center -/

public section

namespace SpontaneousStochasticity.Gridholder

open Homogenization MeasureTheory Real Set
open SpontaneousStochasticity.Classical
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open scoped ENNReal

variable {d : ℕ}

/-- The mesh and window quantifiers of Appendix B, equation (B.1). -/
@[expose] def GridOscillation (m : ℤ) (y : Vec d) (V : Set (Vec d))
    (u : Vec d → ℝ) (α : ℝ) (X : ℕ) (M₀ : ℝ) : Prop :=
  ∀ n : ℤ, n ≤ m - (X : ℤ) → ∀ z ∈ triadicLatticeAt y (3 ^ n),
    z ∈ V → z ∈ openCube y (3 ^ m) → ∀ k : ℤ, n ≤ k → k ≤ m →
      normalizedCubeOscillation (truncatedOpenCube y z (3 ^ m) (3 ^ k)) u ≤
        M₀ * (3 : ℝ) ^ ((k : ℝ) - m + (1 - α) * ((m : ℝ) - n) / 2)

private theorem gridholder_nested_oscillation {y x z : Vec d} {R r : ℝ}
    (hr : 0 < r) (hR : 3 * r ≤ R)
    (hx : x ∈ closure (openCube y R)) (hz : z ∈ closure (openCube y R))
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (openCube y R)))
    (hsub : truncatedOpenCube y x R r ⊆ truncatedOpenCube y z R (3 * r)) :
    normalizedCubeOscillation (truncatedOpenCube y x R r) u ≤
      sqrt ((6 : ℝ) ^ d) * normalizedCubeOscillation (truncatedOpenCube y z R (3 * r)) u := by
  let A := truncatedOpenCube y x R r
  let B := truncatedOpenCube y z R (3 * r)
  have hlo := (truncatedOpenCube_volume_bounds hr (by linarith only [hr, hR]) hx).1
  have hhi := (truncatedOpenCube_volume_bounds (by positivity : 0 < 3 * r) hR hz).2
  have hBfin : volume B < ∞ := hhi.trans_lt ENNReal.ofReal_lt_top
  have hAfin := (measure_mono hsub).trans_lt hBfin
  have hApos : 0 < volume A := (ENNReal.ofReal_pos.mpr (pow_pos (half_pos hr) d)).trans_le hlo
  have hBpos : 0 < volume B := hApos.trans_le (measure_mono hsub)
  have hAr := ENNReal.toReal_pos hApos.ne' hAfin.ne
  have hBr := ENNReal.toReal_pos hBpos.ne' hBfin.ne
  have hlo' := ENNReal.toReal_mono hAfin.ne hlo
  have hhi' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
  rw [ENNReal.toReal_ofReal (pow_nonneg (half_pos hr).le _)] at hlo'
  rw [ENNReal.toReal_ofReal (pow_nonneg (by positivity : 0 ≤ 3 * r) _)] at hhi'
  have hratio : (volume B).toReal / (volume A).toReal ≤ (6 : ℝ) ^ d := by
    refine (div_le_iff₀ hAr).2 (hhi'.trans ?_)
    rw [show 3 * r = 6 * (r / 2) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_left hlo' (by positivity)
  have huB : MemLp u 2 (volume.restrict B) :=
    hu.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have huA : MemLp u 2 (volume.restrict A) :=
    huB.mono_measure (Measure.restrict_mono hsub le_rfl)
  let : IsFiniteMeasure (volume.restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let : IsFiniteMeasure (volume.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hmin := normalizedL2On_sub_average_le_sub_const hApos hAfin.ne
    (huA.integrable one_le_two) huA.integrable_sq (volumeAverage B u)
  have hdiff : MemLp (fun w ↦ u w - volumeAverage B u) 2 (volume.restrict B) :=
    huB.sub (memLp_const _)
  have htransfer := normalizedL2On_le_of_subset hsub hBr hAr hdiff.integrable_sq
  exact hmin.trans (htransfer.trans (mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt hratio) (normalizedL2On_nonneg _ _)))

private theorem gridholder_exponent {m n ℓ : ℤ} {X : ℕ} {α : ℝ} (hα : α ≤ 1)
    (hn : n = min ℓ (m - (X : ℤ))) (hℓ : ℓ ≤ m - 1) :
    ((ℓ + 1 : ℤ) : ℝ) - (m : ℝ) + (1 - α) * ((m : ℝ) - n) / 2 ≤
      1 + (1 - α) * (X : ℝ) / 2 - (1 + α) / 2 * ((m : ℝ) - ℓ) := by
  have hdepth : m - n ≤ m - ℓ + (X : ℤ) := by omega
  have hdepth' : (m : ℝ) - n ≤ (m : ℝ) - ℓ + (X : ℝ) := by exact_mod_cast hdepth
  have hmul := mul_le_mul_of_nonneg_left hdepth' (sub_nonneg.mpr hα)
  push_cast
  linarith only [hmul]

/-- The oscillation bound at every center, including centers on the boundary of the outer cube. -/
theorem gridholder_oscillation_every_centre (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (y : Vec d) (V : Set (Vec d)),
      (V = openCube y (3 ^ (m - 1)) ∨ V = closure (openCube y (3 ^ m))) →
      ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (openCube y (3 ^ m))) →
      ∀ α : ℝ, α ∈ Ioo 0 1 → ∀ (X : ℕ) (M₀ : ℝ), 0 ≤ M₀ →
      GridOscillation m y V u α X M₀ →
      ∀ x ∈ V, ∀ ℓ : ℤ, ℓ ≤ m - 1 →
        normalizedCubeOscillation (truncatedOpenCube y x (3 ^ m) (3 ^ ℓ)) u ≤
          C * M₀ * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) *
            (3 : ℝ) ^ (-(1 + α) / 2 * ((m : ℝ) - ℓ)) := by
  let K := sqrt ((6 : ℝ) ^ d)
  have hK : 0 < K := sqrt_pos.2 (by positivity)
  refine ⟨3 * K, by positivity, ?_⟩
  intro m y V hV u hu α hα X M₀ hM hgrid x hx ℓ hℓ
  let n := min ℓ (m - (X : ℤ))
  have hn : n ≤ ℓ := min_le_left _ _
  obtain ⟨z, hzG, hzV, hzQ, _, hsub⟩ := gridholder_round hV hx hn hℓ
  have hscale : (3 : ℝ) ^ (ℓ + 1) = 3 * (3 : ℝ) ^ ℓ := by
    rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
  have hcmp := gridholder_nested_oscillation (u := u) (r := (3 : ℝ) ^ ℓ) (by positivity)
    (by rw [← hscale]; exact zpow_le_zpow_right₀ (by norm_num) (by omega))
    (gridholder_region_subset hV hx) (subset_closure hzQ) hu (by rwa [← hscale])
  rw [← hscale] at hcmp
  have hb := hgrid n (min_le_right _ _) z hzG hzV hzQ (ℓ + 1) (by omega) (by omega)
  have he := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    (gridholder_exponent hα.2.le (rfl : n = min ℓ (m - (X : ℤ))) hℓ)
  refine hcmp.trans ((mul_le_mul_of_nonneg_left hb hK.le).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hM) hK.le).trans_eq ?_
  rw [show 1 + (1 - α) * (X : ℝ) / 2 - (1 + α) / 2 * ((m : ℝ) - ℓ) =
    (1 + (1 - α) * (X : ℝ) / 2) + (-(1 + α) / 2 * ((m : ℝ) - ℓ)) by ring,
    rpow_add (by norm_num : (0 : ℝ) < 3) (1 + (1 - α) * (X : ℝ) / 2),
    rpow_add (by norm_num : (0 : ℝ) < 3) 1, rpow_one]
  ring

end SpontaneousStochasticity.Gridholder
