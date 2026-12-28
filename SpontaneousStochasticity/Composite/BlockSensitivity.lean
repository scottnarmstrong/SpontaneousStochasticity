module

public import Algsuperdiff.Section24.Sensitivity.Vocabulary
import Algsuperdiff.Frozen.Section24.ResponseJSensitivityUnconditional

/-! # The four-term response sensitivity estimate in tile normalization -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Section24 Homogenization Homogenization.Book.Ch02

/-- At the index of the block argument, keep the cutoff scalar as the
comparison scalar in the sensitivity estimate. The normalization of the
perturbation, derivatives, and inverse ellipticity then gives exactly the
same four terms as dividing the coefficients by the cutoff scalar first. -/
theorem block_unitCube_response_sensitivity {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoeffOn (cubeDomain (originCube d 0)))
      (h : UnitCubeSkewW2Infinity d) (σ : {v : ℝ // 0 < v}) (e : Vec d),
        vecNorm e = 1 →
        let L := σ.1 * (unitCubeLambda (1 / 512) (.finite 2) a)⁻¹
        let H := σ.1⁻¹ * h.gradientW1Infinity
        let K := σ.1⁻¹ * h.valueL2
        let E := unitCubeHomogenizationError (1 / 512) (.finite 2) (.finite 2)
          a (scalarMatrix σ.1)
        responseJ (cubeDomain (originCube d 0))
            (perturbCoeffOn (cubeDomain (originCube d 0)) a h.toLInfSkewMatrixFieldOn 1)
            ((Real.sqrt σ.1)⁻¹ • e) (Real.sqrt σ.1 • e)
          ≤ C * Real.rpow (1 + H * L) (1 / 255) * E ^ 2 +
            C * Real.rpow (1 + H * L) (1 / 255) * (L * K ^ 2) +
            C * H ^ 2 + C * min 1 (H * L) ^ 2 := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hresp⟩ := responseJ_sensitivity_unconditional hd
  refine ⟨C, hC, ?_⟩
  intro a h σ e he L H K E
  have hb := hresp a h (1 / 512) (1 / 512) 1 σ.1 e
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ.2 he
  have hL : H * L = h.gradientW1Infinity * (unitCubeLambda (1 / 512) (.finite 2) a)⁻¹ := by
    dsimp only [L, H]
    field_simp [σ.2.ne']
  have hK : L * K ^ 2 =
      σ.1 * (unitCubeLambda (1 / 512) (.finite 2) a)⁻¹ * (σ.1⁻¹ ^ 2 * h.valueL2 ^ 2) := by
    dsimp only [L, K]
    rw [mul_pow]
  have hH : H ^ 2 = σ.1⁻¹ ^ 2 * h.gradientW1Infinity ^ 2 := mul_pow _ _ _
  rw [hL, hK, hH]
  norm_num only [one_mul, inv_one, one_pow, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero, show (2 * (1 / 512) / (1 - 2 * (1 / 512)) : ℝ) = 1 / 255 by norm_num] at hb
  change _ ≤ _ + _ + _ + _ at hb
  change _ ≤ _ + _ + _ + _
  have hid : scalarMatrix σ.1 = σ.1 • (1 : Mat d) := rfl
  dsimp only [E]
  rw [hid]
  refine hb.trans_eq ?_
  ring

end SpontaneousStochasticity.Composite
