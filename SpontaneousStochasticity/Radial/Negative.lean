module

public import SpontaneousStochasticity.Radial.Proposition221
public import SpontaneousStochasticity.Radial.Defect
import SpontaneousStochasticity.Radial.Energy

/-! # The normalized negative comparison on centered cubes -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory FractionalNecas
open scoped ENNReal

/-- The budget from the radial comparison, expressed on the parent cube in
its centered coordinates. -/
@[expose] noncomputable def radialComparisonBudget {d : ℕ} [NeZero d] (k : ℤ)
    (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain (originCube d k)))
    (ν σ : ℝ) (w : H1Function (openCubeSet (originCube d k))) (g : Vec d → Vec d) : ℝ≥0∞ :=
  let Q := originCube d k
  let E := ENNReal.ofReal (Book.Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
    (rootPointwiseCoeffFamily Q a) (scalarMatrix σ))
  E * ((ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) *
      eLpNorm (fun x => HilbertVec.ofVec (w.grad x)) 2 (normalizedCubeMeasure Q)) +
    (1 + E ^ 2) * (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal (Real.rpow 3 (3 / 8 * (k : ℝ))) *
      cubeEuclideanWspESeminorm Q ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g

private theorem radial_inverse_scalar_energy {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) :
    (ENNReal.ofReal σ)⁻¹ * (ENNReal.ofReal σ) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal ν) ^ (1 / 2 : ℝ) = (ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) := by
  have hσE := ENNReal.ofReal_ne_zero_iff.mpr hσ
  rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hσE ENNReal.ofReal_ne_top,
    show (-1 : ℝ) + 1 / 2 = -(1 / 2) by norm_num, ENNReal.rpow_neg,
    ← ENNReal.inv_rpow, mul_comm, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ← ENNReal.ofReal_inv_of_pos hσ, ← ENNReal.ofReal_mul hν]
  simp only [div_eq_mul_inv]

private theorem radial_scaled_force_le (C D E σ W H : ℝ≥0∞) :
    σ * (C * (1 + (D * E) ^ 2) * W * H) ≤
      (C * (1 + D ^ 2)) * ((1 + E ^ 2) * σ * W * H) := by
  rw [mul_pow]
  calc
    _ = C * (1 + D ^ 2 * E ^ 2) * (σ * W * H) := by ac_rfl
    _ ≤ C * ((1 + D ^ 2) * (1 + E ^ 2)) * (σ * W * H) := by
      gcongr
      rw [mul_add, add_mul, one_mul, mul_one, add_mul, one_mul]
      calc
        _ ≤ (1 + D ^ 2) + D ^ 2 * E ^ 2 := by gcongr; exact le_self_add
        _ ≤ _ := by gcongr; exact le_add_left (le_refl _)
    _ = _ := by ac_rfl

/-- The estimate in centered coordinates for any coefficient with symmetric part
νI. The gradient dual has mean-free tests and the flux dual has full tests. -/
theorem exists_radial_negative_centered (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (k : ℤ) (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain (originCube d k)))
        (ν σ : ℝ), 0 < ν → 0 < σ →
        (∀ᵐ x ∂normalizedCubeMeasure (originCube d k), symmPart (a.toCoeffField x) = scalarMatrix ν) →
        ∀ (g : Vec d → Vec d),
        MemCubeEuclideanFullWsp (originCube d k) ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g →
        ∀ w v : H1Function (openCubeSet (originCube d k)),
        IsForcedEquation (originCube d k) a w g →
        IsScalarForcedEquation (originCube d k) σ v g →
        HasH10Difference (originCube d k) w v →
        let r := (3 : ℝ) ^ k
        (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal (Real.rpow 3 (-(1 / 8 : ℝ) * (k : ℝ))) *
            (ENNReal.ofReal σ * necasCubeMeanFreeDualENorm necasOrder 0 r
              (fun x => w.grad x - v.grad x) +
              necasCubeFullDualENorm necasOrder 0 r
                (fun x => matVecMul (a.toCoeffField x) (w.grad x) - σ • v.grad x)) ≤
          C * radialComparisonBudget k a ν σ w g := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hABK⟩ := exists_radial_ABK_prop221 d hd
  obtain ⟨J, hJ, henergy⟩ := exists_radial_energy_aggregation_constant
  let s₁ : FractionalOrder := ⟨1 / 16, by norm_num, by norm_num⟩
  let s₀ : FractionalOrder := ⟨1 / 32, by norm_num, by norm_num⟩
  let s₂ : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
  let s := necasOrder
  let D₁ := ENNReal.ofReal (Real.rpow 3 s₁.1)
  let D₀ := ENNReal.ofReal (Real.rpow 3 s₀.1)
  let K₁ := C * (ENNReal.ofReal s.1)⁻¹ * D₁ * J
  let K₂ := C * (ENNReal.ofReal s.1) ^ (-(9 / 2 : ℝ)) * (ENNReal.ofReal (s₂.1 - s.1))⁻¹
  have hs : 0 < s.1 := s.2.1
  have hgap : 0 < s₂.1 - s.1 := by change 0 < (3 / 8 : ℝ) - 1 / 8; norm_num
  have hK₁ : K₁ < ∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC
      (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hs))) ENNReal.ofReal_lt_top) hJ
  have hK₂ : K₂ < ∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hC (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hs)
      ENNReal.ofReal_ne_top))) (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hgap))
  let K := K₁ + K₂ * (1 + D₀ ^ 2)
  have hK : K < ∞ := ENNReal.add_lt_top.mpr ⟨hK₁, ENNReal.mul_lt_top hK₂ (by finiteness)⟩
  refine ⟨K, hK, ?_⟩
  intro k a ν σ hν hσ hsym g hg w v hw hv htrace
  let Q := originCube d k
  let E := ENNReal.ofReal (Book.Ch02.HomogenizationErrorOnCube Q s₀.1 .infinity (.finite 2)
    (rootPointwiseCoeffFamily Q a) (scalarMatrix σ))
  let L := eLpNorm (fun x => HilbertVec.ofVec (w.grad x)) 2 (normalizedCubeMeasure Q)
  let W := ENNReal.ofReal (Real.rpow 3 (s₂.1 * (k : ℝ)))
  let H := cubeEuclideanWspESeminorm Q s₂ FiniteLpExponent.two g
  let S := ENNReal.ofReal σ
  have hshift : ENNReal.ofReal (Real.rpow 3 (s₂.1 * ((k - 1 : ℤ) : ℝ))) ≤ W := by
    apply ENNReal.ofReal_le_ofReal
    change (3 : ℝ) ^ (s₂.1 * ((k - 1 : ℤ) : ℝ)) ≤ (3 : ℝ) ^ (s₂.1 * (k : ℝ))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast sub_le_self k (by norm_num)) s₂.2.1.le
  have he := henergy d Q (k - 1) (by change k - 1 ≤ k; omega) a w
  rw [radial_local_energy_eq_gradient Q a w hν.le hsym] at he
  have ⟨hD₁, hD₀⟩ := radial_truncated_defects_le Q a σ hσ
  have h := hABK k a σ hσ g hg w v hw hv htrace
  have hhalf : fractionalOrderHalf s₁ = s₀ := by
    apply Subtype.ext
    change (1 / 16 : ℝ) / 2 = 1 / 32
    norm_num
  change Book.Ch02.parentTruncatedHomogenizationErrorInfinityOneScalar Q (k - 1) _ a σ hσ s₁ ≤ D₁ * E at hD₁
  change Book.Ch02.parentTruncatedHomogenizationErrorInfinityTwoScalar Q (k - 1) _ a σ hσ s₀ ≤ D₀ * E at hD₀
  change weightedLocalSymmetricEnergyLp Q (k - 1) _ a w s₁ necasOrder FiniteLpExponent.two =
    J * ((ENNReal.ofReal ν) ^ (1 / 2 : ℝ) * L) at he
  dsimp only at h
  rw [he, hhalf] at h
  have h' := mul_le_mul_right h S⁻¹
  rw [mul_add S⁻¹] at h'
  refine (le_trans ?_ h').trans ?_
  · rw [mul_assoc]
    exact le_rfl
  · dsimp only [radialComparisonBudget]
    rw [mul_add K]
    apply add_le_add
    · calc
        _ ≤ S⁻¹ * (C * (ENNReal.ofReal s.1)⁻¹ * S ^ (1 / 2 : ℝ) * (D₁ * E) *
              (J * ((ENNReal.ofReal ν) ^ (1 / 2 : ℝ) * L))) := by
          gcongr
        _ = K₁ * (E * ((ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) * L)) := by
          rw [← radial_inverse_scalar_energy hν.le hσ]
          dsimp only [K₁, S]
          ac_rfl
        _ ≤ _ := mul_le_mul_left (le_add_right (le_refl K₁)) _
    · calc
        _ ≤ S⁻¹ * (K₂ * (1 + (D₀ * E) ^ 2) * W * H) := by
          gcongr
        _ ≤ (K₂ * (1 + D₀ ^ 2)) * ((1 + E ^ 2) * S⁻¹ * W * H) := radial_scaled_force_le ..
        _ ≤ _ := mul_le_mul_left (le_add_left (le_refl (K₂ * (1 + D₀ ^ 2)))) _

end SpontaneousStochasticity.Radial
