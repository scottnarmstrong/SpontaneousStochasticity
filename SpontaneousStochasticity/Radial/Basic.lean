module

public import SpontaneousStochasticity.Radial.Negative
import SpontaneousStochasticity.FractionalNecas.Estimate
import SpontaneousStochasticity.BlockDuality.OpenCube
import Homogenization.Book.Ch03.ABK26.FluxComparisonDefinitions
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport

/-! # The potential estimate from the mean-free gradient comparison -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory FractionalNecas
open scoped ENNReal

private theorem radial_normalized_congr {d : ℕ} (k : ℤ) {E : Type*} {f g : Vec d → E}
    (h : f =ᵐ[volumeMeasureOn (openCubeSet (originCube d k))] g) :
    f =ᵐ[normalizedCubeMeasure (originCube d k)] g := by
  rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  exact Measure.ae_smul_measure h (ENNReal.ofReal (cubeVolume (originCube d k))⁻¹)

private theorem exists_radial_centered_necas (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (k : ℤ) (w v : H1Function (openCubeSet (originCube d k))),
      HasCenteredCubeH10Difference k w v →
      (ENNReal.ofReal ((3 : ℝ) ^ k))⁻¹ *
          eLpNorm (fun x => w.toFun x - v.toFun x) 2 (normalizedCubeMeasure (originCube d k)) ≤
        C * (ENNReal.ofReal (Real.rpow 3 (-(1 / 8 : ℝ) * (k : ℝ))) *
          necasCubeMeanFreeDualENorm necasOrder 0 ((3 : ℝ) ^ k) (fun x => w.grad x - v.grad x)) := by
  obtain ⟨C, _, hCfin, hC⟩ := exists_necas_openCube_inv_mul_l2_le_gradient_dual d
  refine ⟨C, hCfin, ?_⟩
  intro k w v htrace
  let r := (3 : ℝ) ^ k
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨u, hu⟩ := htrace
  have hu'' := Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq
    (isOpen_openCubeSet (originCube d k)) (u := u.toH1Function) (v := w - v) (by
      simpa only [H1Function.sub_toFun] using hu)
  have hgrad : u.toH1Function.grad =ᵐ[normalizedCubeMeasure (originCube d k)]
      fun x => w.grad x - v.grad x :=
    radial_normalized_congr k (by simpa only [H1Function.sub_grad] using hu'')
  have hfun := radial_normalized_congr k hu
  have hcast : ∀ (U V : Set (Vec d)) (h : V = U) (t : H10Function U),
      (h.symm ▸ t : H10Function V).toH1Function.toFun = t.toH1Function.toFun ∧
      (h.symm ▸ t : H10Function V).toH1Function.grad = t.toH1Function.grad := by
    intro U V h t
    cases h
    exact ⟨rfl, rfl⟩
  let U := (BlockDuality.block_openCube_origin k).symm ▸ u
  have h := hC 0 r hr U
  rw [(hcast _ _ (BlockDuality.block_openCube_origin k) u).1,
    (hcast _ _ (BlockDuality.block_openCube_origin k) u).2,
    ← radial_normalized_origin_eq, eLpNorm_congr_ae hfun] at h
  have hdual : necasCubeMeanFreeDualENorm necasOrder 0 r u.toH1Function.grad =
      necasCubeMeanFreeDualENorm necasOrder 0 r (fun x => w.grad x - v.grad x) := by
    rw [necas_cube_meanFree_dual_eq_smooth_sup _ _ hr, necas_cube_meanFree_dual_eq_smooth_sup _ _ hr]
    congr 1
    funext g
    congr 2
    apply integral_congr_ae
    rw [radial_normalized_origin_eq] at hgrad
    filter_upwards [hgrad] with x hx
    rw [hx]
  have hscale : (ENNReal.ofReal r) ^ (-(1 / 8 : ℝ)) =
      ENNReal.ofReal (Real.rpow 3 (-(1 / 8 : ℝ) * (k : ℝ))) := by
    rw [ENNReal.ofReal_rpow_of_pos hr]
    change ENNReal.ofReal (((3 : ℝ) ^ k) ^ (-(1 / 8 : ℝ))) =
      ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 8 : ℝ) * (k : ℝ)))
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (k : ℝ) (-(1 / 8 : ℝ))]
  rw [hdual, hscale] at h
  exact h

/-- The normalized centered-cube potential comparison, using the
zero-trace fractional Nečas estimate at order 1/8. -/
theorem exists_radial_basic_centered (d : ℕ) (hd : 2 ≤ d) :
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
        (ENNReal.ofReal ((3 : ℝ) ^ k))⁻¹ *
            eLpNorm (fun x => w.toFun x - v.toFun x) 2 (normalizedCubeMeasure (originCube d k)) ≤
          C * radialComparisonBudget k a ν σ w g := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA, hnecas⟩ := exists_radial_centered_necas d
  obtain ⟨B, hB, hnegative⟩ := exists_radial_negative_centered d hd
  refine ⟨A * B, ENNReal.mul_lt_top hA hB, ?_⟩
  intro k a ν σ hν hσ hsym g hg w v hw hv htrace
  have hn := hnegative k a ν σ hν hσ hsym g hg w v hw hv htrace
  let G := necasCubeMeanFreeDualENorm necasOrder 0 ((3 : ℝ) ^ k) (fun x => w.grad x - v.grad x)
  let W := ENNReal.ofReal (Real.rpow 3 (-(1 / 8 : ℝ) * (k : ℝ)))
  let S := ENNReal.ofReal σ
  have hcancel : S⁻¹ * W * (S * G) = W * G := by
    calc
      _ = (S⁻¹ * S) * (W * G) := by ac_rfl
      _ = _ := by
        rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hσ) ENNReal.ofReal_ne_top, one_mul]
  have hG : W * G ≤ B * radialComparisonBudget k a ν σ w g := by
    rw [← hcancel]
    exact (mul_le_mul_right (le_add_right (le_refl (S * G))) _).trans hn
  refine (hnecas k w v htrace).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right hG A

end SpontaneousStochasticity.Radial
