module

public import SpontaneousStochasticity.Newton.NewtonianField
public import Algsuperdiff.Section5.Support.HolderGauge
import SpontaneousStochasticity.ABKHomogenization.Forcing
import SpontaneousStochasticity.Trace.Density
import Homogenization.Sobolev.Foundations.CoerciveH10
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.SmoothLimit
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # The Newtonian load tested against every zero-trace Sobolev function -/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter WithLp
open Algsuperdiff.Section5.Support
open scoped ENNReal Topology

variable {d : ℕ}

private theorem localexit_fderiv_eq_dot (u : Vec d → ℝ) (x v : Vec d) :
    fderiv ℝ u x v = vecDot v (fun i => fderiv ℝ u x (basisVec i)) := by
  have he : (∑ i : Fin d, v i • basisVec i) = v := by
    ext j
    simp [Finset.sum_apply, basisVec_apply, mul_ite]
  conv_lhs => rw [← he]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, vecDot]

private theorem localexit_integral_divergence {Q : Set (Vec d)} (hQ : IsOpen Q)
    {g : Vec d → Vec d} {b : Vec d → ℝ} (hg : MemVectorL2 Q g) (hb : MemScalarL2 Q b)
    (hdiv : ∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ x in Q, fderiv ℝ φ x (g x)) = -(∫ x in Q, b x * φ x))
    (φ : H10Function Q) :
    (∫ x in Q, b x * φ.toH1Function.toFun x) =
      -(∫ x in Q, vecDot (g x) (φ.toH1Function.grad x)) := by
  let ψ := φ.approx
  let ψH (n : ℕ) := H1Function.ofContDiff hQ
    ((φ.approx_smooth n).of_le (by simp)) (φ.approx_hasCompactSupport n)
  have hg' (i : Fin d) : MemScalarL2 Q (fun x => g x i) :=
    hg.continuousLinearMap_comp (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
  have hψ (n : ℕ) : MemScalarL2 Q (ψ n) := (ψH n).memL2
  have hψg (i : Fin d) (n : ℕ) :
      MemScalarL2 Q (fun x => fderiv ℝ (ψ n) x (basisVec i)) := (ψH n).gradMemL2 i
  have hφ := φ.toH1Function.memL2
  have hconv := tendsto_integral_mul_of_tendsto_toScalarL2 hb hψ hφ
    (tendsto_toScalarL2_of_tendsto_eLpNorm hψ hφ φ.tendsto_approx)
  have hconvG (i : Fin d) := tendsto_integral_mul_of_tendsto_toScalarL2 (hg' i) (hψg i)
    (φ.toH1Function.gradMemL2 i) (tendsto_toScalarL2_of_tendsto_eLpNorm (hψg i)
      (φ.toH1Function.gradMemL2 i) (φ.tendsto_approx_grad i))
  have hl (n : ℕ) : (∫ x in Q, b x * ψ n x) =
      -(∑ i : Fin d, ∫ x in Q, g x i * fderiv ℝ (ψ n) x (basisVec i)) := by
    have h := hdiv (ψ n) ((φ.approx_smooth n).of_le (by simp))
      (φ.approx_hasCompactSupport n) (φ.approx_support_subset n)
    have he (x : Vec d) : fderiv ℝ (ψ n) x (g x) =
        ∑ i : Fin d, g x i * fderiv ℝ (ψ n) x (basisVec i) :=
      localexit_fderiv_eq_dot (ψ n) x (g x)
    simp_rw [he] at h
    rw [integral_finsetSum Finset.univ (f := fun i x => g x i * fderiv ℝ (ψ n) x (basisVec i))
      (fun i _ => (hg' i).integrable_mul (hψg i n))] at h
    linarith only [h]
  rw [show (∫ x in Q, vecDot (g x) (φ.toH1Function.grad x)) =
      ∑ i : Fin d, ∫ x in Q, g x i * φ.toH1Function.grad x i from
    integral_finsetSum _ (fun i _ => (hg' i).integrable_mul (φ.toH1Function.gradMemL2 i))]
  have hsum := (tendsto_finsetSum (s := Finset.univ) fun i _ => hconvG i).neg
  exact tendsto_nhds_unique hconv (hsum.congr fun n => (hl n).symm)

/-- A bounded scalar load on a unit cube has a divergence lift with a
dimension-only half-Hölder seminorm bound, including the weak sign on (H^1_0). -/
theorem localexit_newtonLift (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (b : Vec d → ℝ),
      let Q := openCube y 1
      MemLp b ⊤ (volume.restrict Q) →
      ∃ g : Vec d → Vec d, MemVectorL2 Q g ∧
        holderSeminormOn Q (1 / 2) g ≤
          ENNReal.ofReal (C * lpNorm b ⊤ (volume.restrict Q)) ∧
        ∀ φ : H10Function Q,
          (∫ x in Q, b x * φ.toH1Function.toFun x) =
            -(∫ x in Q, vecDot (g x) (φ.toH1Function.grad x)) := by
  obtain ⟨C₀, hC₀, hnewt⟩ := Newton.newtonian_field d hd
  let C := Real.sqrt (Real.sqrt d) * (C₀ / (1 - 1 / 2))
  have hD : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hC : 0 < C := mul_pos
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hD)) (div_pos hC₀ (by norm_num))
  refine ⟨C, hC, ?_⟩
  intro y b Q hb
  have hQ := Trace.trace_openCube_domain y 1
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  let g := fun x => (HilbertVec.continuousLinearEquivVec d) (Newton.newtonField y 1 b x)
  have hh := hnewt y 0 b
  simp only [zpow_zero, Int.cast_zero, mul_zero, Real.rpow_zero, one_mul] at hh
  obtain ⟨hdiv, hg, _, hhol⟩ := hh hb
  have hg' : MemVectorL2 Q g := (hg.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top))
    |>.continuousLinearMap_comp (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  refine ⟨g, hg', ?_, localexit_integral_divergence hQ.isOpen hg' (hb.mono_exponent le_top) hdiv⟩
  let B := lpNorm b ⊤ (volume.restrict Q)
  have hB : 0 ≤ B := lpNorm_nonneg
  apply (holderSeminormOn_le_ofReal_iff (mul_nonneg hC.le hB)).mpr
  rw [show C * B = Real.sqrt (Real.sqrt d) * (C₀ / (1 - 1 / 2) * B) by unfold C; ring]
  apply ABKHomogenization.abk_halfHolderBound_of_euclidean (mul_nonneg
    (div_nonneg hC₀.le (by norm_num)) hB)
  intro x hx z hz
  have hh := hhol (1 / 2) (by norm_num) (by norm_num) x (subset_closure hx) z (subset_closure hz)
  rw [Real.sqrt_eq_rpow]
  change ‖Newton.newtonField y 1 b x - Newton.newtonField y 1 b z‖ ≤
    C₀ / (1 - 1 / 2) * B * ‖(toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ ^ (1 / 2 : ℝ)
  simpa only [mul_one] using hh

end SpontaneousStochasticity.Localexit
