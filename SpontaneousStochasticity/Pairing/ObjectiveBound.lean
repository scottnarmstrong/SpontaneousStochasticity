module

public import SpontaneousStochasticity.Pairing.Basic
public import Homogenization.Sobolev.L2Ambient
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.PotentialSolenoidalL2

/-! # The objective is bounded by the product of the gradient norms -/

public section

namespace SpontaneousStochasticity.Pairing

open Homogenization MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {Q U : Set (Vec d)}

private theorem abs_integral_pairing_weighted_vecDot_le
    {f g : Vec d → Vec d} (hf : MemVectorL2 U f) (hg : MemVectorL2 U g)
    {φ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ (volume.restrict U))
    {M : ℝ} (hφ : ∀ᵐ x ∂volume.restrict U, |φ x| ≤ M) :
    |∫ x in U, φ x * vecDot (f x) (g x)| ≤
      M * ‖toHilbertVectorL2OfVecField hf‖ * ‖toHilbertVectorL2OfVecField hg‖ := by
  let F := fun x => φ x • f x
  have hφb : ∀ᵐ x ∂volume.restrict U, ‖φ x‖ ≤ M :=
    hφ.mono fun x hx => (Real.norm_eq_abs (φ x)).symm ▸ hx
  have hF : MemVectorL2 U F :=
    (memLp_top_of_bound hφm M hφb).smul (r := 2) hf
  have hnorm : ‖toHilbertVectorL2OfVecField hF‖ ≤ M * ‖toHilbertVectorL2OfVecField hf‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hφb, coeFn_toHilbertVectorL2OfVecField hF,
      coeFn_toHilbertVectorL2OfVecField hf] with x hx hxe hxf
    rw [hxe, hxf]
    change ‖HilbertVec.ofVec (φ x • f x)‖ ≤ M * ‖HilbertVec.ofVec (f x)‖
    rw [show HilbertVec.ofVec (φ x • f x) = φ x • HilbertVec.ofVec (f x) from rfl, norm_smul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have he : (∫ x in U, φ x * vecDot (f x) (g x)) =
      ∫ x in U, vecDot (F x) (g x) :=
    integral_congr_ae (Eventually.of_forall fun x => (vecDot_smul_left _ _ _).symm)
  rw [he, ← inner_toHilbertVectorL2OfVecField_eq_integral hF hg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

/-- The restriction to the inner cube can only decrease the norm bound for the
weighted gradient pairing. -/
theorem abs_setIntegral_pairing_grad_le (hQ : MeasurableSet Q) (hQU : Q ⊆ U)
    (u v : H1Function U) {φ : Vec d → ℝ} (hφm : Continuous φ)
    {M : ℝ} (hM : 0 ≤ M) (hφ : ∀ x ∈ Q, |φ x| ≤ M) :
    |∫ x in Q, φ x * vecDot (u.grad x) (v.grad x)| ≤
      M * ‖u.gradToHilbertVectorL2‖ * ‖v.gradToHilbertVectorL2‖ := by
  classical
  have hI : Measurable (Q.indicator φ) := hφm.measurable.indicator hQ
  have hb (x : Vec d) : |Q.indicator φ x| ≤ M := by
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx]
      exact hφ x hx
    · rw [indicator_of_notMem hx, abs_zero]
      exact hM
  have he : (∫ x in U, Q.indicator φ x * vecDot (u.grad x) (v.grad x)) =
      ∫ x in Q, φ x * vecDot (u.grad x) (v.grad x) := by
    have hp : (fun x => Q.indicator φ x * vecDot (u.grad x) (v.grad x)) =
        Q.indicator (fun x => φ x * vecDot (u.grad x) (v.grad x)) := by
      funext x
      by_cases hx : x ∈ Q <;> simp [hx]
    rw [hp, integral_indicator hQ, Measure.restrict_restrict hQ, inter_eq_left.mpr hQU]
  rw [← he]
  exact abs_integral_pairing_weighted_vecDot_le u.grad_memVectorL2 v.grad_memVectorL2
    hI.aestronglyMeasurable (Eventually.of_forall hb)

/-- The normalized admissible test costs at most one in the gradient-pairing bound. -/
theorem localPairingObjective_le_gradNorms (r : ℤ) (ν s : ℝ)
    (hν : 0 ≤ ν) (hs : 0 < s) (z : Vec d)
    (φ : localPairingTests r (openCube z ((3 : ℝ) ^ r)))
    (u v : H1Function (openCube z ((3 : ℝ) ^ (r + 1)))) :
    localPairingObjective ν s (openCube z ((3 : ℝ) ^ r)) φ.1 u v ≤
      ENNReal.ofReal ((ν / s) * (((3 : ℝ) ^ r) ^ d)⁻¹ *
        ‖u.gradToHilbertVectorL2‖ * ‖v.gradToHilbertVectorL2‖) := by
  let Q := openCube z ((3 : ℝ) ^ r)
  have hQ : MeasurableSet Q := MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioo
  have hQU : Q ⊆ openCube z ((3 : ℝ) ^ (r + 1)) := by
    rw [show Q = Metric.ball z (((3 : ℝ) ^ r) / 2) from
      Classical.openCube_eq_supBall z (by positivity), Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  obtain ⟨ψ, hψ, hψφ⟩ := φ.2
  have hb (x : Vec d) : |ψ x| ≤ 1 := by
    have hψ₀ : (⨆ y : Vec d, ENNReal.ofReal |ψ y|) ≤ 1 :=
      (le_add_right (le_refl (_ : ℝ≥0∞))).trans hψ.2.2.2
    have hh := (le_iSup (fun y : Vec d => ENNReal.ofReal |ψ y|) x).trans hψ₀
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hh
  have hp := abs_setIntegral_pairing_grad_le hQ hQU u v hψ.1.continuous zero_le_one (fun x _ => hb x)
  have he : (∫ x in Q, pairingTestExtension φ.1 x * vecDot (u.grad x) (v.grad x)) =
      ∫ x in Q, ψ x * vecDot (u.grad x) (v.grad x) := by
    classical
    apply setIntegral_congr_fun hQ
    intro x hx
    change pairingTestExtension φ.1 x * vecDot (u.grad x) (v.grad x) =
      ψ x * vecDot (u.grad x) (v.grad x)
    rw [pairingTestExtension, dite_eq_left (subset_closure hx), hψφ]
  have hvol : (volume Q).toReal = ((3 : ℝ) ^ r) ^ d := by
    rw [Classical.volume_openCube_side z (by positivity), ENNReal.toReal_ofReal (by positivity)]
  unfold localPairingObjective
  change ENNReal.ofReal ((ν / s) * |(volume Q).toReal⁻¹ * _|) ≤ _
  rw [he, hvol, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (((3 : ℝ) ^ r) ^ d)⁻¹)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc, mul_assoc]
  simpa only [one_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left hp (show 0 ≤ (ν / s) * (((3 : ℝ) ^ r) ^ d)⁻¹ from by positivity)

end SpontaneousStochasticity.Pairing
