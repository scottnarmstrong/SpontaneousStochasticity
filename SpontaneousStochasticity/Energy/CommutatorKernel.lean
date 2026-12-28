module

public import SpontaneousStochasticity.Energy.CommutatorBound
public import SpontaneousStochasticity.Energy.KernelSupport
public import SpontaneousStochasticity.Energy.KernelTest

/-! # The good-cube commutator with the mass-one kernel -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Radial MeasureTheory Algsuperdiff.Section4.Support
open scoped Matrix.Norms.Elementwise

/-- The order-one derivative bound on the signed coefficient gives the
mollified commutator estimate. -/
theorem block_commutator_kernel (d : ℕ) {ζ : Vec d → ℝ}
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ)
    (hs : tsupport ζ ⊆ {y | euclideanNorm y < (1 / 2 : ℝ)}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ)
      (w : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ m))) {B : Vec d → Mat d},
      ContDiff ℝ 1 B → ∀ {η : ℝ}, 0 ≤ η →
      (∀ i j x, x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ m) →
        ‖fderiv ℝ (fun y => B y i j) x‖ ≤ ((d : ℝ) * η) / ((3 : ℝ) ^ m)) →
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
      ‖∫ x in Q, radialMollifier ζ m (-x) • HilbertVec.ofVec (matVecMul (B x - B 0) (w.grad x))‖ ≤
        C * (η * ((3 : ℝ) ^ (-m) * normalizedL2On Q (fun x => w x - volumeAverage Q w.toFun))) := by
  obtain ⟨C, hC, HC⟩ := block_mollifier_test ζ hζ hcs hs
  refine ⟨C * (2 * ((d : ℝ) + 1) ^ 3), by positivity, ?_⟩
  intro m w B hB η hη hder Q
  obtain ⟨K, _, hLip, ht, _⟩ := HC m
  let r := (3 : ℝ) ^ m
  let k := fun x => radialMollifier ζ m (-x)
  let φ : Vec d → ℝ := fun x => C⁻¹ * ζ (r⁻¹ • (-x))
  have hr : 0 < r := by dsimp only [r]; positivity
  have he (x : Vec d) : k x = (C * (r ^ d)⁻¹) * φ x := by
    change (r ^ d)⁻¹ * ζ (r⁻¹ • (-x)) = (C * (r ^ d)⁻¹) * (C⁻¹ * ζ (r⁻¹ • (-x)))
    field_simp
  have hφ (x : Vec d) : φ x = (r ^ d * C⁻¹) * k x := by
    rw [he]
    have hn : r ^ d ≠ 0 := (pow_pos hr d).ne'
    field_simp
  obtain ⟨hk, hkc, hks⟩ := block_mollifier_origin_support m hζ hcs hs
  have hφc : ContDiff ℝ (⊤ : ℕ∞) φ := by
    rw [show φ = fun x => (r ^ d * C⁻¹) * k x from funext hφ]
    exact contDiff_const.mul hk
  have hφcs : HasCompactSupport φ := by
    rw [show φ = fun x => (r ^ d * C⁻¹) * k x from funext hφ]
    exact hkc.mul_left
  have hφs : tsupport φ ⊆ Q := by
    apply subset_trans _ hks
    rw [show φ = (fun _ => r ^ d * C⁻¹) * k from funext hφ]
    exact tsupport_mul_subset_right
  have hb := block_commutator_scaled m w hB hφc hφcs hφs hLip ht
    (mul_nonneg (Nat.cast_nonneg _) hη) hder
  let W := fun x => HilbertVec.ofVec (matVecMul (B x - B 0) (w.grad x))
  let I := ∫ x in Q, φ x • W x
  have hread :
      (∫ x in Q, k x • W x) = C • ((r ^ d)⁻¹ • I) := by
    simp_rw [he, ← smul_smul, integral_smul]
    rw [smul_smul]
  change ‖∫ x in Q, k x • W x‖ ≤ _
  rw [hread, norm_smul, Real.norm_of_nonneg hC.le, zpow_neg]
  refine (mul_le_mul_of_nonneg_left hb hC.le).trans ?_
  let X := r⁻¹ * normalizedL2On Q (fun x => w x - volumeAverage Q w.toFun)
  have hX : 0 ≤ X := mul_nonneg (inv_nonneg.mpr hr.le) (normalizedL2On_nonneg _ _)
  have hd : (d : ℝ) ^ 3 ≤ ((d : ℝ) + 1) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
  change C * ((d : ℝ) ^ 2 * (2 * ((d : ℝ) * η)) * X) ≤ C * (2 * ((d : ℝ) + 1) ^ 3) * (η * X)
  calc
    _ = (2 * C * η * X) * (d : ℝ) ^ 3 := by ring
    _ ≤ (2 * C * η * X) * ((d : ℝ) + 1) ^ 3 := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

end SpontaneousStochasticity.Energy
