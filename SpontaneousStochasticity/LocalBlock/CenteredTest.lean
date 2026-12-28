module

public import SpontaneousStochasticity.PairingScaling.Normalize
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Homogenization.Probability.Source.Coarse
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderExcess

/-! # Replacing a top test by its value at the parent center -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Pairing PairingScaling
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal

private theorem localBlock_derivative_sup_le {d : ℕ} (f : Vec d → ℝ) (x : Vec d) :
    ‖fderiv ℝ f x‖ ≤ (d : ℝ) * euclideanNorm (fun i => fderiv ℝ f x (basisVec i)) := by
  let T := fderiv ℝ f x
  let g (i : Fin d) := T (basisVec i)
  change ‖T‖ ≤ (d : ℝ) * euclideanNorm (fun i => T (basisVec i))
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) (euclideanNorm_nonneg _))
  intro w
  have hw (i : Fin d) : |w i| ≤ ‖w‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm w i
  have hg (i : Fin d) : |g i| ≤ euclideanNorm g := by
    apply le_of_sq_le_sq _ (euclideanNorm_nonneg _)
    rw [sq_abs, euclideanNorm_sq, vecNormSq, vecDot, pow_two]
    exact Finset.single_le_sum (f := fun j => g j * g j) (fun j _ => mul_self_nonneg (g j))
      (Finset.mem_univ i)
  have he : T w = ∑ i, w i * g i := by
    have hh := congrArg T (sum_smul_basisVec w)
    simpa only [map_sum, map_smul, smul_eq_mul, g] using hh.symm
  change ‖T w‖ ≤ _
  rw [Real.norm_eq_abs, he]
  calc
    _ ≤ ∑ i, |w i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖w‖ * euclideanNorm g := by
      exact Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hw i) (hg i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, g, T]
      ring

/-- A compactly supported bump times the difference between the top
test and its value at a nearby center gains the support radius divided
by the top scale. The bound is for the global scaled test size. -/
theorem localBlock_centeredTestSize_le {d : ℕ} (m r : ℤ)
    (φ ψ : Vec d → ℝ) (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hφ₁ : pairingTestSize r φ ≤ 1) (C R : ℝ) (hC : 0 ≤ C)
    (hψ₁ : pairingTestSize m ψ ≤ ENNReal.ofReal C)
    (hR : (3 : ℝ) ^ m ≤ R) (z : Vec d)
    (hs : ∀ x ∈ tsupport ψ, ‖x - z‖ ≤ R) :
    pairingTestSize m (fun x => ψ x * (φ x - φ z)) ≤
      ENNReal.ofReal ((2 * (d : ℝ) + 1) * C * (R / (3 : ℝ) ^ r)) := by
  let a := (3 : ℝ) ^ m
  let L := (3 : ℝ) ^ r
  let g (f : Vec d → ℝ) (x : Vec d) : Vec d := fun i => fderiv ℝ f x (basisVec i)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hR₀ : 0 ≤ R := ha.le.trans hR
  have hD (x : Vec d) : euclideanNorm (g φ x) ≤ L⁻¹ := by
    have hh : ENNReal.ofReal (L * euclideanNorm (g φ x)) ≤ 1 := by
      rw [ENNReal.ofReal_mul hL.le]
      exact (mul_le_mul_right (le_iSup (fun x => ENNReal.ofReal (euclideanNorm (g φ x))) x) _).trans
        ((le_add_left le_rfl).trans hφ₁)
    rw [← one_div]
    apply (le_div_iff₀ hL).2
    simpa only [mul_comm] using (ENNReal.ofReal_le_one.mp hh)
  have hLip (x : Vec d) : |φ x - φ z| ≤ (d : ℝ) * L⁻¹ * ‖x - z‖ := by
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
      (fun x _ => (hφ.differentiable (by norm_num)) x) (fun x _ =>
        (localBlock_derivative_sup_le φ x).trans (mul_le_mul_of_nonneg_left (hD x) (by positivity)))
      convex_univ (Set.mem_univ z) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using hh
  have hψA (x : Vec d) : |ψ x| ≤ C := by
    exact (ENNReal.ofReal_le_ofReal_iff hC).1
      ((le_iSup (fun x => ENNReal.ofReal |ψ x|) x).trans ((le_add_right le_rfl).trans hψ₁))
  have hψD (x : Vec d) : euclideanNorm (g ψ x) ≤ C / a := by
    apply (le_div_iff₀ ha).2
    have hh : ENNReal.ofReal (a * euclideanNorm (g ψ x)) ≤ ENNReal.ofReal C := by
      rw [ENNReal.ofReal_mul ha.le]
      exact (mul_le_mul_right (le_iSup (fun x => ENNReal.ofReal (euclideanNorm (g ψ x))) x) _).trans
        ((le_add_left le_rfl).trans hψ₁)
    simpa only [mul_comm] using (ENNReal.ofReal_le_ofReal_iff hC).1 hh
  let t (x : Vec d) := ψ x * (φ x - φ z)
  let A := C * ((d : ℝ) * (R / L))
  let D := C * L⁻¹ + ((d : ℝ) * (R / L)) * (C / a)
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hTD (x : Vec d) : g t x = ψ x • g φ x + (φ x - φ z) • g ψ x := by
    have hp := ((hψ.differentiable (by norm_num) x).hasFDerivAt.mul
      ((hφ.differentiable (by norm_num) x).hasFDerivAt.sub_const (φ z))).fderiv
    funext i
    change fderiv ℝ t x (basisVec i) = _
    rw [show t = ψ * (fun x => φ x - φ z) from rfl, hp]
    rfl
  have hT (x : Vec d) : |t x| ≤ A ∧ euclideanNorm (g t x) ≤ D := by
    by_cases hx : x ∈ tsupport ψ
    · have hδ : |φ x - φ z| ≤ (d : ℝ) * (R / L) := by
        refine (hLip x).trans ?_
        rw [div_eq_mul_inv, mul_comm R L⁻¹, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hs x hx) (by positivity)
      constructor
      · rw [show t x = ψ x * (φ x - φ z) from rfl, abs_mul]
        exact mul_le_mul (hψA x) hδ (abs_nonneg _) hC
      · rw [hTD]
        refine (Homogenization.Source.Coarse.euclideanNorm_add_le _ _).trans ?_
        rw [euclideanNorm_smul, euclideanNorm_smul]
        exact add_le_add (mul_le_mul (hψA x) (hD x) (euclideanNorm_nonneg _) hC)
          (mul_le_mul hδ (hψD x) (euclideanNorm_nonneg _) (by positivity))
    · have hv : ψ x = 0 := by
        by_contra hn
        exact hx (subset_tsupport _ hn)
      have hd : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hx
      have hg0 : g ψ x = 0 := by funext i; simp only [g, hd, zero_apply, Pi.zero_apply]
      simp only [t, hv, zero_mul, abs_zero, hTD, zero_smul, hg0, smul_zero, zero_add, euclideanNorm_zero]
      exact ⟨hA₀, hD₀⟩
  have hvalue : (⨆ x, ENNReal.ofReal |t x|) ≤ ENNReal.ofReal A :=
    iSup_le fun x => ENNReal.ofReal_le_ofReal (hT x).1
  have hgrad : (⨆ x, ENNReal.ofReal (euclideanNorm (g t x))) ≤ ENNReal.ofReal D :=
    iSup_le fun x => ENNReal.ofReal_le_ofReal (hT x).2
  change (⨆ x, ENNReal.ofReal |t x|) + ENNReal.ofReal a *
    (⨆ x, ENNReal.ofReal (euclideanNorm (g t x))) ≤ _
  refine (add_le_add hvalue (mul_le_mul_right hgrad _)).trans ?_
  rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_add hA₀ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have haR : a * (C * L⁻¹) ≤ R * (C * L⁻¹) := mul_le_mul_of_nonneg_right hR (by positivity)
  dsimp only [A, D]
  have hh : a * (C / a) = C := by field_simp
  rw [mul_add, ← mul_left_comm ((d : ℝ) * (R / L)), hh]
  change _ ≤ (2 * (d : ℝ) + 1) * C * (R / L)
  rw [div_eq_mul_inv] at *
  linarith only [haR]

end SpontaneousStochasticity.LocalBlock
