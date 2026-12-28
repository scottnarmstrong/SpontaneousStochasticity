module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
import SpontaneousStochasticity.Tiling.Defect
public import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.Geometric
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.SmallTail

/-! # Multiscale defect above the tile scale -/

public section

namespace SpontaneousStochasticity.Composite

open Homogenization (TriadicCube descendantsAtScale descendantsAtScale_nonempty
  descendantsAtDepth descendantsAtScale_eq_descendantsAtDepth scalarMatrix)
open Homogenization.Book.Ch02

private theorem depth_le_scale {d : ℕ} (Q : TriadicCube d) (n : ℕ) :
    Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg n)

private theorem depth_tiles {d : ℕ} (Q : TriadicCube d) (n : ℕ) :
    descendantsAtScale Q (Q.scale - (n : ℤ)) = descendantsAtDepth Q n := by
  rw [descendantsAtScale_eq_descendantsAtDepth Q (depth_le_scale Q n)]
  congr 1
  omega

private theorem defect_weight_nonneg (s : ℝ) (hs : 0 < s) (n : ℕ) :
    0 ≤ geometricWeight s 2 n := by
  rw [geometricWeight_eq_old]
  exact Homogenization.geometricWeight_nonneg n (mul_nonneg hs.le (by norm_num))

/-- Sum a depthwise squared-defect bound with geometric growth at index u
using strictly faster geometric decay at index v. -/
theorem composite_defect_sq_le_of_depth_bound {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (a₀ : Homogenization.Mat d) {u v M : ℝ}
    (hu : 0 < u) (huv : u < v)
    (hle : ∀ n : ℕ, maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - (n : ℤ)) a a₀ ≤
      Real.rpow 3 (2 * u * (n : ℝ)) * M) :
    (HomogenizationErrorOnCube Q v .infinity (.finite 2) a a₀) ^ 2 ≤
      (Homogenization.geometricDiscount v 2 / Homogenization.geometricDiscount (v - u) 2) * M := by
  have hv := hu.trans huv
  have hdiff : 0 < (v - u) * 2 := mul_pos (sub_pos.mpr huv) (by norm_num)
  let c := Homogenization.geometricDiscount v 2 / Homogenization.geometricDiscount (v - u) 2
  have hterm (n : ℕ) : geometricWeight v 2 n * Real.rpow 3 (2 * u * (n : ℝ)) =
      Homogenization.geometricWeight (v - u) 2 n * c := by
    rw [geometricWeight_eq_old]
    unfold Homogenization.geometricWeight c
    change _ * ((3 : ℝ) ^ (-v * 2 * (n : ℝ))) * ((3 : ℝ) ^ (2 * u * (n : ℝ))) =
      _ * ((3 : ℝ) ^ (-(v - u) * 2 * (n : ℝ))) * _
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      show -v * 2 * (n : ℝ) + 2 * u * (n : ℝ) = -(v - u) * 2 * (n : ℝ) by ring]
    field_simp [ne_of_gt (Homogenization.geometricDiscount_pos hdiff)]
  rw [homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q hv]
  calc
    _ ≤ ∑' n : ℕ, Homogenization.geometricWeight (v - u) 2 n * (c * M) := by
      apply Summable.tsum_le_tsum _ (by
        simpa only [geometricWeight_eq_old] using
          summable_geometricWeight_two_mul_maxDescendantNormalizedBlockResponseAtScale Q a a₀ hv)
        ((Homogenization.summable_geometricWeight hdiff).mul_right _)
      intro n
      calc
        _ ≤ geometricWeight v 2 n * (Real.rpow 3 (2 * u * (n : ℝ)) * M) :=
          mul_le_mul_of_nonneg_left (hle n) (defect_weight_nonneg v hv n)
        _ = _ := by rw [← mul_assoc, hterm, mul_assoc]
    _ = _ := by rw [tsum_mul_right, Homogenization.tsum_geometricWeight_eq_one hdiff, one_mul]

private theorem descendant_defect_le {d : ℕ} [NeZero d] (W : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) {u : ℝ} (hu : 0 < u)
    {R : TriadicCube d} {j : ℕ} (hR : R ∈ descendantsAtScale W (W.scale - (j : ℤ))) :
    normalizedBlockResponseMax R a (scalarMatrix s₀) ≤
      Real.rpow 3 (2 * u * (j : ℝ)) *
        ((HomogenizationErrorOnCube W u .infinity (.finite 2) a (scalarMatrix s₀)) ^ 2 /
          Homogenization.geometricDiscount u 2) := by
  let D := Homogenization.geometricDiscount u 2
  let E := HomogenizationErrorOnCube W u .infinity (.finite 2) a (scalarMatrix s₀)
  let r := Real.rpow 3 (2 * u * (j : ℝ))
  have hD : 0 < D := Homogenization.geometricDiscount_pos (mul_pos hu (by norm_num))
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hw : geometricWeight u 2 j = D / r := by
    rw [geometricWeight_eq_old]
    unfold Homogenization.geometricWeight r D
    change _ * ((3 : ℝ) ^ (-u * 2 * (j : ℝ))) = _ / ((3 : ℝ) ^ (2 * u * (j : ℝ)))
    rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    congr 2
    ring
  have hs := summable_geometricWeight_two_mul_maxDescendantNormalizedBlockResponseAtScale
    W a (scalarMatrix s₀) hu
  have hsingle := hs.le_tsum j fun n _ => mul_nonneg
    (Homogenization.geometricWeight_nonneg n (mul_nonneg hu.le (by norm_num)))
    (maxDescendantNormalizedBlockResponseAtScale_nonneg W (depth_le_scale W n) a (scalarMatrix s₀))
  have h : (D / r) * normalizedBlockResponseMax R a (scalarMatrix s₀) ≤ E ^ 2 := by
    dsimp only [E]
    rw [← hw, homogenizationErrorOnCube_infinity_two_sq_eq_tsum W hu]
    refine (mul_le_mul_of_nonneg_left
      (normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale a _ hR)
      (defect_weight_nonneg u hu j)).trans ?_
    simpa only [geometricWeight_eq_old] using hsingle
  rw [show r * (E ^ 2 / D) = E ^ 2 / (D / r) by
    rw [div_div_eq_mul_div]
    ring]
  exact (le_div_iff₀ (div_pos hD hr)).mpr (by rwa [mul_comm])

/-- Lemma 4.6(iii): the defect of a cube is bounded by the defects of its tiles. -/
theorem cutoff_defect_tiling {u v : ℝ} (hu : 0 < u) (huv : u < v) (_hv : v ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} [NeZero d] (Q : TriadicCube d) (k : ℕ)
      (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}),
      HomogenizationErrorOnCube Q v .infinity (.finite 2) a (scalarMatrix s₀) ≤
        C * finsetSupReal (descendantsAtScale Q (Q.scale - (k : ℤ)))
          (fun W => HomogenizationErrorOnCube W u .infinity (.finite 2) a (scalarMatrix s₀)) := by
  let c := Homogenization.geometricDiscount v 2 / Homogenization.geometricDiscount (v - u) 2
  let D := Homogenization.geometricDiscount u 2
  have hc : 0 < c := div_pos (Homogenization.geometricDiscount_pos (mul_pos (hu.trans huv) (by norm_num)))
    (Homogenization.geometricDiscount_pos (mul_pos (sub_pos.mpr huv) (by norm_num)))
  have hD : 0 < D := Homogenization.geometricDiscount_pos (by positivity)
  refine ⟨Real.sqrt (c / D), Real.sqrt_pos.2 (div_pos hc hD), ?_⟩
  intro d hd Q k a s₀
  let E (W : TriadicCube d) := HomogenizationErrorOnCube W u .infinity (.finite 2) a (scalarMatrix s₀)
  let T := descendantsAtScale Q (Q.scale - (k : ℤ))
  let M := finsetSupReal T E
  have hE (W : TriadicCube d) : 0 ≤ E W := by
    unfold E HomogenizationErrorOnCube HomogenizationError HomogenizationErrorFinite
    exact Real.rpow_nonneg (by
      apply tsum_nonneg
      intro n
      exact mul_nonneg (defect_weight_nonneg u hu n)
        (Real.rpow_nonneg (Real.rpow_nonneg
          (maxDescendantNormalizedBlockResponseAtScale_nonneg W (depth_le_scale W n) a _) _) _)) _
  have hM : 0 ≤ M := finsetSupReal_nonneg T E (fun W _ => hE W)
  have hW (W : TriadicCube d) (hWT : W ∈ T) : E W ≤ M := by
    unfold M finsetSupReal
    exact le_csSup ((Set.toFinite _).image E).bddAbove ⟨W, hWT, rfl⟩
  have hdepth (n : ℕ) :
      maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - (n : ℤ)) a (scalarMatrix s₀) ≤
        Real.rpow 3 (2 * u * (n : ℝ)) * (M ^ 2 / D) := by
    by_cases hn : n ≤ k
    · have hkn : Q.scale - (k : ℤ) ≤ Q.scale - (n : ℤ) := by omega
      refine (maxDescendantNormalizedBlockResponseAtScale_le_of_le Q hkn (depth_le_scale Q n) a _).trans ?_
      apply finsetSupReal_le T (descendantsAtScale_nonempty Q (depth_le_scale Q k))
      intro W hWT
      have hD₁ : D ≤ 1 := by
        unfold D Homogenization.geometricDiscount
        exact sub_le_self _ (Real.rpow_nonneg (by norm_num) _)
      have hpow : 1 ≤ Real.rpow 3 (2 * u * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      calc
        _ ≤ E W ^ 2 := Tiling.cubeDefect_le_multiscale_sq W a s₀ hu
        _ ≤ M ^ 2 := pow_le_pow_left₀ (hE W) (hW W hWT) 2
        _ ≤ M ^ 2 / D :=
          (le_div_iff₀ hD).mpr (mul_le_of_le_one_right (sq_nonneg M) hD₁)
        _ ≤ _ := le_mul_of_one_le_left (div_nonneg (sq_nonneg _) hD.le) hpow
    · have hkn : k ≤ n := by omega
      apply finsetSupReal_le _ (descendantsAtScale_nonempty Q (depth_le_scale Q n))
      intro R hR
      rw [depth_tiles, ← Nat.add_sub_of_le hkn] at hR
      obtain ⟨W, hWT, hRW⟩ := smallTail_exists_descendant_ancestor_at_depth k (n - k) hR
      rw [← depth_tiles] at hWT hRW
      have hpow : Real.rpow 3 (2 * u * ((n - k : ℕ) : ℝ)) ≤
          Real.rpow 3 (2 * u * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n k) (by positivity))
      calc
        _ ≤ Real.rpow 3 (2 * u * ((n - k : ℕ) : ℝ)) * (E W ^ 2 / D) :=
          descendant_defect_le W a s₀ hu hRW
        _ ≤ Real.rpow 3 (2 * u * (n : ℝ)) * (M ^ 2 / D) :=
          mul_le_mul hpow (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (hE W) (hW W hWT) 2) hD.le)
            (div_nonneg (sq_nonneg _) hD.le) (Real.rpow_nonneg (by norm_num) _)
  have hsq := composite_defect_sq_le_of_depth_bound Q a (scalarMatrix s₀) hu huv hdepth
  change _ ≤ c * (M ^ 2 / D) at hsq
  change _ ≤ Real.sqrt (c / D) * M
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hM)
  rw [mul_pow, Real.sq_sqrt (div_nonneg hc.le hD.le)]
  calc
    _ ≤ c * (M ^ 2 / D) := hsq
    _ = c / D * M ^ 2 := by ring

end SpontaneousStochasticity.Composite
