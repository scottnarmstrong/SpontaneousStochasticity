module

public import SpontaneousStochasticity.Gridholder.Oscillation
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Homogenization.Ambient.Euclidean
import SpontaneousStochasticity.Gridholder.Geometry
import SpontaneousStochasticity.Classical.Campanato
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # Hölder regularity from oscillation on the common translated grid -/

public section

namespace SpontaneousStochasticity.Gridholder

open Homogenization MeasureTheory Real Set
open SpontaneousStochasticity.Classical

variable {d : ℕ}

private theorem gridholder_scaled_power (m : ℤ) (a t : ℝ) (ht : 0 ≤ t) :
    (((3 : ℝ) ^ (-m)) * t) ^ a = (3 : ℝ) ^ (-a * (m : ℝ)) * t ^ a := by
  rw [mul_rpow (by positivity) ht, ← rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 3)]
  push_cast
  ring_nf

private theorem gridholder_downgrade {t D α θ : ℝ} (ht : 0 ≤ t) (htD : t ≤ D)
    (hD : 1 ≤ D) (hα : 0 ≤ α) (haθ : α ≤ θ) (hθ : θ ≤ 1) :
    t ^ θ ≤ D * t ^ α := by
  have he : 0 ≤ θ - α := sub_nonneg.mpr haθ
  have hpow : t ^ (θ - α) ≤ D := calc
    _ ≤ D ^ (θ - α) := rpow_le_rpow ht htD he
    _ ≤ D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD (by linarith only [hθ, hα])
    _ = D := rpow_one D
  rw [show θ = α + (θ - α) by ring, rpow_add_of_nonneg ht hα he]
  exact (mul_le_mul_of_nonneg_left hpow (rpow_nonneg ht _)).trans_eq (mul_comm ..)

/-- The short-range estimate on the same representative, with Campanato applied at `m - 1`. -/
theorem gridholder_local_holder (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (y : Vec d) (V : Set (Vec d)),
      (V = openCube y (3 ^ (m - 1)) ∨ V = closure (openCube y (3 ^ m))) →
      ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (openCube y (3 ^ m))) →
      ∀ α : ℝ, α ∈ Ioo 0 1 → ∀ (X : ℕ) (M₀ : ℝ), 0 ≤ M₀ →
      GridOscillation m y V u α X M₀ →
      ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ openCube y (3 ^ m))] u ∧
        ContinuousOn v V ∧
        ∀ x ∈ V, ∀ z ∈ V, dist x z ≤ (3 : ℝ) ^ (m - 1) / 2 →
          |v x - v z| ≤ C * M₀ * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) *
            (3 : ℝ) ^ (-α * (m : ℝ)) * euclideanDist x z ^ α := by
  obtain ⟨K, hK, hosc⟩ := gridholder_oscillation_every_centre d
  obtain ⟨B, hB⟩ := campanato_criterion d
  let D : ℝ := (d : ℝ) + 1
  let B' := max B 1
  have hB' : 0 < B' := zero_lt_one.trans_le (le_max_right ..)
  have hD : 1 ≤ D := by
    dsimp [D]
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith only [hd]
  refine ⟨B' * K * D, by positivity, ?_⟩
  intro m y V hV u hu α hα X M₀ hM hgrid
  let θ := (1 + α) / 2
  have hθ : θ ∈ Icc (1 / 2) 1 :=
    ⟨by dsimp [θ]; linarith only [hα.1], by dsimp [θ]; linarith only [hα.2]⟩
  have haθ : α ≤ θ := by dsimp [θ]; linarith only [hα.2]
  let P := K * M₀ * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let A := P * (3 : ℝ) ^ (-θ * (m : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨v, hv, hc, hshort⟩ :=
    hB m y V hV u hu θ hθ A hA (m - 1) le_rfl (by
      intro x hx n hn
      have hh := hosc m y V hV u hu α hα X M₀ hM hgrid x hx n hn
      refine hh.trans_eq ?_
      rw [show -(1 + α) / 2 = -θ by dsimp [θ]; ring]
      change P * (3 : ℝ) ^ (-θ * ((m : ℝ) - n)) = A * (3 : ℝ) ^ (θ * (n : ℝ))
      have he : -θ * ((m : ℝ) - n) = -θ * (m : ℝ) + θ * (n : ℝ) := by ring
      rw [he, rpow_add (by norm_num : (0 : ℝ) < 3)]
      exact (mul_assoc ..).symm)
  refine ⟨v, hv, hc, ?_⟩
  intro x hx z hz hdist
  have hd : 0 ≤ euclideanDist x z := euclideanDist_nonneg _ _
  have hcomp : euclideanDist x z ≤ (d : ℝ) * dist x z := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec, dist_eq_norm]
    exact HilbertVec.norm_ofVec_le_mul_norm _
  have hdiam := (gridholder_region_geometry hV).2 x hx z hz
  have hinv : (3 : ℝ) ^ (-m) * (3 : ℝ) ^ m = 1 := by
    rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  let t := (3 : ℝ) ^ (-m) * euclideanDist x z
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htD : t ≤ D := calc
    _ ≤ (3 : ℝ) ^ (-m) * ((d : ℝ) * (3 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left
        (hcomp.trans (mul_le_mul_of_nonneg_left hdiam (by positivity))) (by positivity)
    _ = (d : ℝ) := by rw [mul_left_comm _ (d : ℝ), hinv, mul_one]
    _ ≤ D := by dsimp [D]; linarith
  calc
    |v x - v z| ≤ B * A * euclideanDist x z ^ θ := hshort x hx z hz hdist
    _ ≤ B' * A * euclideanDist x z ^ θ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hA)
        (rpow_nonneg hd _)
    _ = B' * P * t ^ θ := by
      dsimp only [A, t]
      rw [gridholder_scaled_power m θ _ hd]
      ring
    _ ≤ B' * P * (D * t ^ α) :=
      mul_le_mul_of_nonneg_left (gridholder_downgrade ht htD hD hα.1.le haθ hθ.2) (by positivity)
    _ = _ := by
      dsimp only [t, P]
      rw [gridholder_scaled_power m α _ hd]
      ring

/-- Six equal pieces of the segment suffice to globalize the local bound. -/
theorem gridholder_segment {m : ℤ} {y : Vec d} {V : Set (Vec d)}
    (hV : V = openCube y (3 ^ (m - 1)) ∨ V = closure (openCube y (3 ^ m)))
    {v : Vec d → ℝ} {α A : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A)
    (hshort : ∀ x ∈ V, ∀ z ∈ V, dist x z ≤ (3 : ℝ) ^ (m - 1) / 2 →
      |v x - v z| ≤ A * euclideanDist x z ^ α) :
    ∀ x ∈ V, ∀ z ∈ V, |v x - v z| ≤ 6 * A * euclideanDist x z ^ α := by
  obtain ⟨hconv, hdiam⟩ := gridholder_region_geometry hV
  intro x hx z hz
  let p (i : ℕ) := AffineMap.lineMap x z ((i : ℝ) / 6)
  have hp (i : ℕ) (hi : i ≤ 6) : p i ∈ V := by
    refine hconv.lineMap_mem hx hz ⟨by positivity, ?_⟩
    have hi' : (i : ℝ) ≤ 6 := by exact_mod_cast hi
    linarith only [hi']
  have hp0 : p 0 = x := by simp [p]
  have hp6 : p 6 = z := by norm_num [p]
  have hdiff (i : ℕ) : p i - p (i + 1) = (1 / 6 : ℝ) • (x - z) := by
    simp only [p, AffineMap.lineMap_apply_module', add_sub_add_right_eq_sub,
      ← sub_smul, Nat.cast_add, Nat.cast_one]
    rw [show (i : ℝ) / 6 - ((i : ℝ) + 1) / 6 = -(1 / 6) by ring,
      neg_smul, ← smul_neg, neg_sub]
  have hscale : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := calc
    _ = (3 : ℝ) ^ (1 + (m - 1)) := by congr 1; omega
    _ = _ := by rw [zpow_add₀ (by norm_num), zpow_one]
  have hstep {i : ℕ} (hi : i < 6) :
      dist (v (p i)) (v (p (i + 1))) ≤ A * euclideanDist x z ^ α := by
    have hclose : dist (p i) (p (i + 1)) ≤ (3 : ℝ) ^ (m - 1) / 2 := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
        ← dist_eq_norm]
      have hh := hdiam x hx z hz
      rw [hscale] at hh
      linarith only [hh]
    have hdist : euclideanDist (p i) (p (i + 1)) ≤ euclideanDist x z := by
      rw [euclideanDist, hdiff, euclideanNorm_smul, abs_of_nonneg (by norm_num)]
      change (1 / 6 : ℝ) * euclideanDist x z ≤ euclideanDist x z
      exact mul_le_of_le_one_left (euclideanDist_nonneg _ _) (by norm_num)
    rw [Real.dist_eq]
    exact (hshort _ (hp i hi.le) _ (hp (i + 1) (by omega)) hclose).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (euclideanDist_nonneg _ _) hdist hα) hA)
  have h := dist_le_range_sum_of_dist_le (f := fun i ↦ v (p i)) (d := fun _ ↦
    A * euclideanDist x z ^ α) 6 hstep
  simpa only [hp0, hp6, Real.dist_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_ofNat, mul_assoc] using h

/-- Appendix B's deterministic grid-to-Hölder lemma. The last clause is the
scaled Euclidean Hölder seminorm bound in its two-point form. -/
theorem gridholder_regularity_step (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (y : Vec d) (V : Set (Vec d)),
      (V = openCube y (3 ^ (m - 1)) ∨ V = closure (openCube y (3 ^ m))) →
      ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (openCube y (3 ^ m))) →
      ∀ α : ℝ, α ∈ Ioo 0 1 → ∀ (X : ℕ) (M₀ : ℝ), 0 ≤ M₀ →
      GridOscillation m y V u α X M₀ →
      ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ openCube y (3 ^ m))] u ∧
        ContinuousOn v V ∧ ∀ x ∈ V, ∀ z ∈ V,
          (3 : ℝ) ^ (α * (m : ℝ)) * |v x - v z| ≤
            C * M₀ * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) * euclideanDist x z ^ α := by
  obtain ⟨C, hC, hlocal⟩ := gridholder_local_holder d
  refine ⟨6 * C, by positivity, ?_⟩
  intro m y V hV u hu α hα X M₀ hM hgrid
  obtain ⟨v, hv, hc, hshort⟩ := hlocal m y V hV u hu α hα X M₀ hM hgrid
  refine ⟨v, hv, hc, ?_⟩
  intro x hx z hz
  have hg := gridholder_segment hV hα.1.le (by positivity) hshort x hx z hz
  refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (3 : ℝ) ^ (α * (m : ℝ)))).trans_eq ?_
  have hi : (3 : ℝ) ^ (α * (m : ℝ)) * (3 : ℝ) ^ (-α * (m : ℝ)) = 1 := by
    rw [← rpow_add (by norm_num : (0 : ℝ) < 3), show α * (m : ℝ) + -α * (m : ℝ) = 0 by ring,
      rpow_zero]
  calc
    _ = ((3 : ℝ) ^ (α * (m : ℝ)) * (3 : ℝ) ^ (-α * (m : ℝ))) *
        ((6 * C) * M₀ * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) * euclideanDist x z ^ α) := by ring
    _ = _ := by rw [hi, one_mul]

/-- At the positive integer scales of `triadicCube`, the outer cube is its translate. -/
theorem gridholder_openCube_translate_triadicCube (y : Vec d) (M : ℕ+) :
    openCube y (3 ^ ((M : ℕ) : ℤ)) = (y + ·) '' (triadicCube d M : Set (Vec d)) := by
  rw [zpow_natCast]
  ext x
  constructor
  · intro hx
    refine ⟨x - y, ?_, by abel⟩
    intro i hi
    have h := hx i hi
    change (x - y) i ∈ Ioo ((0 : Vec d) i - (3 : ℝ) ^ (M : ℕ) / 2)
      ((0 : Vec d) i + (3 : ℝ) ^ (M : ℕ) / 2)
    simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, zero_add, mem_Ioo]
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · rintro ⟨z, hz, rfl⟩ i hi
    have h : -((3 : ℝ) ^ (M : ℕ) / 2) < z i ∧ z i < (3 : ℝ) ^ (M : ℕ) / 2 := by
      have hh : z i ∈ Ioo ((0 : Vec d) i - (3 : ℝ) ^ (M : ℕ) / 2)
          ((0 : Vec d) i + (3 : ℝ) ^ (M : ℕ) / 2) := hz i hi
      simpa only [Pi.zero_apply, zero_sub, zero_add, mem_Ioo] using hh
    change y i - (3 : ℝ) ^ (M : ℕ) / 2 < y i + z i ∧
      y i + z i < y i + (3 : ℝ) ^ (M : ℕ) / 2
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

end SpontaneousStochasticity.Gridholder
