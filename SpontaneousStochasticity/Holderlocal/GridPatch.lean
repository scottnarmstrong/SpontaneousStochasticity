module

public import SpontaneousStochasticity.Holderlocal.TracePatch
import SpontaneousStochasticity.Holderlocal.AxisPatch
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Constructions.Pi

/-! # The Hölder estimate on the entire inner cube -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory

variable {d : ℕ}

private theorem holderlocal_patch_pointwise {m : ℤ} {z : Vec d}
    {α K : ℝ} (hα : 3 / 4 ≤ α) (hα₁ : α ≤ 1) (hK : 0 ≤ K) (f : Vec d → ℝ)
    (hlocal : ∀ i : Fin d → Fin 9,
      ∀ p ∈ openCube z ((3 : ℝ) ^ (m + 1)),
      ∀ q ∈ openCube z ((3 : ℝ) ^ (m + 1)),
        p ∈ closure (holderGridOpen m z i) → q ∈ closure (holderGridOpen m z i) →
        |f p - f q| ≤ K * euclideanDist p q ^ α)
    {x y : Vec d} (hx : x ∈ openCube z ((3 : ℝ) ^ (m + 1)))
    (hy : y ∈ openCube z ((3 : ℝ) ^ (m + 1))) :
    |f x - f y| ≤ (8 * (d : ℝ) + 1) * K * euclideanDist x y ^ α := by
  classical
  let V := openCube z ((3 : ℝ) ^ (m + 1))
  let p (S : Finset (Fin d)) (i : Fin d) := if i ∈ S then y i else x i
  have hp (S : Finset (Fin d)) : p S ∈ V := by
    intro i hi
    by_cases h : i ∈ S
    · simpa only [p, ite_eq_left h] using hy i hi
    · simpa only [p, ite_eq_right h] using hx i hi
  let D := euclideanDist x y ^ α
  have hD : 0 ≤ D := Real.rpow_nonneg (euclideanDist_nonneg _ _) _
  have hAxis (S : Finset (Fin d)) (i : Fin d) :
      |f (p (insert i S)) - f (p S)| ≤ 2 * K * D := by
    by_cases hi : i ∈ S
    · rw [Finset.insert_eq_of_mem hi, sub_self, abs_zero]
      positivity
    have hu : Function.update (p S) i (y i) = p (insert i S) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [p]
      · simp [p, hj]
    have hu₀ : Function.update (p S) i (x i) = p S := by
      funext j
      by_cases hj : j = i
      · subst j; simp [p, hi]
      · simp [Function.update_of_ne hj]
    have hdist : |x i - y i| ≤ euclideanDist x y := by
      rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
      have h := (norm_le_pi_norm (x - y) i).trans (HilbertVec.norm_le_norm_ofVec (x - y))
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using h
    have hr : 0 ≤ α := by linarith
    have hh : |f (p (insert i S)) - f (p S)| ≤ 2 * K * |x i - y i| ^ α := by
      rcases le_total (x i) (y i) with h | h
      · have hb := holderlocal_patch_along_axis hα hα₁ hK f hlocal (p S) i h
          (by rw [hu₀]; exact hp _) (by rw [hu]; exact hp _)
        rw [hu, hu₀] at hb
        rwa [abs_sub_comm (x i) (y i), abs_of_nonneg (sub_nonneg.mpr h)]
      · have hb := holderlocal_patch_along_axis hα hα₁ hK f hlocal (p S) i h
          (by rw [hu]; exact hp _) (by rw [hu₀]; exact hp _)
        rw [hu, hu₀] at hb
        rwa [abs_sub_comm (f (p (insert i S))) (f (p S)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist hr) (by positivity))
  have hs (S : Finset (Fin d)) : |f (p S) - f x| ≤ (S.card : ℝ) * (2 * K * D) := by
    induction S using Finset.induction_on with
    | empty => simp [p]
    | insert i S hi hS =>
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (abs_sub_le (f (p (insert i S))) (f (p S)) (f x)).trans
        ((add_le_add (hAxis S i) hS).trans_eq (add_comm _ _))
  have h := hs Finset.univ
  simp only [p, Finset.mem_univ, ite_true, Finset.card_univ, Fintype.card_fin] at h
  rw [abs_sub_comm]
  refine h.trans ?_
  have hle : (2 : ℝ) * d ≤ 8 * (d : ℝ) + 1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) d]
  calc
    _ = (2 * (d : ℝ)) * (K * D) := by ring
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_right hle (mul_nonneg hK hD)).trans_eq (by dsimp [D]; ring)

private theorem measure_coordinate_level_zero (j : Fin d) (a : ℝ) :
    volume {x : Vec d | x j = a} = 0 := by
  classical
  let S (i : Fin d) : Set ℝ := if i = j then {a} else Set.univ
  have he : {x : Vec d | x j = a} = Set.univ.pi S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i = j
      · subst i; simpa [S] using h
      · simp [S, hi]
    · intro h
      simpa [S] using h j
  rw [he, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [S])

private theorem ae_mem_grid_tile {m : ℤ} {z : Vec d} :
    ∀ᵐ x ∂volume.restrict (openCube z ((3 : ℝ) ^ (m + 1))),
      ∃ i : Fin d → Fin 9, x ∈ holderGridOpen m z i := by
  let V := openCube z ((3 : ℝ) ^ (m + 1))
  let r : ℝ := (3 : ℝ) ^ (m - 1)
  have hV : MeasurableSet V := by
    change MeasurableSet (openCube z ((3 : ℝ) ^ (m + 1)))
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball.measurableSet
  have hnull (j : Fin d) (n : ℕ) : ∀ᵐ x ∂volume.restrict V,
      x j ≠ z j + ((n : ℝ) - 9 / 2) * r := by
    apply ae_mono Measure.restrict_le_self
    change ∀ᵐ x : Vec d ∂volume, x j ≠ z j + ((n : ℝ) - 9 / 2) * r
    rw [ae_iff]
    simpa only [not_not] using measure_coordinate_level_zero j (z j + ((n : ℝ) - 9 / 2) * r)
  have hg : ∀ᵐ x ∂volume.restrict V, ∀ (j : Fin d) (n : ℕ),
      x j ≠ z j + ((n : ℝ) - 9 / 2) * r :=
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (hnull j))
  filter_upwards [ae_restrict_mem hV, hg] with x hx hgrid
  obtain ⟨i, hi⟩ := exists_mem_closure_holderGridTile m z hx
  refine ⟨i, fun j _ => ?_⟩
  have hh := (mem_closure_holderGridTile_iff m z i x).mp hi j
  change holderTileCenter z (holderGridTile m i) j - r / 2 < x j ∧
    x j < holderTileCenter z (holderGridTile m i) j + r / 2
  rw [holderGridTile_center]
  have h₁ := lt_of_le_of_ne hh.1 (Ne.symm (hgrid j (i j : ℕ)))
  have he : z j + ((i j : ℝ) - 7 / 2) * r =
      z j + (((i j : ℕ) + 1 : ℕ) - 9 / 2 : ℝ) * r := by push_cast; ring
  have h₂ := lt_of_le_of_ne hh.2 (he ▸ hgrid j ((i j : ℕ) + 1))
  dsimp only [r] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁, h₂]

/-- A family with a uniform Euclidean Hölder bound on the closed tiles has a
single representative on the inner cube with the paper's patching constant. -/
theorem holderlocal_patch_closed_tiles {m : ℤ} {z : Vec d}
    (u : H1Function (openCube z ((3 : ℝ) ^ (m + 2)))) (v : (Fin d → Fin 9) → Vec d → ℝ)
    (hc : ∀ i, ContinuousOn (v i) (closure (holderGridOpen m z i)))
    (he : ∀ i, v i =ᵐ[volume.restrict (holderGridOpen m z i)] u.toFun)
    {α K : ℝ} (hα : 3 / 4 ≤ α) (hα₁ : α ≤ 1) (hK : 0 ≤ K)
    (hlocal : ∀ i, ∀ p ∈ closure (holderGridOpen m z i), ∀ q ∈ closure (holderGridOpen m z i),
      |v i p - v i q| ≤ K * euclideanDist p q ^ α) :
    let V := openCube z ((3 : ℝ) ^ (m + 1))
    ∃ f : Vec d → ℝ, f =ᵐ[volume.restrict V] u.toFun ∧
      (∀ i, Set.EqOn f (v i) (V ∩ closure (holderGridOpen m z i))) ∧
      ∀ x ∈ V, ∀ y ∈ V, |f x - f y| ≤ (8 * (d : ℝ) + 1) * K * euclideanDist x y ^ α := by
  classical
  intro V
  have hr := holderlocal_trace_patch u v hc he
  let f (x : Vec d) := if hx : x ∈ V then Classical.choose (hr x hx) else 0
  have hf (i : Fin d → Fin 9) : Set.EqOn f (v i) (V ∩ closure (holderGridOpen m z i)) := by
    intro x hx
    dsimp only [f]
    rw [dite_eq_left hx.1]
    exact (Classical.choose_spec (hr x hx.1)).1 i hx.2
  have hV : MeasurableSet V := by
    change MeasurableSet (openCube z ((3 : ℝ) ^ (m + 1)))
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball.measurableSet
  have hm (i : Fin d → Fin 9) : MeasurableSet (holderGridOpen m z i) := by
    unfold holderGridOpen
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball.measurableSet
  have hae : ∀ᵐ x ∂volume.restrict V, ∀ i, x ∈ holderGridOpen m z i → v i x = u x := by
    apply ae_all_iff.mpr
    intro i
    exact ae_mono Measure.restrict_le_self ((ae_restrict_iff' (hm i)).mp (he i))
  refine ⟨f, ?_, hf, fun x hx y hy => holderlocal_patch_pointwise hα hα₁ hK f ?_ hx hy⟩
  · filter_upwards [ae_restrict_mem hV, ae_mem_grid_tile (m := m) (z := z), hae] with x hx hgrid hx'
    obtain ⟨i, hi⟩ := hgrid
    exact (hf i ⟨hx, subset_closure hi⟩).trans (hx' i hi)
  · intro i p hp q hq hpi hqi
    rw [hf i ⟨hp, hpi⟩, hf i ⟨hq, hqi⟩]
    exact hlocal i p hpi q hqi

end SpontaneousStochasticity.Holderlocal
