module

public import SpontaneousStochasticity.PathResults.HeatImages.Spatial
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Cancellation of the Gaussian average on reflecting faces -/

public section

namespace SpontaneousStochasticity.PathResults.HeatImages

open Homogenization MeasureTheory Set Filter Sharp
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {z : Vec d} {r : ℝ} {f : Wave d}

open ProbabilityTheory

private def flipCoord (i : Fin d) (y : Vec d) : Vec d :=
  fun j => if j = i then -y j else y j

private theorem flip_twice (i : Fin d) (y : Vec d) :
    flipCoord i (flipCoord i y) = y := by
  ext j
  by_cases h : j = i <;> simp [flipCoord,h]

private theorem flip_meas (i : Fin d) : Measurable (flipCoord i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i <;> simp only [flipCoord,h,ite_true,ite_false] <;> fun_prop

private theorem flip_law (s : ℝ≥0) (i : Fin d) :
    (Spectrum.heatLaw d s).map (flipCoord i) = Spectrum.heatLaw d s := by
  let F (j : Fin d) (v : ℝ) := if j = i then -v else v
  have hm (j : Fin d) : Measurable (F j) := by
    by_cases h : j = i <;> simp only [F,h,ite_false,ite_true] <;> fun_prop
  let μ := gaussianReal 0 (2*s)
  have he (j : Fin d) : μ.map (F j) = μ := by
    by_cases h : j = i
    · simp [F, h, μ, gaussianReal_map_neg]
    · simp [F, h]
  have (j : Fin d) : IsProbabilityMeasure (μ.map (F j)) := by
    rw [he]
    unfold μ
    infer_instance
  change (Measure.pi (fun _ : Fin d => μ)).map (fun y j => F j (y j)) = _
  rw [Measure.pi_map_pi (fun j => (hm j).aemeasurable)]
  simp_rw [he]
  rfl

private theorem face (hr : 0 < r) {x : Vec d} (hx : x ∈ closure (openCube z r))
    (hout : x ∉ openCube z r) :
    ∃ (i : Fin d) (c : ℤ), (c = 1 ∨ c = -1) ∧ 2 * (x i - z i) = r * c := by
  rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall z hr,
    Metric.mem_closedBall, dist_pi_le_iff (half_pos hr).le] at hx
  by_contra hn
  apply hout
  intro i _
  have hb := hx i
  rw [Real.dist_eq, abs_le] at hb
  constructor
  · by_contra! h
    exact hn ⟨i,-1,Or.inr rfl,by push_cast; linarith⟩
  · by_contra! h
    exact hn ⟨i,1,Or.inl rfl,by push_cast; linarith⟩

private theorem sign_flip {c : ℤ} (hc : c = 1 ∨ c = -1) (k : ℤ) :
    (-1 : ℝ) ^ (c - k) = -((-1 : ℝ) ^ k) := by
  rw [zpow_sub₀ (by norm_num), neg_one_zpow_eq_ite (n := k)]
  rcases hc with rfl | rfl <;> split <;> norm_num

private theorem reflected_piece (i : Fin d) {x : Vec d} {c : ℤ}
    (hc : c = 1 ∨ c = -1) (hx : 2 * (x i - z i) = r * c) (y : Vec d) (n : Tile d) :
    ∃ m : Tile d, piece z r m f (x + flipCoord i y) = -piece z r n f (x+y) := by
  let m : Tile d := fun j => if j = i then c - n i else n j
  have hp : parity m = -parity n := by
    have h (j : Fin d) : (-1 : ℝ) ^ m j =
        (if j = i then (-1 : ℝ) else 1) * (-1 : ℝ) ^ n j := by
      by_cases hj : j = i <;> simp [m,hj,sign_flip hc]
    simp only [parity,h,Finset.prod_mul_distrib]
    simp
  have he : fold z r m (x + flipCoord i y) = fold z r n (x+y) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp only [fold, center, mirror_apply, Pi.add_apply, Pi.sub_apply, m,
        flipCoord, ite_true, sign_flip hc, Int.cast_sub]
      have h : r * (c : ℝ) = 2 * (x i - z i) := hx.symm
      rw [mul_sub r (c : ℝ), h]
      ring
    · simp [fold, center, mirror_apply, m, flipCoord, hj]
  exact ⟨m, by simp [piece,he,hp]⟩

private theorem images_piece (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    {n : Tile d} {x : Vec d} (h : piece z r n f x ≠ 0) :
    images z r univ f x = piece z r n f x := by
  have he : index z r x = n := by
    by_contra hn
    exact h (piece_zero hr hf hn)
  simp [images,he]

private theorem flip_images (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    (i : Fin d) {x : Vec d} {c : ℤ}
    (hc : c = 1 ∨ c = -1) (hx : 2 * (x i - z i) = r * c) (y : Vec d) :
    images z r univ f (x + flipCoord i y) = -images z r univ f (x+y) := by
  have h (u : Vec d) (hu : images z r univ f (x+u) ≠ 0) :
      images z r univ f (x+flipCoord i u) = -images z r univ f (x+u) := by
    obtain ⟨m,hm⟩ := reflected_piece (f := f) i hc hx u (index z r (x+u))
    simp only [images, indicator_of_mem (mem_univ _)] at hu
    rw [images_piece hr hf (n := m) (by rw [hm]; exact neg_ne_zero.mpr hu),hm]
    simp [images]
  by_cases hy : images z r univ f (x+y) = 0
  · rw [hy,neg_zero]
    by_contra hn
    have hh := h _ hn
    rw [flip_twice,hy] at hh
    exact hn (neg_eq_zero.mp hh.symm)
  exact h y hy

/-- Pair the Gaussian displacements on either side of any incident face. -/
theorem average_boundary (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    (s : ℝ) (x : Vec d) (hx : x ∈ closure (openCube z r)) (hout : x ∉ openCube z r) :
    average s (images z r univ f) x = 0 := by
  obtain ⟨i,c,hc,he⟩ := face hr hx hout
  have hm := ((smooth_images hr hf univ).continuous.comp
    (continuous_const.add continuous_id : Continuous (fun y => x+y))).aestronglyMeasurable
    (μ := (Spectrum.heatLaw d s.toNNReal).map (flipCoord i))
  have h := integral_map (flip_meas i).aemeasurable hm
  rw [flip_law] at h
  change average s (images z r univ f) x =
    ∫ y, images z r univ f (x + flipCoord i y) ∂Spectrum.heatLaw d s.toNNReal at h
  simp_rw [flip_images hr hf i hc he, integral_neg] at h
  have hh : (2 : ℂ) * average s (images z r univ f) x = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

/-- The extension takes the prescribed values in the original tile. -/
theorem images_inside (hr : 0 < r) (x : Vec d) (hx : x ∈ openCube z r) :
    images z r univ f x = f x := by
  have hzero : fold z r 0 x = x := by
    ext i
    simp [fold, mirror_apply, center]
  have hi := fold_index hr (n := 0) (x := x) (by rwa [hzero])
  simp [images, hi, piece, hzero, parity]

end

end SpontaneousStochasticity.PathResults.HeatImages
