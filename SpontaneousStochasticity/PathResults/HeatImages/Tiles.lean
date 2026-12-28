module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat

/-! # Affine charts for the odd extension of a cube test -/

public section

namespace SpontaneousStochasticity.PathResults.HeatImages

open Homogenization MeasureTheory Set Filter Sharp
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {z : Vec d} {r : ℝ} {f : Wave d}

abbrev Tile (d : ℕ) := Fin d → ℤ

@[expose] def index (z : Vec d) (r : ℝ) (x : Vec d) : Tile d :=
  fun i => ⌊(x i - (z i - r/2)) / r⌋

@[expose] def parity (n : Tile d) : ℝ := ∏ i, (-1 : ℝ) ^ n i

theorem parity_abs (n : Tile d) : |parity n| = 1 := by
  simp [parity, Finset.abs_prod]

/-- Reflection of the coordinates with odd indices is an isometry in the sup norm. -/
@[expose] def mirror (n : Tile d) : Vec d ≃ₗᵢ[ℝ] Vec d := by
  let L : Vec d →ₗ[ℝ] Vec d :=
    { toFun := fun x i => (-1 : ℝ) ^ n i * x i
      map_add' := by intro x y; ext i; simp [mul_add]
      map_smul' := by intro c x; ext i; simp [mul_left_comm] }
  have hi : Function.Involutive L := by
    intro x
    ext i
    change (-1 : ℝ) ^ n i * ((-1 : ℝ) ^ n i * x i) = _
    rw [neg_one_zpow_eq_ite]
    split <;> simp
  have hl (x : Vec d) : ‖L x‖ ≤ ‖x‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    change ‖(-1 : ℝ) ^ n i * x i‖ ≤ _
    simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
  exact ⟨LinearEquiv.ofInvolutive L hi, fun x =>
    le_antisymm (hl x) (by change ‖x‖ ≤ ‖L x‖; simpa only [hi x] using hl (L x))⟩

theorem mirror_apply (n : Tile d) (x : Vec d) (i : Fin d) :
    mirror n x i = (-1 : ℝ) ^ n i * x i := rfl

@[expose] def center (z : Vec d) (r : ℝ) (n : Tile d) : Vec d :=
  fun i => z i + r * n i

@[expose] def fold (z : Vec d) (r : ℝ) (n : Tile d) (x : Vec d) : Vec d :=
  z + mirror n (x - center z r n)

@[expose] def piece (z : Vec d) (r : ℝ) (n : Tile d) (f : Wave d) : Wave d :=
  fun x => parity n • f (fold z r n x)

/-- A selection of tiles, used also for compact truncations. -/
@[expose] def images (z : Vec d) (r : ℝ) (A : Set (Tile d)) (f : Wave d) : Wave d :=
  fun x => (A.indicator (fun n => piece z r n f x)) (index z r x)

theorem odd_eq (hr : 0 < r) :
    oddExtension z r f = images z r univ f := by
  funext x
  rw [images, indicator_of_mem (mem_univ _), piece, Complex.real_smul]
  unfold oddExtension
  dsimp only
  congr 2
  ext i
  simp only [fold, Pi.add_apply, mirror_apply, Pi.sub_apply, center, index, Int.fract]
  field_simp
  ring

theorem fold_index (hr : 0 < r) {x : Vec d} {n : Tile d}
    (h : fold z r n x ∈ openCube z r) : index z r x = n := by
  ext i
  have hi := h i (mem_univ i)
  simp only [fold, Pi.add_apply, mirror_apply, Pi.sub_apply, center, mem_Ioo] at hi
  apply Int.floor_eq_iff.mpr
  rw [le_div_iff₀ hr, div_lt_iff₀ hr]
  rw [neg_one_zpow_eq_ite] at hi
  split at hi <;> constructor <;> linarith

theorem piece_zero (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    {x : Vec d} {n : Tile d} (h : index z r x ≠ n) : piece z r n f x = 0 := by
  have hz : f (fold z r n x) = 0 := by
    by_contra hn
    exact h (fold_index hr (hf.2.2 (subset_closure hn)))
  simp [piece, hz]

private theorem index_near (z : Vec d) (r : ℝ) (x : Vec d) :
    ∃ S : Set (Tile d), S.Finite ∧ ∀ᶠ y in 𝓝 x, index z r y ∈ S := by
  let t (y : Vec d) (i : Fin d) := (y i - (z i - r/2)) / r
  let a : Tile d := fun i => ⌊t x i - 1⌋
  let b : Tile d := fun i => ⌊t x i + 1⌋
  refine ⟨Set.pi univ (fun i => Icc (a i) (b i)), Set.Finite.pi (fun i => finite_Icc ..), ?_⟩
  have h : ∀ᶠ y in 𝓝 x, ∀ i, t x i - 1 < t y i ∧ t y i < t x i + 1 := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun y => t y i) := by unfold t; fun_prop
    exact hc.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [h] with y hy
  exact fun i _ => ⟨Int.floor_mono (hy i).1.le, Int.floor_mono (hy i).2.le⟩

/-- Even on a face, one fixed affine chart describes the function locally.
All competing tiles vanish there by the support hypothesis. -/
theorem images_near (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    (A : Set (Tile d)) (x : Vec d) :
    images z r A f =ᶠ[𝓝 x] A.indicator (fun n => piece z r n f) (index z r x) := by
  classical
  obtain ⟨S,hS,hx⟩ := index_near z r x
  have hzero : ∀ᶠ y in 𝓝 x, ∀ n ∈ S, index z r x ≠ n → piece z r n f y = 0 := by
    refine hS.eventually_all.mpr fun n _ => ?_
    by_cases hn : index z r x = n
    · exact Eventually.of_forall fun _ h => (h hn).elim
    have hc : Continuous (fold z r n) := by unfold fold; fun_prop
    have hout : fold z r n x ∉ tsupport f := fun h => hn (fold_index hr (hf.2.2 h))
    filter_upwards [hc.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hout)]
      with y hy _
    have hz : f (fold z r n y) = 0 := by
      by_contra h
      exact hy (subset_closure h)
    simp [piece, hz]
  filter_upwards [hx,hzero] with y hy hz
  unfold images
  by_cases he : index z r x = index z r y
  · rw [he]
    simp only [indicator]
    split <;> rfl
  · simp only [indicator, hz _ hy he]
    split_ifs <;> simp_all only [Pi.zero_apply, piece_zero hr hf (Ne.symm he)]

theorem smooth_fold (z : Vec d) (r : ℝ) (n : Tile d) :
    ContDiff ℝ (⊤ : ℕ∞) (fold z r n) :=
  contDiff_const.add ((mirror n).contDiff.comp (contDiff_id.sub contDiff_const))

theorem smooth_piece (z : Vec d) (r : ℝ) (n : Tile d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (piece z r n f) := by
  exact (contDiff_const (c := parity n)).smul (hf.comp (smooth_fold z r n))

theorem smooth_images (hr : 0 < r) (hf : smoothTest (openCube z r) f) (A : Set (Tile d)) :
    ContDiff ℝ (⊤ : ℕ∞) (images z r A f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h := images_near hr hf A x
  refine ContDiffAt.congr_of_eventuallyEq ?_ h
  by_cases hm : index z r x ∈ A
  · rw [indicator_of_mem hm]
    exact (smooth_piece z r _ hf.1).contDiffAt
  · rw [indicator_of_notMem hm]
    exact contDiffAt_const

theorem iterated_piece (z : Vec d) (r : ℝ) (n : Tile d) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : ℕ) (x : Vec d) :
    ‖iteratedFDeriv ℝ k (piece z r n f) x‖ =
      ‖iteratedFDeriv ℝ k f (fold z r n x)‖ := by
  let g := fun y => f (z + y)
  let u := g ∘ mirror n
  have hc : ContDiff ℝ k (f ∘ fold z r n) :=
    (hf.of_le (by simp)).comp ((smooth_fold z r n).of_le (by simp))
  change ‖iteratedFDeriv ℝ k (parity n • (f ∘ fold z r n)) x‖ = _
  rw [iteratedFDeriv_const_smul_apply hc.contDiffAt, norm_smul, Real.norm_eq_abs,
    parity_abs, one_mul]
  change ‖iteratedFDeriv ℝ k (fun y => u (y + -center z r n)) x‖ = _
  rw [iteratedFDeriv_comp_add_right, show u = g ∘ mirror n from rfl,
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  unfold g
  rw [iteratedFDeriv_comp_add_left]
  rfl

/-- All derivative bounds are independent of the number of retained images. -/
theorem iterated_images_le (hr : 0 < r) (hf : smoothTest (openCube z r) f)
    (A : Set (Tile d)) (k : ℕ) {B : ℝ} (hB : ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B)
    (x : Vec d) : ‖iteratedFDeriv ℝ k (images z r A f) x‖ ≤ B := by
  rw [((images_near hr hf A x).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  by_cases hm : index z r x ∈ A
  · rw [indicator_of_mem hm, iterated_piece z r _ hf.1]
    exact hB _
  · rw [indicator_of_notMem hm, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact (norm_nonneg _).trans (hB x)

theorem compact_images (hf : smoothTest (openCube z r) f)
    {A : Set (Tile d)} (hA : A.Finite) : HasCompactSupport (images z r A f) := by
  have h (n : Tile d) : HasCompactSupport (piece z r n f) := by
    let e := ((Homeomorph.addRight (-(center z r n))).trans
      (mirror n).toHomeomorph).trans (Homeomorph.addLeft z)
    exact (hf.2.1.comp_homeomorph e).comp_left (g := fun w => parity n • w) (smul_zero _)
  apply HasCompactSupport.of_support_subset_isCompact
    (hA.isCompact_biUnion (fun n _ => h n))
  intro x hx
  by_cases hm : index z r x ∈ A
  · refine mem_biUnion hm (subset_closure ?_)
    simpa only [Function.mem_support, images, indicator_of_mem hm] using hx
  · exact (hx (indicator_of_notMem hm _)).elim

end

end SpontaneousStochasticity.PathResults.HeatImages
