module

public import SpontaneousStochasticity.Affine.OpenCubeApproximation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Homogenization.Book.Ch02.Theorems.HomogenizationError.AEEq
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Translation
public import SpontaneousStochasticity.Tiling.Transpose

/-!
# Fixed-cutoff defect depth

The depth counts scales relative to the cutoff. The tests use the descendant
grid centered at the observation point.
-/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Set
open Homogenization.Book.Ch02

/-- Least scale gap at which every subsequent centered defect passes the
bound. The depth is infinite if no gap passes. -/
@[expose] noncomputable def fixedCutoffDepth (r : ℤ) (α δ : ℝ) (η : ℤ → ℝ) : ℕ∞ :=
  open Classical in
  if h : ∃ k : ℕ, ∀ j : ℤ, r + (k : ℤ) ≤ j → η j ≤ δ * (3 : ℝ) ^ (-α * (j - r : ℤ))
  then (Nat.find h : ℕ∞)
  else ⊤

/-- Interpret the depth using the physical open cubes and their centered
descendant grids. The bounds can vary with the cube. -/
@[expose] noncomputable def openCubeFixedCutoffDepth {d : ℕ} [NeZero d]
    (a : CoeffField d) (r : ℤ) (z : Vec d) (s α δ : ℝ)
    (lam Lam : ℤ → ℝ) (hlam : ∀ j, 0 < lam j) (hLam : ∀ j, lam j ≤ Lam j)
    (ha : ∀ j : ℤ, IsEllipticFieldOn (lam j) (Lam j) (openCube z ((3 : ℝ) ^ j)) a) :
    ℕ∞ :=
  fixedCutoffDepth r α δ fun j => Affine.openCubeAffineDefect (hlam j) (hLam j) (ha j) s

/-- A finite sublevel is exactly the family of tests starting at that scale. -/
theorem fixedCutoffDepth_le_natCast_iff (r : ℤ) (α δ : ℝ) (η : ℤ → ℝ) (k : ℕ) :
    fixedCutoffDepth r α δ η ≤ (k : ℕ∞) ↔
      ∀ j : ℤ, r + (k : ℤ) ≤ j → η j ≤ δ * (3 : ℝ) ^ (-α * (j - r : ℤ)) := by
  classical
  unfold fixedCutoffDepth
  split_ifs with h
  · rw [Nat.cast_le]
    constructor
    · intro hk j hj
      apply Nat.find_spec h j
      exact (add_le_add_right (Int.ofNat_le.mpr hk) r).trans hj
    · exact Nat.find_min' h
  · simpa only [top_le_iff, ENat.natCast_ne_top, false_iff] using fun hk => h ⟨k, hk⟩

/-- The depth tail is the countable union of failing tests at and above
the indicated gap, including when the depth is infinite. -/
theorem fixedCutoffDepth_tail_set {Ω : Type*} (r : ℤ) (α δ : ℝ) (η : Ω → ℤ → ℝ) (k : ℕ) :
    {ω | (k : ℕ∞) < fixedCutoffDepth r α δ (η ω)} =
      ⋃ n : ℕ, {ω | δ * (3 : ℝ) ^ (-α * ((k + n : ℕ) : ℝ)) <
        η ω (r + ((k + n : ℕ) : ℤ))} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion, lt_iff_not_ge, fixedCutoffDepth_le_natCast_iff,
    not_forall]
  constructor
  · rintro ⟨j, hj, hjη⟩
    let n := (j - r - (k : ℤ)).toNat
    have hn : r + ((k + n : ℕ) : ℤ) = j := by
      dsimp only [n]
      omega
    refine ⟨n, ?_⟩
    have hs : ((k + n : ℕ) : ℝ) = ((j - r : ℤ) : ℝ) := by
      exact_mod_cast (show ((k + n : ℕ) : ℤ) = j - r by omega)
    rw [hn, hs]
    exact hjη
  · rintro ⟨n, hn⟩
    refine ⟨r + ((k + n : ℕ) : ℤ), by omega, ?_⟩
    simpa only [add_sub_cancel_left, Int.cast_natCast] using hn

/-- Countably many measurable per-scale defects give a measurable depth. -/
theorem measurable_fixedCutoffDepth {Ω : Type*} [MeasurableSpace Ω]
    (r : ℤ) (α δ : ℝ) (η : Ω → ℤ → ℝ) (hη : ∀ j, Measurable (η · j)) :
    Measurable (fun ω => fixedCutoffDepth r α δ (η ω)) := by
  let D := fun ω => fixedCutoffDepth r α δ (η ω)
  have ht (k : ℕ) : MeasurableSet {ω | (k : ℕ∞) < D ω} := by
    change MeasurableSet {ω | (k : ℕ∞) < fixedCutoffDepth r α δ (η ω)}
    rw [fixedCutoffDepth_tail_set]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (hη _)
  apply ENat.measurable_iff.mpr
  intro k
  cases k with
  | zero =>
    convert (ht 0).compl using 1
    ext ω
    simp only [preimage, mem_singleton_iff, mem_compl_iff, mem_ofPred_eq, not_lt, Nat.cast_zero,
      le_zero_iff, D]
  | succ k =>
    convert (ht k).diff (ht (k + 1)) using 1
    ext ω
    simp only [preimage, mem_singleton_iff, mem_sdiff, mem_ofPred_eq, not_lt]
    change D ω = (↑(k + 1) : ℕ∞) ↔ (k : ℕ∞) < D ω ∧ D ω ≤ (↑(k + 1) : ℕ∞)
    generalize D ω = l
    induction l using ENat.recTopCoe with
    | top => simp only [ENat.top_ne_natCast, top_le_iff, ENat.natCast_ne_top, and_false]
    | coe l =>
      simp only [Nat.cast_inj, Nat.cast_lt, Nat.cast_le]
      omega

private theorem fixed_translateCube_zero {d : ℕ} (Q : Homogenization.TriadicCube d) :
    translateCube (0 : Fin d → ℤ) Q = Q := by
  cases Q
  simp [translateCube]

private theorem fixed_descendantTranslationShift_zero {d : ℕ} (n : ℕ) :
    descendantTranslationShift n (0 : Fin d → ℤ) = 0 := by
  ext i
  simp [descendantTranslationShift]

/-- Translating the cube and translating the coefficient give the same
fixed-cutoff defect, with independent ellipticity witnesses. -/
theorem fixed_openCube_defect_translate {d : ℕ} [NeZero d] (a : CoeffField d)
    (j : ℤ) (z v : Vec d) (s : ℝ) {l L l' L' : ℝ}
    (hl : 0 < l) (hL : l ≤ L) (hl' : 0 < l') (hL' : l' ≤ L')
    (ha : IsEllipticFieldOn l L (openCube (z + v) ((3 : ℝ) ^ j)) a)
    (ha' : IsEllipticFieldOn l' L' (openCube z ((3 : ℝ) ^ j)) (translateCoeffField v a)) :
    Affine.openCubeAffineDefect hl hL ha s = Affine.openCubeAffineDefect hl' hL' ha' s := by
  let Q := originCube d j
  let A := Affine.centeredAffineCoeffFamily hl hL ha
  let B := Affine.centeredAffineCoeffFamily hl' hL' ha'
  have h := HomogenizationErrorOnCube_translateCube_of_normalizedBlockResponseMax
    A B 0 Q (1 / 32) .infinity (.finite 2) (scalarMatrix s) (fun n R hR => by
      rw [fixed_descendantTranslationShift_zero, fixed_translateCube_zero]
      unfold Book.Ch02.normalizedBlockResponseMax Book.Ch02.normalizedBlockResponseValueSet
      have he : CoeffOn.AEEq (A.coeffOn R) (B.coeffOn R) := by
        have hk : Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg n)
        have hs := openCubeSet_subset_of_mem_descendantsAtScale hk hR
        filter_upwards [A.restrictsTo_descendant hk hR, B.restrictsTo_descendant hk hR,
          ae_restrict_mem (measurableSet_openCubeSet R)] with x hA hB hx
        calc
          (A.coeffOn R).toCoeffField x = (A.coeffOn Q).toCoeffField x := hA
          _ = a (x + (z + v)) := Affine.centered_affine_coeff_apply hl hL ha (hs hx)
          _ = (translateCoeffField v a) (x + z) := by
            change a (x + (z + v)) = a ((x + z) + v)
            rw [add_assoc]
          _ = (B.coeffOn Q).toCoeffField x := (Affine.centered_affine_coeff_apply hl' hL' ha' (hs hx)).symm
          _ = (B.coeffOn R).toCoeffField x := hB.symm
      simp only [doubledResponseJ_eq_ofAEEq he])
  rw [fixed_translateCube_zero] at h
  exact h

/-- Pointwise covariance of the least depth, including the infinite case. -/
theorem openCube_fixedCutoffDepth_translate {d : ℕ} [NeZero d] (a : CoeffField d)
    (r : ℤ) (z v : Vec d) (s α δ : ℝ) (l L l' L' : ℤ → ℝ)
    (hl : ∀ j, 0 < l j) (hL : ∀ j, l j ≤ L j) (hl' : ∀ j, 0 < l' j) (hL' : ∀ j, l' j ≤ L' j)
    (ha : ∀ j : ℤ, IsEllipticFieldOn (l j) (L j) (openCube (z + v) ((3 : ℝ) ^ j)) a)
    (ha' : ∀ j : ℤ, IsEllipticFieldOn (l' j) (L' j) (openCube z ((3 : ℝ) ^ j))
      (translateCoeffField v a)) :
    openCubeFixedCutoffDepth a r (z + v) s α δ l L hl hL ha =
      openCubeFixedCutoffDepth (translateCoeffField v a) r z s α δ l' L' hl' hL' ha' := by
  unfold openCubeFixedCutoffDepth
  exact congrArg (fixedCutoffDepth r α δ)
    (funext fun j => fixed_openCube_defect_translate a j z v s (hl j) (hL j) (hl' j)
      (hL' j) (ha j) (ha' j))

/-- Lemma 4.6(i): the defect does not change under transposition. -/
theorem fixed_multiscale_defect_transpose {d : ℕ} [NeZero d] (Q : Homogenization.TriadicCube d)
    (a : TriadicCoeffFamily d) (s : {s : ℝ // 0 < s}) (t : ℝ) (p q : Homogenization.Book.Ch02.MultiscaleExponent) :
    HomogenizationErrorOnCube Q t p q (Tiling.tilingTransposeFamily a) (scalarMatrix s) =
      HomogenizationErrorOnCube Q t p q a (scalarMatrix s) := by
  have h := HomogenizationErrorOnCube_translateCube_of_normalizedBlockResponseMax
    (Tiling.tilingTransposeFamily a) a 0 Q t p q (scalarMatrix s) (fun n R _ => by
      rw [fixed_descendantTranslationShift_zero, fixed_translateCube_zero]
      exact Tiling.tiling_cubeDefect_transpose R a s)
  rw [fixed_translateCube_zero] at h
  exact h

end SpontaneousStochasticity.Fixed
