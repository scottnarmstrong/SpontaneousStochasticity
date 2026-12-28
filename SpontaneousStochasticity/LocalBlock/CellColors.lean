module

public import SpontaneousStochasticity.Shell.WindowIndependence
public import SpontaneousStochasticity.Classical.CubeGeometry
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Homogenization.Ambient.HilbertFinite
import Mathlib.Data.Int.DivMod

/-! # Separation of cells of a common residue color -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02

/-- Two distinct integer indices with matching coordinate residues differ
by at least one full color period in some coordinate. -/
theorem localBlock_color_center_gap {d : ℕ} {a b : Fin d → ℤ}
    (q : ℤ) (hq : 0 < q) (hab : a ≠ b) (hcolor : ∀ i, a i % q = b i % q) :
    ∃ i : Fin d, (q : ℝ) ≤ |(a i : ℝ) - (b i : ℝ)| := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, a i ≠ b i := not_forall.mp (mt funext hab)
  have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hcolor i)
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero he
  have hk₀ : k ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hk
    exact hi (sub_eq_zero.mp hk)
  have hk₁ : (1 : ℝ) ≤ |(k : ℝ)| := by
    rcases lt_or_gt_of_ne hk₀ with h | h
    · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      rw [abs_of_nonpos (by linarith only [h'])]
      linarith only [h']
    · have h' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      exact h'.trans (le_abs_self _)
  have hkR : ((a i : ℝ) - (b i : ℝ)) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
  refine ⟨i, ?_⟩
  rw [hkR, abs_mul, abs_of_nonneg (by exact_mod_cast hq.le : (0 : ℝ) ≤ q)]
  exact le_mul_of_one_le_right (by exact_mod_cast hq.le) hk₁

/-- When the side of each test window is R, the same-color windows have
separation at least B*q - R, where B is the lattice spacing. -/
theorem localBlock_color_window_separation {d : ℕ} {a b : Fin d → ℤ}
    (q : ℤ) (hq : 0 < q) (hab : a ≠ b) (hcolor : ∀ i, a i % q = b i % q)
    {B R : ℝ} (hB : 0 < B) {x y : Vec d}
    (hx : x ∈ openCube (fun i => B * (a i : ℝ)) R)
    (hy : y ∈ openCube (fun i => B * (b i : ℝ)) R) :
    B * (q : ℝ) - R ≤ vecNorm (x - y) := by
  obtain ⟨i, hi⟩ := localBlock_color_center_gap q hq hab hcolor
  have hl := Set.mem_pi.1 hx i (Set.mem_univ _)
  have hr := Set.mem_pi.1 hy i (Set.mem_univ _)
  change B * (a i : ℝ) - R / 2 < x i ∧ x i < B * (a i : ℝ) + R / 2 at hl
  change B * (b i : ℝ) - R / 2 < y i ∧ y i < B * (b i : ℝ) + R / 2 at hr
  have hc : B * (q : ℝ) - R ≤ |x i - y i| := by
    rcases le_total (a i : ℝ) (b i : ℝ) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hi
      have hh := mul_le_mul_of_nonneg_left hi hB.le
      rw [mul_neg, mul_sub] at hh
      exact (show B * (q : ℝ) - R ≤ -(x i - y i) by linarith only [hh, hl.2, hr.1]).trans
        (neg_le_abs _)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hi
      have hh := mul_le_mul_of_nonneg_left hi hB.le
      rw [mul_sub] at hh
      exact (show B * (q : ℝ) - R ≤ x i - y i by linarith only [hh, hl.1, hr.2]).trans
        (le_abs_self _)
  refine hc.trans ?_
  change |(x - y) i| ≤ vecNorm (x - y)
  exact (norm_le_pi_norm (x - y) i).trans (HilbertVec.norm_le_norm_ofVec (x - y))

/-- Lower-shell windows indexed by one residue color are jointly
independent when their geometric separation reaches the cutoff range.
This applies to both the parent windows and the child windows. -/
theorem localBlock_iIndep_color_windows {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (q : ℤ) (hq : 0 < q) {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    (hsep : Real.sqrt (d : ℝ) * (3 : ℝ) ^ m ≤ B * (q : ℝ) - R)
    (r : Fin d → ℤ) :
    ProbabilityTheory.iIndep
      (fun a : {a : Fin d → ℤ // ∀ i, a i % q = r i} =>
        Shell.lowerSigma m (openCube (fun i => B * (a.1 i : ℝ)) R)) P.toMeasure := by
  apply Shell.iIndep_lowerSigma_of_separated hP m
  · intro a
    rw [Classical.openCube_eq_supBall _ hR]
    exact measurableSet_ball
  intro a b hab x y hx hy
  exact hsep.trans (localBlock_color_window_separation q hq
    (fun h => hab (Subtype.ext h)) (fun i => (a.2 i).trans (b.2 i).symm) hB hx hy)

end SpontaneousStochasticity.LocalBlock
