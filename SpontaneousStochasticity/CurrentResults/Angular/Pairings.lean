module

public import SpontaneousStochasticity.CurrentResults.Angular.Images

/-! # The three pairings with a translated scalar -/

@[expose] public section

namespace SpontaneousStochasticity.CurrentResults.Angular

noncomputable section

open Filter Homogenization MeasureTheory TemperedDistribution TopologicalSpace Yaglom
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ}

local notation "E" => EVec d
local notation "L²" => Lp ℂ 2 (volume : Measure E)

variable {q s N A G : ℝ} {χ f h : Vec d → ℝ} {a : CurrentImage d}
  {g : WholeL2 d} {v w : Lp ℂ 2 (volume : Measure (EVec d))}

/-- Real duality in a single coordinate. -/
def pair (a v : L²) := (inner ℂ a v).re

theorem dual_of_images {ψ : Vec d → Vec d} {V : CurrentImage d}
    (hV : ∀ i, Image (1 - s) (fun x => ψ x i) (V i)) :
    DualValue s a ψ (∑ i, pair (a i) (V i)) := by
  choose b hb hB using hV
  exact ⟨b, V, fun i => ⟨hb i, hB i⟩, (Complex.re_sum _ _).symm⟩

/-- Uniqueness of each scalar image fixes the value of the vector pairing. -/
theorem dual_eq {ψ : Vec d → Vec d} {V : CurrentImage d} {z : ℝ}
    (hz : DualValue s a ψ z) (hV : ∀ i, Image (1 - s) (fun x => ψ x i) (V i)) :
    z = ∑ i, pair (a i) (V i) := by
  obtain ⟨b, B, hb, rfl⟩ := hz
  have he : B = V := funext fun i =>
    Image.unique ⟨b i, hb i⟩ (hV i)
  rw [he, Complex.re_sum]
  rfl

theorem dual_single (i : Fin d) (hv : Image (1 - s) f v) :
    DualValue s a (fun x j => if j = i then f x else 0) (pair (a i) v) := by
  let V : CurrentImage d := fun j => if j = i then v else 0
  have hV (j : Fin d) : Image (1 - s) (fun x => if j = i then f x else 0) (V j) := by
    by_cases hj : j = i
    · simpa only [V, ite_eq_left hj] using hv
    · simpa only [V, ite_eq_right hj] using (image_zero (q := 1 - s) (d := d))
  have he : (∑ j, pair (a j) (V j)) = pair (a i) v := by
    rw [Finset.sum_eq_single i]
    · simp [V]
    · intro j _ hj
      simp [V, hj, pair]
    · simp
  rw [← he]
  exact dual_of_images hV

namespace Window

variable (M : Window q χ)

/-- The vector pairing with the windowed current. -/
def vec (a : CurrentImage d) (v : L²) : E :=
  WithLp.toLp 2 (fun i => pair (a i) (M.T v))

/-- The window derivative paired with the current. -/
def correction (a : CurrentImage d) (v : L²) : ℝ :=
  ∑ i, pair (a i) (M.D i v)

/-- Source pairing after subtracting the window derivative. -/
def rhs (a : CurrentImage d) (g : WholeL2 d) (f : Vec d → ℝ) (v : L²) : ℝ :=
  (∫ x, χ x * g x * f x) - M.correction a v

theorem vec_sub (a : CurrentImage d) (v w : L²) :
    M.vec a v - M.vec a w = M.vec a (v - w) := by
  ext i
  change pair (a i) (M.T v) - pair (a i) (M.T w) = pair (a i) (M.T (v - w))
  rw [map_sub, pair, pair, pair, inner_sub_right, Complex.sub_re]

theorem source (hq : 0 ≤ q) (g : WholeL2 d) (hv : Image q f v) :
    Integrable (fun x => χ x * g x * f x) ∧
    |∫ x, χ x * g x * f x| ≤ ‖g‖ * ‖M.T v‖ := by
  have he : (fun x => χ x * g x * f x) = fun x => g x * (χ x * f x) := by
    funext x
    ring
  rw [he]
  exact (M.mul hv).source hq g

theorem rhs_sub (hq : 0 ≤ q) (a : CurrentImage d) (g : WholeL2 d)
    (hv : Image q f v) (hw : Image q h w) :
    M.rhs a g f v - M.rhs a g h w = M.rhs a g (fun x => f x - h x) (v - w) := by
  have he : M.correction a (v - w) = M.correction a v - M.correction a w := by
    simp only [correction, pair, map_sub, inner_sub_right, Complex.sub_re, Finset.sum_sub_distrib]
  unfold rhs
  simp only [he, mul_sub]
  rw [integral_sub (M.source hq g hv).1 (M.source hq g hw).1]
  ring

private theorem component_le (ha : Real.sqrt (∑ i, ‖a i‖ ^ 2) ≤ A)
    (i : Fin d) (T : L² →L[ℂ] L²) (v : L²) :
    |pair (a i) (T v)| ≤ A * ‖T‖ * ‖v‖ := by
  have hi : ‖a i‖ ≤ A := by
    refine le_trans ?_ ha
    exact (Real.sqrt_sq (norm_nonneg (a i))).symm.trans_le
      (Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg ‖a j‖) (Finset.mem_univ i)))
  rw [mul_assoc]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul hi (T.le_opNorm _) (norm_nonneg _) ((norm_nonneg _).trans hi)))

theorem vec_le (ha : Real.sqrt (∑ i, ‖a i‖ ^ 2) ≤ A) (v : L²) :
    ‖M.vec a v‖ ≤ (∑ _i : Fin d, A * ‖M.T‖) * ‖v‖ := by
  have he : M.vec a v = ∑ i, pair (a i) (M.T v) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [vec, Finset.sum_apply, Pi.single_apply]
  rw [he, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simpa only [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    using component_le ha i M.T v

theorem rhs_le (hq : 0 ≤ q) (ha : Real.sqrt (∑ i, ‖a i‖ ^ 2) ≤ A)
    (hg : ‖g‖ ≤ G) (hv : Image q f v) :
    |M.rhs a g f v| ≤ (G * ‖M.T‖ + ∑ i, A * ‖M.D i‖) * ‖v‖ := by
  rw [add_mul, Finset.sum_mul]
  apply (abs_sub _ _).trans
  refine add_le_add ((M.source hq g hv).2.trans ?_) ?_
  · rw [mul_assoc]
    exact mul_le_mul hg (M.T.le_opNorm _) (norm_nonneg _) ((norm_nonneg _).trans hg)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => component_le ha i (M.D i) v)

/-- A single bound independent of the scalar, the current and the source neighbourhood. -/
def cost (A G : ℝ) : ℝ :=
  (∑ _i : Fin d, A * ‖M.T‖) + (G * ‖M.T‖ + ∑ i, A * ‖M.D i‖)

theorem cost_nonneg (hA : 0 ≤ A) (hG : 0 ≤ G) : 0 ≤ M.cost A G := by
  unfold cost
  positivity

/-- Joint continuity of the flux and the corrected source in the scalar test. -/
theorem difference (hq : 0 ≤ q) (ha : Real.sqrt (∑ i, ‖a i‖ ^ 2) ≤ A)
    (hg : ‖g‖ ≤ G) (hv : Image q f v) (hw : Image q h w)
    (hb : HasSobolevNormLE q (fun x => f x - h x) N) :
    ‖M.vec a v - M.vec a w‖ + |M.rhs a g f v - M.rhs a g h w| ≤ M.cost A G * N := by
  rw [M.vec_sub, M.rhs_sub hq a g hv hw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hv.sub hw).le hb)
    (M.cost_nonneg ((Real.sqrt_nonneg _).trans ha) ((norm_nonneg _).trans hg)))
  rw [cost, add_mul]
  exact add_le_add (M.vec_le ha _) (M.rhs_le hq ha hg (hv.sub hw))

end Window

end

end SpontaneousStochasticity.CurrentResults.Angular
