module

public import SpontaneousStochasticity.Blocks.Fields
public import Algsuperdiff.Section3.Provider.Stream.ShellSum
import SpontaneousStochasticity.Blocks.MomentTools
import SpontaneousStochasticity.Blocks.ValueMoments
import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Section5.Support.ShellPerturbation
import Homogenization.Geometry.ConvexDomain
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-! # The Lipschitz convention for the second-derivative size

The paper writes the second-derivative size of a shell on a cube
as the Lipschitz seminorm of its first derivative. For C² fields
this size is bounded by the classical second-derivative supremum
with a dimension-dependent constant.
-/

public section

namespace SpontaneousStochasticity.Blocks

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Support
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

/-- The exact derivative-size convention using the Lipschitz seminorm of
the first derivative for the second-order term. -/
@[expose] noncomputable def blockDerivativeLipschitzSize (ell : ℤ) (z : Vec d)
    (f : Vec d → Mat d) : ℝ :=
  let Q := openCube z ((3 : ℝ) ^ ell)
  (3 : ℝ) ^ ell * (⨆ x : Q, ShellField.matrixDerivativeNorm (fderiv ℝ f x.1)) +
    (3 : ℝ) ^ (2 * ell) *
      (⨆ p : {p : Q × Q // p.1 ≠ p.2}, ShellField.matrixDerivativeNorm
        (fderiv ℝ f p.1.1.1 - fderiv ℝ f p.1.2.1) / vecNorm (p.1.1.1 - p.1.2.1))

private theorem shellField_fderiv_eq (f : ShellField d) : fderiv ℝ f = f.deriv :=
  funext fun x => (f.hasFDerivAt x).fderiv

private theorem shellField_fderiv_fderiv_eq (f : ShellField d) :
    fderiv ℝ (fderiv ℝ f) = f.secondDeriv := by
  rw [shellField_fderiv_eq]
  exact funext fun x => (f.deriv_hasFDerivAt x).fderiv

private theorem openCube_block_convex (ell : ℤ) (z : Vec d) :
    Convex ℝ (openCube z ((3 : ℝ) ^ ell)) := by
  rw [← Gridholder.gridholder_cubeSetAt_eq_openCube, cubeSetAt_eq_translateSet]
  have he : translateSet z (openCubeSet (originCube d ell)) =
      (fun x => z + x) '' openCubeSet (originCube d ell) := by
    ext x
    change (∃ y ∈ openCubeSet (originCube d ell), x = y + z) ↔
      ∃ y ∈ openCubeSet (originCube d ell), z + y = x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, add_comm _ _⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, add_comm _ _⟩
  rw [he]
  exact (convex_openCubeSet (originCube d ell)).translate z

private theorem secondDeriv_on_cube_bddAbove (ell : ℤ) (z : Vec d) (f : ShellField d) :
    BddAbove (Set.range fun x : openCube z ((3 : ℝ) ^ ell) =>
      ShellField.matrixSecondDerivativeNorm (f.secondDeriv x.1)) := by
  refine ⟨localCubeSecondDerivNorm ell (ShellField.translate z f), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact matrixSecondDerivativeNorm_secondDeriv_le_localCubeSecondDerivNorm_at z ell f
    ((Gridholder.gridholder_cubeSetAt_eq_openCube z ell).symm ▸ x.2)

private theorem deriv_lipschitz_quotient_le (ell : ℤ) (z : Vec d) (f : ShellField d)
    (x y : openCube z ((3 : ℝ) ^ ell)) (hxy : x ≠ y) :
    ShellField.matrixDerivativeNorm (f.deriv x.1 - f.deriv y.1) / vecNorm (x.1 - y.1) ≤
      (d : ℝ) ^ 3 * (⨆ w : openCube z ((3 : ℝ) ^ ell),
        ShellField.matrixSecondDerivativeNorm (f.secondDeriv w.1)) := by
  let Q := openCube z ((3 : ℝ) ^ ell)
  let H := ⨆ w : Q, ShellField.matrixSecondDerivativeNorm (f.secondDeriv w.1)
  have hH : 0 ≤ H := Real.iSup_nonneg fun _ => ShellField.matrixSecondDerivativeNorm_nonneg _
  have hL (w : Vec d) (hw : w ∈ Q) : ‖f.secondDeriv w‖ ≤ (d : ℝ) * H :=
    (norm_le_dim_mul_matrixSecondDerivativeNorm _).trans
      (mul_le_mul_of_nonneg_left (le_ciSup (secondDeriv_on_cube_bddAbove ell z f) ⟨w, hw⟩)
        (Nat.cast_nonneg d))
  have hmv := (openCube_block_convex ell z).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := f.deriv) (f' := f.secondDeriv) (C := (d : ℝ) * H)
    (fun w _ => (f.deriv_hasFDerivAt w).hasFDerivWithinAt) hL y.2 x.2
  have hdist : 0 < vecNorm (x.1 - y.1) := by
    refine (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hxy (Subtype.ext h))).trans_le ?_
    exact ShellField.norm_vec_le_vecNorm _
  rw [div_le_iff₀ hdist]
  calc
    _ ≤ (d : ℝ) ^ 2 * ‖f.deriv x.1 - f.deriv y.1‖ := ShellField.matrixDerivativeNorm_le_sq_mul_norm _
    _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) * H * ‖x.1 - y.1‖) :=
      mul_le_mul_of_nonneg_left hmv (sq_nonneg _)
    _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) * H * vecNorm (x.1 - y.1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ShellField.norm_vec_le_vecNorm _)
        (mul_nonneg (Nat.cast_nonneg d) hH)) (sq_nonneg _)
    _ = _ := by ring

/-- On the shell carrier the paper's Lipschitz gauge is controlled by the
classical gauge, with a dimension-only constant. -/
theorem blockDerivativeLipschitzSize_le (ell : ℤ) (z : Vec d) (f : ShellField d) :
    blockDerivativeLipschitzSize ell z f ≤
      max 1 ((d : ℝ) ^ 3) * blockDerivativeSize ell z f := by
  let Q := openCube z ((3 : ℝ) ^ ell)
  let D := ⨆ x : Q, ShellField.matrixDerivativeNorm (f.deriv x.1)
  let H := ⨆ x : Q, ShellField.matrixSecondDerivativeNorm (f.secondDeriv x.1)
  let L := ⨆ p : {p : Q × Q // p.1 ≠ p.2}, ShellField.matrixDerivativeNorm
    (f.deriv p.1.1.1 - f.deriv p.1.2.1) / vecNorm (p.1.1.1 - p.1.2.1)
  have hD : 0 ≤ D := Real.iSup_nonneg fun _ => ShellField.matrixDerivativeNorm_nonneg _
  have hH : 0 ≤ H := Real.iSup_nonneg fun _ => ShellField.matrixSecondDerivativeNorm_nonneg _
  have hL : L ≤ (d : ℝ) ^ 3 * H := by
    by_cases h : Nonempty {p : Q × Q // p.1 ≠ p.2}
    · let := h
      exact ciSup_le fun p => deriv_lipschitz_quotient_le ell z f _ _ p.2
    · let : IsEmpty {p : Q × Q // p.1 ≠ p.2} := not_nonempty_iff.mp h
      dsimp only [L]
      rw [iSup_of_empty', Real.sSup_empty]
      exact mul_nonneg (by positivity) hH
  have h₁ := shellField_fderiv_eq f
  have h₂ := shellField_fderiv_fderiv_eq f
  have hF := congrArg (fun F : Vec d → ShellField.MatrixDerivative d =>
    (3 : ℝ) ^ ell * (⨆ x : Q, ShellField.matrixDerivativeNorm (F x.1))) h₁
  have hS := congrArg (fun F : Vec d → ShellField.MatrixSecondDerivative d =>
    (3 : ℝ) ^ (2 * ell) * (⨆ x : Q, ShellField.matrixSecondDerivativeNorm (F x.1))) h₂
  have hLip := congrArg (fun F : Vec d → ShellField.MatrixDerivative d =>
    (3 : ℝ) ^ (2 * ell) * (⨆ p : {p : Q × Q // p.1 ≠ p.2}, ShellField.matrixDerivativeNorm
      (F p.1.1.1 - F p.1.2.1) / vecNorm (p.1.1.1 - p.1.2.1))) h₁
  have hsize : blockDerivativeSize ell z f = (3 : ℝ) ^ ell * D + (3 : ℝ) ^ (2 * ell) * H :=
    congrArg₂ (· + ·) hF hS
  have hlipSize : blockDerivativeLipschitzSize ell z f =
      (3 : ℝ) ^ ell * D + (3 : ℝ) ^ (2 * ell) * L :=
    congrArg₂ (· + ·) hF hLip
  rw [hsize, hlipSize]
  rw [mul_add]
  apply add_le_add
  · exact le_mul_of_one_le_left (mul_nonneg (by positivity) hD) (le_max_left _ _)
  · calc
      _ ≤ (3 : ℝ) ^ (2 * ell) * ((d : ℝ) ^ 3 * H) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = (d : ℝ) ^ 3 * ((3 : ℝ) ^ (2 * ell) * H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) hH)

/-- The normalized complete finite increment in the smooth shell carrier
has exactly the values of the normalized upper block. -/
theorem normalizedUpperBlock_eq_shellField {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (j : ShellSequence d) :
    normalizedUpperBlock P hP nu m h h0 j =
      (ShellField.scale (effectiveDiffusivity P hP m nu : ℝ)⁻¹
        (shellIncrement j (m + h0) (m + h)) : Vec d → Mat d) := by
  funext x
  rw [normalizedUpperBlock, ShellField.scale_apply, shellIncrement_apply]

private theorem shellField_lipschitzSup_measurable (ell : ℤ) (z : Vec d) :
    Measurable (fun f : ShellField d =>
      ⨆ p : {p : openCube z ((3 : ℝ) ^ ell) × openCube z ((3 : ℝ) ^ ell) // p.1 ≠ p.2},
      ShellField.matrixDerivativeNorm (f.deriv p.1.1.1 - f.deriv p.1.2.1) /
        vecNorm (p.1.1.1 - p.1.2.1)) := by
  let Q := openCube z ((3 : ℝ) ^ ell)
  let T := {p : Q × Q // p.1 ≠ p.2}
  let x (p : T) : Vec d := p.1.1.1
  let y (p : T) : Vec d := p.1.2.1
  let G (f : ShellField d) (p : T) :=
    ShellField.matrixDerivativeNorm (f.deriv (x p) - f.deriv (y p)) / vecNorm (x p - y p)
  by_cases h : Nonempty T
  · let := h
    have hx : Continuous x := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hy : Continuous y := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hden (p : T) : vecNorm (x p - y p) ≠ 0 :=
      ne_of_gt ((norm_pos_iff.mpr (sub_ne_zero.mpr fun h => p.2 (Subtype.ext h))).trans_le
        (ShellField.norm_vec_le_vecNorm _))
    exact measurable_ciSup_of_continuous (F := G)
      (fun f => (ShellField.matrixDerivativeNorm_continuous.comp
        ((f.deriv.continuous.comp hx).sub (f.deriv.continuous.comp hy))).div
          (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm.comp (hx.sub hy)) hden)
      (fun f => ⟨(d : ℝ) ^ 3 * ⨆ w : Q, ShellField.matrixSecondDerivativeNorm (f.secondDeriv w.1), by
        rintro _ ⟨p, rfl⟩
        exact deriv_lipschitz_quotient_le ell z f _ _ p.2⟩)
      (fun p => ((ShellField.matrixDerivativeNorm_continuous.comp
        ((ShellField.continuous_eval_deriv (x p)).sub (ShellField.continuous_eval_deriv (y p)))).measurable).div
          measurable_const)
  · let : IsEmpty T := not_nonempty_iff.mp h
    change Measurable (fun f => ⨆ p : T, G f p)
    simp only [iSup_of_empty', measurable_const]

private theorem shellField_derivativeLipschitzSize_measurable (ell : ℤ) (z : Vec d) :
    Measurable (fun f : ShellField d => blockDerivativeLipschitzSize ell z f) := by
  let Q := openCube z ((3 : ℝ) ^ ell)
  let : Nonempty Q := ⟨⟨z, by
    intro i _
    change z i - (3 : ℝ) ^ ell / 2 < z i ∧ z i < z i + (3 : ℝ) ^ ell / 2
    exact ⟨sub_lt_self _ (by positivity), lt_add_of_pos_right _ (by positivity)⟩⟩⟩
  let F (f : ShellField d) (x : Q) := ShellField.matrixDerivativeNorm (f.deriv x.1)
  have hc (f : ShellField d) : Continuous (F f) :=
    ShellField.matrixDerivativeNorm_continuous.comp (f.deriv.continuous.comp continuous_subtype_val)
  have hb (f : ShellField d) : BddAbove (Set.range (F f)) := by
    refine ⟨localCubeDerivNorm ell (ShellField.translate z f), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact matrixDerivativeNorm_deriv_le_localCubeDerivNorm_at z ell f
      ((Gridholder.gridholder_cubeSetAt_eq_openCube z ell).symm ▸ x.2)
  have hm (x : Q) : Measurable (fun f => F f x) :=
    (ShellField.matrixDerivativeNorm_continuous.comp (ShellField.continuous_eval_deriv x.1)).measurable
  simp only [blockDerivativeLipschitzSize, shellField_fderiv_eq]
  exact (measurable_const.mul (measurable_ciSup_of_continuous hc hb hm)).add
    (measurable_const.mul (shellField_lipschitzSup_measurable ell z))

/-- The derivative size in the Lipschitz convention is measurable on the
canonical shell space. -/
theorem normalizedUpperBlock_derivativeLipschitzSize_measurable {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 ell : ℤ) (z : Vec d) :
    Measurable (fun j => blockDerivativeLipschitzSize ell z (normalizedUpperBlock P hP nu m h h0 j)) := by
  let c := (effectiveDiffusivity P hP m nu : ℝ)⁻¹
  let F (j : ShellSequence d) := ShellField.scale c (shellIncrement j (m + h0) (m + h))
  have hm : Measurable F := by
    refine Shell.measurable_shellField_iff_eval.2 fun x => ?_
    have he (j : ShellSequence d) : F j x = c • finiteShellIncrement j (m + h0) (m + h) x := by
      change ShellField.scale c (shellIncrement j (m + h0) (m + h)) x = _
      rw [ShellField.scale_apply, shellIncrement_apply]
    simp_rw [he]
    exact (continuous_const_smul c : Continuous (fun A : Mat d => c • A)).measurable.comp
      (measurable_finite_increment_eval (m + h0) (m + h) x)
  simp_rw [normalizedUpperBlock_eq_shellField]
  exact (shellField_derivativeLipschitzSize_measurable ell z).comp hm

/-- Both terms of the Lipschitz derivative gauge are nonnegative. -/
theorem blockDerivativeLipschitzSize_nonneg (ell : ℤ) (z : Vec d) (f : Vec d → Mat d) :
    0 ≤ blockDerivativeLipschitzSize ell z f := by
  unfold blockDerivativeLipschitzSize
  exact add_nonneg
    (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => ShellField.matrixDerivativeNorm_nonneg _))
    (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ =>
      div_nonneg (ShellField.matrixDerivativeNorm_nonneg _) (vecNorm_nonneg _)))

end SpontaneousStochasticity.Blocks
