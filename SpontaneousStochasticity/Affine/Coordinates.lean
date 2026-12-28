module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Book.Ch02.MultiscaleEllipticity
public import Algsuperdiff.Section4.Support.Dirichlet
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Ambient.ScalarMatrix
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Casts
import Homogenization.Geometry.Translation

/-!
# Centered coordinates for a translated open cube

Extending the coefficient by the identity outside the given cube yields a
coherent coefficient family in the centered frame. The coefficient, the
Sobolev function, and the zero-trace tests agree in the original coordinates
on the cube where the weak problem is posed.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book MeasureTheory
open Algsuperdiff.Section4.Support

variable {d : ℕ} {a : CoeffField d} {lam Lam : ℝ} {z : Vec d} {j : ℤ}

private theorem affine_centered_domain (z : Vec d) (j : ℤ) :
    openCube z ((3 : ℝ) ^ j) =
      translateSet z ((Ch02.cubeDomain (originCube d j) : Set (Vec d))) := by
  rw [Ch02.cubeDomain_coe, ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube]

private theorem affine_translate_mem_cube {x : Vec d}
    (hx : x ∈ openCubeSet (originCube d j)) :
    x + z ∈ openCube z ((3 : ℝ) ^ j) := by
  rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, mem_translateSet_iff_sub_mem,
    add_sub_cancel_right]
  exact hx

private theorem affine_measurable_extension {U : Set (Vec d)}
    (hU : MeasurableSet U) (ha : IsEllipticFieldOn lam Lam U a) :
    Measurable (extendByIdCoeffField U a) := by
  classical
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have hm : Measurable (fun x => if x ∈ U then a x i j else 0) :=
    (measurable_pi_iff.mp ((measurable_pi_iff.mp ha.1) i)) j
  have he : (fun x => extendByIdCoeffField U a x i j) =
      (fun x => if x ∈ U then a x i j else 0) +
        Uᶜ.indicator (fun _ => (1 : Mat d) i j) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [he]
  exact hm.add (measurable_const.indicator hU.compl)

/-- The coefficient family of the translated cube in its own centered
coordinates. The identity extension fixes representatives outside the cube. -/
noncomputable def centeredAffineCoeffFamily
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha : IsEllipticFieldOn lam Lam (openCube z ((3 : ℝ) ^ j)) a) :
    Ch02.TriadicCoeffFamily d := by
  let U := openCube z ((3 : ℝ) ^ j)
  let A := fun x => extendByIdCoeffField U a (x + z)
  have hU : MeasurableSet U := measurableSet_of_isEllipticFieldOn ha
  have hA : Measurable A :=
    (affine_measurable_extension hU ha).comp (measurable_id.add_const z)
  have hl : 0 < min lam 1 := lt_min hlam zero_lt_one
  have hell (x : Vec d) : IsEllipticMatrix (min lam 1) (max Lam 1) (A x) := by
    by_cases hx : x + z ∈ U
    · simpa only [A, extendByIdCoeffField_apply_of_mem hx] using
        (ha.2 (x + z) hx).mono hl (min_le_left _ _) (le_max_left _ _)
    · have hI : IsEllipticMatrix 1 1 (1 : Mat d) := by
        simpa only [scalarMatrix, one_smul] using isEllipticMatrix_scalarMatrix (d := d) zero_lt_one
      simpa only [A, extendByIdCoeffField_apply_of_not_mem hx] using
        hI.mono hl (min_le_right _ _) (le_max_right _ _)
  refine ⟨fun Q => {
    toCoeffField := A
    lam := min lam 1
    Lam := max Lam 1
    lam_pos := hl
    lam_le_Lam := (min_le_left _ _).trans (hLam.trans (le_max_left _ _))
    aeStronglyMeasurable := ?_
    aeElliptic := Filter.Eventually.of_forall hell }, fun _ => Filter.EventuallyEq.rfl⟩
  intro i j
  have hm := (((measurable_pi_iff.mp hA) i) |> measurable_pi_iff.mp) j
  have he : (fun x => restrictCoeffField (Ch02.cubeDomain Q : Set (Vec d)) A x i j) =
      (Ch02.cubeDomain Q : Set (Vec d)).indicator (fun x => A x i j) := by
    funext x
    by_cases hx : x ∈ openCubeSet Q <;>
      simp [restrictCoeffField, hx]
  rw [he]
  exact (hm.indicator (Ch02.cubeDomain Q).measurableSet).aestronglyMeasurable

/-- On the centered cube the coefficient recovers the original pointwise
representative after translation. -/
theorem centered_affine_coeff_apply (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha : IsEllipticFieldOn lam Lam (openCube z ((3 : ℝ) ^ j)) a) {x : Vec d}
    (hx : x ∈ openCubeSet (originCube d j)) :
    ((centeredAffineCoeffFamily hlam hLam ha).coeffOn (originCube d j)).toCoeffField x =
      a (x + z) := by
  unfold centeredAffineCoeffFamily
  change extendByIdCoeffField (openCube z ((3 : ℝ) ^ j)) a (x + z) = a (x + z)
  exact extendByIdCoeffField_apply_of_mem (affine_translate_mem_cube hx)

theorem centered_affine_coeff_elliptic (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha : IsEllipticFieldOn lam Lam (openCube z ((3 : ℝ) ^ j)) a) :
    IsEllipticFieldOn lam Lam (openCubeSet (originCube d j))
      ((centeredAffineCoeffFamily hlam hLam ha).coeffOn (originCube d j)).toCoeffField := by
  classical
  refine ⟨?_, fun x hx => ?_⟩
  · unfold centeredAffineCoeffFamily
    change Measurable (fun x i k => if x ∈ openCubeSet (originCube d j) then
      extendByIdCoeffField (openCube z ((3 : ℝ) ^ j)) a (x + z) i k else 0)
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k => ?_
    have h := (affine_measurable_extension (measurableSet_of_isEllipticFieldOn ha) ha).comp
      (measurable_id.add_const z)
    have hm := (measurable_pi_iff.mp ((measurable_pi_iff.mp h) i)) k
    exact hm.ite (measurableSet_openCubeSet _) measurable_const
  · rw [centered_affine_coeff_apply hlam hLam ha hx]
    exact ha.2 _ (affine_translate_mem_cube hx)

theorem centered_affine_symm_part (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha : IsEllipticFieldOn lam Lam (openCube z ((3 : ℝ) ^ j)) a) {nu : ℝ}
    (h : ∀ x ∈ openCube z ((3 : ℝ) ^ j), symmPart (a x) = nu • (1 : Mat d)) :
    ∀ᵐ x ∂volumeMeasureOn (openCubeSet (originCube d j)),
      symmPart (((centeredAffineCoeffFamily hlam hLam ha).coeffOn
        (originCube d j)).toCoeffField x) = nu • (1 : Mat d) := by
  filter_upwards [self_mem_ae_restrict (measurableSet_openCubeSet (originCube d j))] with x hx
  rw [centered_affine_coeff_apply hlam hLam ha hx]
  exact h _ (affine_translate_mem_cube hx)

/-- Translation of an (H^1) function into the centered frame. -/
noncomputable def centeredAffineH1 (z : Vec d) (j : ℤ)
    (u : H1Function (openCube z ((3 : ℝ) ^ j))) :
    H1Function (Ch02.cubeDomain (originCube d j) : Set (Vec d)) :=
  (Ch03.castH1Domain (affine_centered_domain z j) u).untranslate z

theorem centered_affine_h1_value (u : H1Function (openCube z ((3 : ℝ) ^ j))) (x : Vec d) :
    (centeredAffineH1 z j u).toFun x = u.toFun (x + z) := by
  rw [centeredAffineH1, H1Function.untranslate_toFun, Ch03.castH1Domain_toFun]

theorem centered_affine_h1_grad (u : H1Function (openCube z ((3 : ℝ) ^ j))) (x : Vec d) :
    (centeredAffineH1 z j u).grad x = u.grad (x + z) := by
  rw [centeredAffineH1, H1Function.untranslate_grad, Ch03.castH1Domain_grad]

/-- The homogeneous weak equation transports to the centered frame. -/
theorem centered_affine_homogeneous (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha : IsEllipticFieldOn lam Lam (openCube z ((3 : ℝ) ^ j)) a)
    {u : H1Function (openCube z ((3 : ℝ) ^ j))}
    (hu : IsDivFormWeakSolutionOn a (openCube z ((3 : ℝ) ^ j)) u 0) :
    let Q := originCube d j
    IsDivFormWeakSolutionOn ((centeredAffineCoeffFamily hlam hLam ha).coeffOn Q).toCoeffField
      (Ch02.cubeDomain Q : Set (Vec d)) (centeredAffineH1 z j u) 0 := by
  dsimp only
  intro φ
  let Q := originCube d j
  let w := Ch03.castH10Domain (affine_centered_domain z j).symm (φ.translate z)
  have hw := hu w
  simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at hw ⊢
  let I := fun x => vecDot (matVecMul (a x) (u.grad x)) (w.toH1Function.grad x)
  have htranslate := setIntegral_comp_addRight_translateSet z (Ch02.cubeDomain Q : Set (Vec d)) I
  rw [← affine_centered_domain] at htranslate
  calc
    _ = ∫ x in (Ch02.cubeDomain Q : Set (Vec d)), I (x + z) := by
      apply setIntegral_congr_fun (Ch02.cubeDomain Q).measurableSet
      intro x hx
      change vecDot
        (matVecMul (((centeredAffineCoeffFamily hlam hLam ha).coeffOn (originCube d j)).toCoeffField x)
          ((centeredAffineH1 z j u).grad x)) (φ.grad x) = I (x + z)
      rw [centered_affine_coeff_apply hlam hLam ha (by simpa only [Ch02.cubeDomain_coe] using hx),
        centered_affine_h1_grad]
      simp only [I, w, Ch03.castH10Domain_toH1Function_grad,
        H10Function.translate_toH1Function, H1Function.translate_grad, add_sub_cancel_right]
    _ = _ := htranslate.trans hw

theorem centered_affine_laplace
    {u : H1Function (openCube z ((3 : ℝ) ^ j))}
    (hu : IsWeaklyHarmonicOn (openCube z ((3 : ℝ) ^ j)) u) :
    IsWeaklyHarmonicOn (Ch02.cubeDomain (originCube d j) : Set (Vec d))
      (centeredAffineH1 z j u) := by
  intro φ
  let Q := originCube d j
  let w := Ch03.castH10Domain (affine_centered_domain z j).symm (φ.translate z)
  let I := fun x => vecDot (u.grad x) (w.toH1Function.grad x)
  have htranslate := setIntegral_comp_addRight_translateSet z (Ch02.cubeDomain Q : Set (Vec d)) I
  rw [← affine_centered_domain] at htranslate
  calc
    _ = ∫ x in (Ch02.cubeDomain Q : Set (Vec d)), I (x + z) := by
      apply setIntegral_congr_fun (Ch02.cubeDomain Q).measurableSet
      intro x _
      simp only [I, w, centered_affine_h1_grad, Ch03.castH10Domain_toH1Function_grad,
        H10Function.translate_toH1Function, H1Function.translate_grad, add_sub_cancel_right]
    _ = _ := htranslate.trans (hu w)

/-- The difference of two functions with equal traces remains zero-trace
after translation to the centered frame. -/
theorem centered_affine_same_trace
    {u v : H1Function (openCube z ((3 : ℝ) ^ j))}
    (h : HasZeroTraceDifferenceOn (openCube z ((3 : ℝ) ^ j)) u v) :
    HasZeroTraceDifferenceOn (Ch02.cubeDomain (originCube d j) : Set (Vec d))
      (centeredAffineH1 z j u) (centeredAffineH1 z j v) := by
  obtain ⟨w, hw, hgw⟩ := h
  let w₀ := (Ch03.castH10Domain (affine_centered_domain z j) w).untranslate z
  refine ⟨w₀, fun x => ?_, fun x => ?_⟩
  · simpa only [centered_affine_h1_value, w₀, H10Function.untranslate_toH1Function,
      H1Function.untranslate_toFun, Ch03.castH10Domain_toH1Function_toFun] using hw (x + z)
  · simpa only [centered_affine_h1_grad, w₀, H10Function.untranslate_toH1Function,
      H1Function.untranslate_grad, Ch03.castH10Domain_toH1Function_grad] using hgw (x + z)

end SpontaneousStochasticity.Affine
