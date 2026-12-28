module

public import SpontaneousStochasticity.Affine.Approximation
public import SpontaneousStochasticity.Affine.Coordinates
public import SpontaneousStochasticity.Affine.NormTransport
import SpontaneousStochasticity.Affine.Energy
import SpontaneousStochasticity.Tiling.Index
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitHarmonic
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.Energy
import Homogenization.CoarseGraining.ThetaEllipticity

/-!
# Harmonic approximation on translated cubes

The descendants for the defect of a translated cube are taken in the cube's
centered coordinates. The potential norms and gradient averages are on the
physical open cube.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book MeasureTheory
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Support

variable {d : ℕ} {a : CoeffField d} {lam Lam : ℝ} {z : Vec d} {j : ℤ}

/-- The multiscale defect with the descendant grid centered at the given cube. -/
@[expose] noncomputable def openCubeAffineDefect [NeZero d] (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha : IsEllipticFieldOn lam Lam (openCube z ((3 : ℝ) ^ j)) a) (s₀ : ℝ) : ℝ :=
  Ch02.HomogenizationErrorOnCube (originCube d j) (1 / 32) .infinity (.finite 2)
    (centeredAffineCoeffFamily hlam hLam ha) (scalarMatrix s₀)

/-- Package the translated weak solution as a centered cube solution. -/
noncomputable def centeredAffineSolution (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha : IsEllipticFieldOn lam Lam (openCube z ((3 : ℝ) ^ j)) a)
    (u : H1Function (openCube z ((3 : ℝ) ^ j)))
    (hu : IsDivFormWeakSolutionOn a (openCube z ((3 : ℝ) ^ j)) u 0) :
    Ch03.CubeSolution (originCube d j) (centeredAffineCoeffFamily hlam hLam ha) where
  toH1 := centeredAffineH1 z j u
  isHarmonic := by
    refine ⟨⟨centeredAffineH1 z j u, rfl⟩, fun φ => ?_⟩
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using
      centered_affine_homogeneous hlam hLam ha hu φ

theorem centered_affine_solution_toH1 (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha : IsEllipticFieldOn lam Lam (openCube z ((3 : ℝ) ^ j)) a)
    (u : H1Function (openCube z ((3 : ℝ) ^ j)))
    (hu : IsDivFormWeakSolutionOn a (openCube z ((3 : ℝ) ^ j)) u 0) :
    (centeredAffineSolution hlam hLam ha u hu).toH1 = centeredAffineH1 z j u := by
  unfold centeredAffineSolution
  rfl

private theorem affine_openCube_difference_norm
    (u v : H1Function (openCube z ((3 : ℝ) ^ j))) :
    normalizedL2On (openCube z ((3 : ℝ) ^ j)) (fun x => u.toFun x - v.toFun x) =
      cubeLpNorm (originCube d j) 2
        (fun x => (centeredAffineH1 z j u).toFun x - (centeredAffineH1 z j v).toFun x) := by
  have he : (fun x => (centeredAffineH1 z j u).toFun x - (centeredAffineH1 z j v).toFun x) =
      fun x => u.toFun (x + z) - v.toFun (x + z) := by
    funext x
    rw [centered_affine_h1_value, centered_affine_h1_value]
  rw [affine_openCube_normalizedL2, ← he]
  exact affine_origin_normalizedL2_eq_cubeLpNorm j
    ((centeredAffineH1 z j u).memL2.sub (centeredAffineH1 z j v).memL2)

private theorem affine_openCube_gradient_average
    (u : H1Function (openCube z ((3 : ℝ) ^ j))) :
    volumeAverage (openCube z ((3 : ℝ) ^ j)) (fun x => vecNormSq (u.grad x)) =
      cubeAverage (originCube d j) (fun x => vecNormSq ((centeredAffineH1 z j u).grad x)) := by
  rw [affine_openCube_average]
  simp only [centered_affine_h1_grad]

/-- Harmonic approximation on every translated open cube at every positive reference value. -/
theorem exists_openCube_harmonic_approximation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (j : ℤ) (a : CoeffField d) (nu s₀ : ℝ),
      0 < nu → 0 < s₀ → ∀ {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam),
      let U := openCube z ((3 : ℝ) ^ j)
      ∀ (ha : IsEllipticFieldOn lam Lam U a),
      (∀ x ∈ U, symmPart (a x) = nu • (1 : Mat d)) →
      ∀ u v : H1Function U, IsDivFormWeakSolutionOn a U u 0 →
        IsWeaklyHarmonicOn U v → HasZeroTraceDifferenceOn U u v →
        ((3 : ℝ) ^ j)⁻¹ * normalizedL2On U (fun x => u.toFun x - v.toFun x) ≤
          C * openCubeAffineDefect hlam hLam ha s₀ * Real.sqrt (nu / s₀) *
            Real.sqrt (volumeAverage U (fun x => vecNormSq (u.grad x))) := by
  obtain ⟨C, hC, happ⟩ := exists_triadic_harmonic_approximation d
  refine ⟨C, hC, ?_⟩
  intro z j a nu s₀ hnu hs₀ lam Lam hlam hLam
  dsimp only
  intro ha hs u v hu hv ht
  let A := centeredAffineCoeffFamily hlam hLam ha
  let Q := originCube d j
  let u₀ := centeredAffineH1 z j u
  let v₀ := centeredAffineH1 z j v
  have hU : Ch03.IsForcedEquation Q A u₀ 0 := by
    intro w
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using
      centered_affine_homogeneous hlam hLam ha hu w
  have hv₀ := centered_affine_laplace hv
  have hV : Ch03.IsConstantCoeffForcedEquation Q (scalarComparator (d := d) hs₀) v₀ 0 := by
    intro w
    simpa only [scalarComparator_matrix, matVecMul_scalarMatrix, vecDot_smul_left,
      integral_const_mul, Pi.zero_apply, vecDot_zero_left, integral_zero, mul_zero] using
      congrArg (s₀ * ·) (hv₀ w)
  rw [affine_openCube_difference_norm, affine_openCube_gradient_average]
  exact happ j A nu s₀ hnu hs₀ u₀ v₀ hU hV (centered_affine_same_trace ht)
    (centered_affine_symm_part hlam hLam ha hs)

theorem openCube_affine_defect_nonneg [NeZero d] (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha : IsEllipticFieldOn lam Lam (openCube z ((3 : ℝ) ^ j)) a) {s₀ : ℝ}
    (hs₀ : 0 < s₀) : 0 ≤ openCubeAffineDefect hlam hLam ha s₀ := by
  let Q := originCube d j
  let A := centeredAffineCoeffFamily hlam hLam ha
  have hidx := (Tiling.tiling_index_weights Q A ⟨s₀, hs₀⟩
    (by norm_num : (0 : ℝ) < 1 / 32)).2.2
  rw [show (2 : ℝ) * (1 / 32) = 1 / 16 by norm_num] at hidx
  exact (Ch02.HomogenizationErrorOnCube_infinity_one_nonneg Q A (scalarMatrix s₀)
    (by norm_num : (0 : ℝ) < 1 / 16)).trans hidx

/-- The affine corrector decay estimate on open cubes, for the solution with affine trace. -/
theorem exists_openCube_affine_corrector_decay (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (j : ℤ) (a : CoeffField d) (nu s₀ : ℝ),
      0 < nu → 0 < s₀ → ∀ {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam),
      let U := openCube z ((3 : ℝ) ^ j)
      ∀ (ha : IsEllipticFieldOn lam Lam U a),
      (∀ x ∈ U, symmPart (a x) = nu • (1 : Mat d)) →
      ∀ (u l : H1Function U) (e : Vec d), (∀ x, l.grad x = e) →
        IsDivFormWeakSolutionOn a U u 0 → HasZeroTraceDifferenceOn U u l →
        let Q := originCube d j
        let A := centeredAffineCoeffFamily hlam hLam ha
        let η := openCubeAffineDefect hlam hLam ha s₀
        nu * volumeAverage U (fun x => vecNormSq (u.grad x)) ≤
          vecDot e (matVecMul (Ch02.bCoarse (Ch02.cubeDomain Q) (A.coeffOn Q)) e) ∧
        ((3 : ℝ) ^ j)⁻¹ * normalizedL2On U (fun x => u.toFun x - l.toFun x) ≤
          C * Real.sqrt (vecNormSq e) * η * (1 + η) := by
  obtain ⟨C, hC, hc⟩ := exists_triadic_affine_corrector_decay d
  refine ⟨C, hC, ?_⟩
  intro z j a nu s₀ hnu hs₀ lam Lam hlam hLam
  dsimp only
  intro ha hs u l e hl hu ht
  let Q := originCube d j
  let A := centeredAffineCoeffFamily hlam hLam ha
  let u₀ := centeredAffineSolution hlam hLam ha u hu
  let l₀ := centeredAffineH1 z j l
  have hu₀ : u₀.toH1 = centeredAffineH1 z j u := centered_affine_solution_toH1 _ _ _ _ _
  have hl₀ (x : Vec d) : l₀.grad x = e := by
    exact (centered_affine_h1_grad l x).trans (hl (x + z))
  have ht₀ : HasZeroTraceDifferenceOn (Ch02.cubeDomain Q : Set (Vec d)) u₀.toH1 l₀ :=
    hu₀ ▸ centered_affine_same_trace ht
  have hsA := centered_affine_symm_part hlam hLam ha hs
  have hA := centered_affine_coeff_elliptic hlam hLam ha
  have hcorrector := hc j A nu s₀ hnu hs₀ u₀ l₀ e hl₀ ht₀ hsA hA
  obtain ⟨w, _, hw⟩ := ht₀
  have hgrad (x : Vec d) : u₀.toH1.grad x = e + w.toH1Function.grad x := by rw [hw x, hl₀ x]
  have henergy := affine_dirichlet_energy_le_bCoarse (Ch02.cubeDomain Q) (A.coeffOn Q) u₀ hA e w hgrad
  have hvalue : Ch02.variationEnergyValue (Ch02.cubeDomain Q) (A.coeffOn Q) u₀ =
      volumeAverage (openCubeSet Q)
        (coefficientEnergyDensity (A.coeffOn Q).toCoeffField u₀.toH1.grad) :=
    rfl
  have henergyAE :
      coefficientEnergyDensity (A.coeffOn Q).toCoeffField u₀.toH1.grad
        =ᵐ[volumeMeasureOn (openCubeSet Q)] (nu • (fun x => vecNormSq (u₀.toH1.grad x))) := by
    filter_upwards [hsA] with x hx
    change coefficientEnergyDensity (A.coeffOn Q).toCoeffField u₀.toH1.grad x =
      nu * vecNormSq (u₀.toH1.grad x)
    rw [coefficientEnergyDensity, hx, matVecMul_smul_one, vecDot_smul_right, vecNormSq]
  rw [hvalue, Ch03.volumeAverage_eq_of_ae_eq henergyAE, volumeAverage_smul, hu₀] at henergy
  constructor
  · rw [affine_openCube_gradient_average]
    simpa only [smul_eq_mul, volumeAverage, cubeAverage, volume_openCubeSet_eq_volume_cubeSet,
      volume_cubeSet_toReal, setIntegral_cubeSet_eq_setIntegral_openCubeSet, Q] using henergy
  · rw [hu₀] at hcorrector
    rw [affine_openCube_difference_norm]
    exact hcorrector

end SpontaneousStochasticity.Affine
