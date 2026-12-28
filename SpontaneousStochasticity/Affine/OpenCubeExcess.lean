module

public import SpontaneousStochasticity.Affine.OpenCubeApproximation
import SpontaneousStochasticity.Affine.ExcessDecay

/-!
# Affine excess on concentric translated cubes

The estimated excess uses the physical normalized affine distance at each
scale. The gradient average is on the physical middle cube.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book
open Algsuperdiff.Section4.Support

/-- Two affine excess inequalities on concentric translated cubes. -/
theorem exists_openCube_fixed_cutoff_affine_excess (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (j : ℤ) (a : CoeffField d) (nu s₀ : ℝ),
      0 < nu → 0 < s₀ → ∀ {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam),
      let U := openCube z ((3 : ℝ) ^ j)
      ∀ (ha : IsEllipticFieldOn lam Lam U a),
      (∀ x ∈ U, symmPart (a x) = nu • (1 : Mat d)) →
      let η := openCubeAffineDefect hlam hLam ha s₀
      η ≤ 1 → ∀ (u : H1Function U), IsDivFormWeakSolutionOn a U u 0 →
      ∀ c g, IsAffineMinimizer U u.toFun c g →
      ∀ b : ℤ, 2 ≤ b →
        let E := affineExcessScaled j U u.toFun
        affineExcessScaled (j - b) (openCube z ((3 : ℝ) ^ (j - b))) u.toFun ≤
          C * (3 : ℝ) ^ (-b) * E +
            C * Real.rpow 3 ((1 + (d : ℝ) / 2) * (b : ℝ)) * η * (E + slopeMagnitude g) ∧
        (nu / s₀) * volumeAverage (openCube z ((3 : ℝ) ^ (j - 1)))
          (fun x => vecNormSq (u.grad x)) ≤ C * (E + slopeMagnitude g) ^ 2 := by
  obtain ⟨C, hC, hcenter⟩ := exists_triadic_fixed_cutoff_affine_excess d
  refine ⟨C, hC, ?_⟩
  intro z j a nu s₀ hnu hs₀ lam Lam hlam hLam
  dsimp only
  intro ha hs hη u hu c g hmin b hb
  let A := centeredAffineCoeffFamily hlam hLam ha
  let u₀ := centeredAffineSolution hlam hLam ha u hu
  have hu₀ : u₀.toH1 = centeredAffineH1 z j u := centered_affine_solution_toH1 _ _ _ _ _
  have hf : u₀.toH1.toFun = fun x => u.toFun (x + z) := by
    funext x
    rw [hu₀, centered_affine_h1_value]
  have hg : (fun x => vecNormSq (u₀.toH1.grad x)) = fun x => vecNormSq (u.grad (x + z)) := by
    funext x
    rw [hu₀, centered_affine_h1_grad]
  have hmin₀ : IsAffineMinimizer (openCubeSet (originCube d j)) u₀.toH1.toFun
      (c + vecDot g z) g := by
    rw [hf]
    exact affine_openCube_minimizer hmin
  have h := hcenter j A nu s₀ hnu hs₀ hη u₀ (centered_affine_symm_part hlam hLam ha hs)
    (centered_affine_coeff_elliptic hlam hLam ha) _ _ hmin₀ b hb
  dsimp only at h
  rw [hf, hg] at h
  rw [affine_openCube_excess z (j - b), affine_openCube_excess z j, affine_openCube_average]
  exact h

/-- Harmonic approximation and excess decay on open cubes: three clauses with a common
dimensional constant. -/
theorem exists_openCube_harmonic_approximation_and_excess_decay (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (j : ℤ) (a : CoeffField d) (nu s₀ : ℝ),
      0 < nu → 0 < s₀ → ∀ {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam),
      let U := openCube z ((3 : ℝ) ^ j)
      ∀ (ha : IsEllipticFieldOn lam Lam U a),
      (∀ x ∈ U, symmPart (a x) = nu • (1 : Mat d)) →
      let η := openCubeAffineDefect hlam hLam ha s₀
      (∀ u v : H1Function U, IsDivFormWeakSolutionOn a U u 0 →
        IsWeaklyHarmonicOn U v → HasZeroTraceDifferenceOn U u v →
        ((3 : ℝ) ^ j)⁻¹ * normalizedL2On U (fun x => u.toFun x - v.toFun x) ≤
          C * η * Real.sqrt (nu / s₀) *
            Real.sqrt (volumeAverage U (fun x => vecNormSq (u.grad x)))) ∧
      (∀ (u l : H1Function U) (e : Vec d), (∀ x, l.grad x = e) →
        IsDivFormWeakSolutionOn a U u 0 → HasZeroTraceDifferenceOn U u l →
        let Q := originCube d j
        let A := centeredAffineCoeffFamily hlam hLam ha
        nu * volumeAverage U (fun x => vecNormSq (u.grad x)) ≤
          vecDot e (matVecMul (Ch02.bCoarse (Ch02.cubeDomain Q) (A.coeffOn Q)) e) ∧
        ((3 : ℝ) ^ j)⁻¹ * normalizedL2On U (fun x => u.toFun x - l.toFun x) ≤
          C * Real.sqrt (vecNormSq e) * η * (1 + η)) ∧
      (η ≤ 1 → ∀ (u : H1Function U), IsDivFormWeakSolutionOn a U u 0 →
        ∀ c g, IsAffineMinimizer U u.toFun c g → ∀ b : ℤ, 2 ≤ b →
        let E := affineExcessScaled j U u.toFun
        affineExcessScaled (j - b) (openCube z ((3 : ℝ) ^ (j - b))) u.toFun ≤
          C * (3 : ℝ) ^ (-b) * E +
            C * Real.rpow 3 ((1 + (d : ℝ) / 2) * (b : ℝ)) * η * (E + slopeMagnitude g) ∧
        (nu / s₀) * volumeAverage (openCube z ((3 : ℝ) ^ (j - 1)))
          (fun x => vecNormSq (u.grad x)) ≤ C * (E + slopeMagnitude g) ^ 2) := by
  obtain ⟨A, hA, happ⟩ := exists_openCube_harmonic_approximation d
  obtain ⟨B, hB, hcorr⟩ := exists_openCube_affine_corrector_decay d
  obtain ⟨D, hD, hexc⟩ := exists_openCube_fixed_cutoff_affine_excess d
  let C := A + B + D
  have hAC : A ≤ C := by dsimp [C]; linarith only [hB, hD]
  have hBC : B ≤ C := by dsimp [C]; linarith only [hA, hD]
  have hDC : D ≤ C := by dsimp [C]; linarith only [hA, hB]
  refine ⟨C, by positivity, ?_⟩
  intro z j a nu s₀ hnu hs₀ lam Lam hlam hLam
  dsimp only
  intro ha hs
  have hη := openCube_affine_defect_nonneg hlam hLam ha hs₀
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv ht
    exact (happ z j a nu s₀ hnu hs₀ hlam hLam ha hs u v hu hv ht).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hη) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
  · intro u l e hl hu ht
    obtain ⟨he, h⟩ := hcorr z j a nu s₀ hnu hs₀ hlam hLam ha hs u l e hl hu ht
    exact ⟨he, h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC (Real.sqrt_nonneg _)) hη)
      (by positivity))⟩
  · intro hη₁ u hu c g hmin b hb
    obtain ⟨hx, he⟩ := hexc z j a nu s₀ hnu hs₀ hlam hLam ha hs hη₁ u hu c g hmin b hb
    have hE : 0 ≤ affineExcessScaled j (openCube z ((3 : ℝ) ^ j)) u.toFun :=
      mul_nonneg (zpow_pos (by norm_num) _).le (affineExcessRaw_nonneg _ _)
    refine ⟨hx.trans (add_le_add ?_ ?_), he.trans (mul_le_mul_of_nonneg_right hDC (sq_nonneg _))⟩
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hDC (zpow_pos (by norm_num) _).le) hE
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC (Real.rpow_nonneg (by norm_num) _)) hη)
        (add_nonneg hE (slopeMagnitude_nonneg _))

end SpontaneousStochasticity.Affine
