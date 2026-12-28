module

public import SpontaneousStochasticity.Affine.OpenCubeApproximation

/-! # The two affine estimates on a cube -/

public section

namespace SpontaneousStochasticity.Deductions.Slopes

open Homogenization Homogenization.Book Algsuperdiff.Section4.Support SpontaneousStochasticity.Affine

/-- Lemma 4.9 (ii), the concentric excess and the interior energy estimate. -/
abbrev AffineExcessInput : Prop := ∀ (d : ℕ) [NeZero d],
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
          (fun x => vecNormSq (u.grad x)) ≤ C * (E + slopeMagnitude g) ^ 2

/-- Lemma 4.9 (i), the energy and norm estimates for affine Dirichlet data. -/
abbrev AffineDirichletInput : Prop := ∀ (d : ℕ) [NeZero d],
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
          C * Real.sqrt (vecNormSq e) * η * (1 + η)

end SpontaneousStochasticity.Deductions.Slopes
