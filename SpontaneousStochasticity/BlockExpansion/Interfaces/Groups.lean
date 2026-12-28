module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
public import SpontaneousStochasticity.LocalBlock.CellMatrix

/-! # Localization, affine data and the first moment across a block -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing
open Interfaces.Common Interfaces.Contract Interfaces.Dirmean Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- A full group, including those points whose partition functions may be zero
on the support of the large-scale test. -/
def IsGroup (m k : ℤ) (x : Vec d) (G : Finset (Vec d)) : Prop :=
  OnGrid (m + k) x ∧ ∀ y, y ∈ G ↔ OnGrid (m - 1) y ∧ y ∈ cube x (m + k)

/-- The group centers, their disjoint groups and their union in Step 1. -/
def GroupCover (m h k l : ℤ) (X S : Finset (Vec d)) (G : Vec d → Finset (Vec d)) : Prop :=
  let meets := fun y => (openCube y ((2/3) * (3 : ℝ) ^ m) ∩ cube (0 : Vec d) (m+h)).Nonempty
  (∀ x, x ∈ X ↔ OnGrid (m+k) x ∧
    ∃ y, OnGrid (m-1) y ∧ y ∈ cube x (m+k) ∧ meets y) ∧
  (∀ x ∈ X, IsGroup m k x (G x) ∧ (G x).card = 3 ^ (d * (k+1).toNat) ∧
    cube x (m+k+l+1) ⊆ cube (0 : Vec d) (m+h+1)) ∧
  (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → Disjoint (G x) (G x')) ∧
  (∀ y, y ∈ S ↔ ∃ x ∈ X, y ∈ G x) ∧
  (∀ y, OnGrid (m-1) y → meets y → y ∈ S) ∧
  X.card ≤ 3 ^ (d * (h-k+1).toNat) ∧ S.card ≤ 3 ^ (d * (h+2).toNat)

/-- Proposition 5.3, Step 1. Localization to complete groups gives an estimate
for the supremum by a weighted sum of the old scores. -/
def localizationStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar → ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ m h k l : ℤ, 2 ≤ k → 2 ≤ l → k+l+2 ≤ h →
    ∃ (X S : Finset (Vec d)) (G : Vec d → Finset (Vec d)), GroupCover m h k l X S G ∧
    (∀ (B : ℝ) (χ : Vec d → ℝ), isDirichletCellBump m B χ →
      let V := cube (0 : Vec d) (m+h)
      ∀ f : Vec d → ℝ, IntegrableOn f V →
        volumeAverage V f = (3 : ℝ) ^ (-(d : ℤ) * h) *
          ∑ y ∈ S, volumeAverage (cube y m) (fun x => χ (x - y) * V.indicator f x)) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → (h : ℝ) ≤ (Real.sqrt γ)⁻¹ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)), ∀ᵐ ω ∂P.toMeasure,
      localPairingRandomScore hP R (m+h) ν 0 ω ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-(d : ℤ) * h)) *
          ∑ y ∈ S, (1 + derivativeSize hP ν m h (cube y (m+1)) ω) ^ 2 *
            localPairingRandomScore hP R m ν y ω

/-- Proposition 5.3, Step 2. At the cutoff itself the localized affine
matrix has almost scalar mean and square-root fluctuations on arbitrary groups. -/
def matrixSumStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar → ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∀ B : ℝ, 0 < B → ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (χ : Vec d → ℝ) (hχ : isDirichletCellBump (m+0) B χ),
      let s := effectiveDiffusivity P hP m ν
      let M := fun y ω => LocalBlock.localBlock_cellMatrix m 0 ν s B χ hχ
        (ShellField.translateSequence y ω)
      let ρ := localPairingFourthMoment hP R m ν
      ρ < ∞ ∧
      (∀ y, ∃ K : ShellSequence d → ℝ, (∀ ω, 0 ≤ K ω) ∧ Moment P 16 C K ∧
        ∀ᵐ ω ∂P.toMeasure, ∀ (adj : Bool) (p : Vec d) (u : H1Function (cube y (m+2))),
          isDirichletCellPotential (cube y (m+2)) (coeff ν m adj ω) p u →
          ContinuousOn u.toFun (closure (cube y (m+1))) →
          holderPairNorm m (R * Real.sqrt γ) s (cube y (m+1)) u.toFun 0 ≤
            ENNReal.ofReal (K ω * vecNorm p)) ∧
      (∀ y, ∀ᵐ ω ∂P.toMeasure, ∀ (p q : Vec d) (u v : H1Function (cube y (m+2))),
        isDirichletCellPotential (cube y (m+2)) (coeff ν m false ω) p u →
        isDirichletCellPotential (cube y (m+2)) (coeff ν m true ω) q v →
        let f := fun x => χ (x - y) * vecDot (u.grad x) (v.grad x)
        IntegrableOn f (cube y m) ∧
          vecDot p (matVecMul (M y ω) q) = (ν.1 / s.1) * volumeAverage (cube y m) f) ∧
      (∀ y, @Measurable _ _ (Shell.lowerSigma m (cube y (m+2))) _ (M y) ∧
        Integrable (M y) P.toMeasure ∧
        Moment P 2 (C * ρ.toReal) (fun ω => matrixOperatorNorm (M y ω))) ∧
      matrixOperatorNorm ((∫ ω, M 0 ω ∂P.toMeasure) -
        scalarMatrix ((3 : ℝ) ^ (-(d : ℤ)) * (signedDerivative hP m ν / s.1))) ≤
          C * Real.sqrt γ * ρ.toReal ∧
      ∀ G : Finset (Vec d), (∀ y ∈ G, OnGrid (m-1) y) →
        let N := (G.card : ℝ)
        let Z := fun ω => matrixOperatorNorm (∑ y ∈ G, M y ω)
        Integrable Z P.toMeasure ∧
        (∫ ω, Z ω ∂P.toMeasure) ≤
          (3 : ℝ) ^ (-(d : ℤ)) * N * cutoffSensitivity P hP m ν +
            C * (Real.sqrt γ * N + Real.sqrt N) * ρ.toReal

/-- The load of a top-scale solution on a subcube with center y. -/
noncomputable def recentered (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (m h : ℤ) (ω : ShellSequence d) (adj : Bool) (f : Vec d → ℝ) (F : Vec d → Vec d)
    (y x : Vec d) : Vec d :=
  F x + (orientation adj * (effectiveDiffusivity P hP m ν : ℝ) * (f x - f y)) •
    Interfaces.Blocksetup.blockColumnDivergence (increment hP ν m h ω) x

/-- Proposition 5.3, Step 3. On a whole group the slope can depend on the pair,
but the error and local multipliers cannot. The Taylor constant is uniform in k,l. -/
def affineGroupStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar → ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ k l : ℤ, 2 ≤ k → 2 ≤ l → ∃ C' : ℝ, 0 < C' ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m h : ℤ), k+l+2 ≤ h → (h : ℝ) ≤ (Real.sqrt γ)⁻¹ →
    ∀ (x : Vec d) (G : Finset (Vec d)), IsGroup m k x G →
    cube x (m+k+l+1) ⊆ cube (0 : Vec d) (m+h+1) →
    ∃ (E : ShellSequence d → ℝ) (M : Vec d → ShellSequence d → ℝ),
      (∀ ω, 0 ≤ E ω) ∧ Moment P 8 (C' * (Real.sqrt γ + (3 : ℝ) ^ (-(h : ℝ)/2))) E ∧
      (∀ y ∈ G, (∀ ω, 1 ≤ M y ω) ∧ Moment P 64 C (M y)) ∧
      let β := R * Real.sqrt γ
      let s := (effectiveDiffusivity P hP m ν : ℝ)
      let t := (effectiveDiffusivity P hP (m+h) ν : ℝ)
      let V := cube (0 : Vec d) (m+h+1)
      ∀ᵐ ω ∂P.toMeasure, ∀ (adj : Bool) (f : H1Function V) (F : Vec d → Vec d),
        PairAt (coeff ν (m+h) adj ω) (m+h) β t f F →
        holderPairNorm (m+h) β t V f.toFun F ≤ 1 →
        ∃ p : Vec d, vecNorm p ≤ C ∧ ∀ y ∈ G,
          let U := cube y (m+2)
          let W := cube y (m+1)
          let A := coeff ν m adj ω
          let L := recentered hP ν m h ω adj f.toFun F y
          ∃ u : H1Function U, isDirichletCellPotential U A p u ∧
            ContinuousOn u.toFun (closure W) ∧
            Solves A U (f.toFun - u.toFun) (f.grad - u.grad) L ∧
            localSize m β ν s W (f.toFun - u.toFun) (f.grad - u.grad) L ≤
              ENNReal.ofReal (M y ω * (C * (3 : ℝ) ^ (-l) + E ω))

/-- Proposition 5.3, Step 4. The gain from grouping and the Taylor error
have a common constant independent of the two integer parameters. -/
def firstMomentStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar → ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ k l : ℤ, 2 ≤ k → 2 ≤ l → ∃ C' : ℝ, 0 < C' ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m h : ℤ), k+l+2 ≤ h → (h : ℝ) ≤ (Real.sqrt γ)⁻¹ →
      let ε := C * ((3 : ℝ) ^ (-(d : ℝ) * k / 2) + (3 : ℝ) ^ (-l)) +
        C' * (Real.sqrt γ + (3 : ℝ) ^ (-(h : ℝ) / 2))
      (∫⁻ ω, localPairingRandomScore hP R (m+h) ν 0 ω ∂P.toMeasure) ≤
        ENNReal.ofReal (C * cutoffSensitivity P hP m ν) +
          ENNReal.ofReal ε * localPairingFourthMoment hP R m ν

end SpontaneousStochasticity.BlockExpansion
