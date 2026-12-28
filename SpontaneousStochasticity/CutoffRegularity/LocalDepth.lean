module

public import SpontaneousStochasticity.CoarseObservables.LocalCutoff
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
public import SpontaneousStochasticity.Holdercut.Finite
public import SpontaneousStochasticity.Classical.CubeGeometry
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm

/-! # The least local cutoff depth

The tests use the interior Hölder and energy estimates. The local cutoff
is evaluated on the closure of the translated test cube.
-/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Algsuperdiff.Section4.Support
open Homogenization Homogenization.Book.Ch02 MeasureTheory Set
open SpontaneousStochasticity.Holdercut
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The Hölder clause of the local test, expressed with a representative
of the solution on the interior cube. -/
@[expose] def LocalDepthHolder (j : ℤ) (y : Vec d) (s alpha Creg : ℝ) (N : ℕ)
    (u : H1Function (openCube y (3 ^ j))) (g : Vec d → Vec d) : Prop :=
  let V := openCube y (3 ^ (j - 1))
  ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict V] u.toFun ∧
    ∀ x ∈ V, ∀ z ∈ V,
      (3 : ℝ) ^ (alpha * (j : ℝ)) * |v x - v z| ≤
        Creg * (3 : ℝ) ^ ((1 - alpha) * (N : ℝ)) *
          holdercutEstimateDatum j y s u.toFun g * euclideanDist x z ^ alpha

/-- The energy clause of the local test, using normalized Lebesgue norms. -/
@[expose] def LocalDepthEnergy (j : ℤ) (y : Vec d) (nu s alpha Creg : ℝ) (N : ℕ)
    (u : H1Function (openCube y (3 ^ j))) (g : Vec d → Vec d) : Prop :=
  let Q := openCube y (3 ^ j)
  let gradNorm := fun x => Real.sqrt (vecNormSq (u.grad x))
  ∀ x ∈ openCube y (3 ^ (j - 1)), ∀ n : ℤ, n ≤ j - (N : ℤ) →
    Real.sqrt nu * normalizedL2On (openCube x (3 ^ n)) gradNorm ≤
      Creg * (3 : ℝ) ^ ((1 - alpha) * ((j : ℝ) - n)) *
        (Real.sqrt nu * normalizedL2On Q gradNorm +
          (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((j : ℝ) / 2) * (holdercutDataSeminorm Q g).toReal)

/-- The quantified condition in the definition of the local depth. -/
@[expose] noncomputable def LocalDepthAdmissible (j : ℤ) (y : Vec d)
    (nu s alpha Creg : ℝ) (κ : C(closure (openCube y (3 ^ j)), Mat d)) (N : ℕ) : Prop := by
  classical
  let Q := openCube y (3 ^ j)
  exact ∀ sign : Bool, ∀ g : Vec d → Vec d, holdercutDataSeminorm Q g < ∞ →
      ∀ u : H1Function Q,
        IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) +
          if hx : x ∈ Q then
            if sign then κ ⟨x, subset_closure hx⟩ else -κ ⟨x, subset_closure hx⟩
          else 0) Q u g →
        LocalDepthHolder j y s alpha Creg N u g ∧ LocalDepthEnergy j y nu s alpha Creg N u g

/-- The local cutoff on a translated test cube uses its compact closure. -/
theorem localDepth_isCompact_closure (j : ℤ) (y : Vec d) :
    IsCompact (closure (openCube y (3 ^ j))) := by
  rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall y (by positivity)]
  exact isCompact_closedBall _ _

/-- The local depth for the scale-m cutoff on the translated scale-j cube. -/
@[expose] noncomputable def localCutoffDepth (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (alpha Creg : ℝ) (j m : ℤ) (y : Vec d)
    (ω : ShellSequence d) : ℕ∞ := by
  classical
  let Q := openCube y (3 ^ j)
  letI : CompactSpace (closure Q) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j y)
  let A := fun k : ℕ => 0 < k ∧
    LocalDepthAdmissible j y nu (effectiveDiffusivity P hP j nu) alpha Creg
      (CoarseObservables.localCutoff Q m ω) k
  exact if Summable (fun l : ℕ => ⨆ x : Q, matrixOperatorNorm (ω (m - (l : ℤ)) x.1)) then
    if h : ∃ N : ℕ, A N then (Nat.find h : ℕ∞) else ⊤
  else ⊤

/-- On a translated cube, a finite depth is exactly the least natural
positive integer passing the two tests with summable shell norms. -/
theorem localCutoffDepth_eq_coe_iff (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (alpha Creg : ℝ) (j m : ℤ) (y : Vec d)
    (ω : ShellSequence d) (N : ℕ) :
    let Q := openCube y (3 ^ j)
    letI : CompactSpace (closure Q) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j y)
    let A := fun k : ℕ => 0 < k ∧
      LocalDepthAdmissible j y nu (effectiveDiffusivity P hP j nu) alpha Creg
        (CoarseObservables.localCutoff Q m ω) k
    localCutoffDepth hP nu alpha Creg j m y ω = (N : ℕ∞) ↔
      Summable (fun l : ℕ => ⨆ x : Q, matrixOperatorNorm (ω (m - (l : ℤ)) x.1)) ∧
        A N ∧ ∀ k < N, ¬ A k := by
  classical
  intro Q A
  unfold localCutoffDepth
  change (if Summable (fun l : ℕ => ⨆ x : Q, matrixOperatorNorm (ω (m - (l : ℤ)) x.1))
      then if h : ∃ k : ℕ, A k then (Nat.find h : ℕ∞) else ⊤ else ⊤) = (N : ℕ∞) ↔ _
  split_ifs with hs hA
  · rw [Nat.cast_inj]
    constructor
    · rintro rfl
      exact ⟨hs, Nat.find_spec hA, fun _ => Nat.find_min hA⟩
    · rintro ⟨_, hN, hmin⟩
      exact le_antisymm (Nat.find_min' hA hN)
        (le_of_not_gt fun hlt => hmin _ hlt (Nat.find_spec hA))
  · simp only [ENat.top_ne_natCast, false_iff]
    exact fun h => hA ⟨N, h.2.1⟩
  · simp only [ENat.top_ne_natCast, false_iff]
    exact fun h => hs h.1

end SpontaneousStochasticity.CutoffRegularity
