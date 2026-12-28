module

public import SpontaneousStochasticity.Resolvent.Comparison
public import SpontaneousStochasticity.Contain.Oscillation

/-! # Weak solutions and discounted exit estimates on cubes -/

public section

namespace SpontaneousStochasticity.PathResults

open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form Homogenization Homogenization.Book.Ch02
open MeasureTheory Set Filter
open scoped ENNReal Topology Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ}

/-- An essentially bounded skew field, measured in the Euclidean operator norm. -/
@[expose] def skewOn (Q : Set (Vec d)) (k : CoeffField d) : Prop :=
  (∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x) ∧
  MemLp (fun x => HilbertVec.applyMat (k x)) ∞ (volume.restrict Q)

/-- The weak equation of Lemma 3.5, without a boundary condition on either solution. -/
@[expose] def solves {Q : Set (Vec d)} (ν lam : ℝ) (k : CoeffField d)
    (F : ScalarL2 Q) (G : HilbertVectorL2 Q) (u : H1Function Q) : Prop :=
  IsMatrixDivFormWeakSolutionZerothOrderOn (fun x => ν • (1 : Mat d) + k x) Q
    u (fun x => F x - lam * u.toFun x) (fun x => (G x).toVec)

/-- Essential supremum of the pointwise matrix distance on the cube. -/
@[expose] def streamDist (Q : Set (Vec d)) (k l : CoeffField d) : ℝ≥0∞ :=
  eLpNorm (fun x => HilbertVec.applyMat (k x - l x)) ∞ (volume.restrict Q)

/-- `C` is a constant in the Poincaré inequality for functions with zero trace on `Q`. -/
@[expose] def isPoincareConstant (Q : Set (Vec d)) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ w : H10Function Q,
    ‖w.toH1Function.toScalarL2‖ ≤ C * ‖w.toH1Function.gradToHilbertVectorL2‖

/-- Lemma 3.5. Simultaneous perturbation of coefficients and loads with
common trace. The two comparisons are the cases of unchanged loads and
unchanged coefficients. They hold with every Poincaré constant of the cube,
and such a constant exists. Joint continuity is stated in both Sobolev norms. -/
@[expose] def comparisonStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (z : Vec d) (r : ℝ), 0 < r →
    let Q := openCube z r
    (∃ C : ℝ, isPoincareConstant Q C) ∧
      ∀ lam : ℝ, 0 ≤ lam →
      (∀ C : ℝ, isPoincareConstant Q C → ∀ (a b : ℝ), 0 < a → 0 < b → ∀ k l, skewOn Q k → skewOn Q l →
        ∀ (F H : ScalarL2 Q) (G J : HilbertVectorL2 Q) (u v : H1Function Q),
          solves a lam k F G u → solves b lam l H J v → MemH10 Q (u - v).toFun →
          a * ‖(u - v).gradToHilbertVectorL2‖ ≤
            (|a - b| + (streamDist Q k l).toReal) * ‖v.gradToHilbertVectorL2‖ +
              C * ‖F - H‖ + ‖G - J‖) ∧
      ∀ (a : ℝ), 0 < a → ∀ k, skewOn Q k →
      ∀ (F : ScalarL2 Q) (G : HilbertVectorL2 Q) (u : H10Function Q),
        solves a lam k F G u.toH1Function →
      ∀ (b : ℕ → ℝ) (l : ℕ → CoeffField d) (H : ℕ → ScalarL2 Q)
        (J : ℕ → HilbertVectorL2 Q) (v : ℕ → H10Function Q),
        (∀ n, 0 < b n ∧ skewOn Q (l n) ∧
          solves (b n) lam (l n) (H n) (J n) (v n).toH1Function) →
        Tendsto b atTop (𝓝 a) → Tendsto (fun n => streamDist Q (l n) k) atTop (𝓝 0) →
        Tendsto H atTop (𝓝 F) → Tendsto J atTop (𝓝 G) →
        Tendsto (fun n => (v n).toH1Function.toScalarL2) atTop (𝓝 u.toH1Function.toScalarL2) ∧
        Tendsto (fun n => (v n).toH1Function.gradToHilbertVectorL2) atTop
          (𝓝 u.toH1Function.gradToHilbertVectorL2)

/-- A zero-trace scalar resolvent with its continuous representative, extended by zero. -/
@[expose] def represents (Q : Set (Vec d)) (ν lam : ℝ) (k : CoeffField d)
    (f v : Vec d → ℝ) : Prop :=
  Continuous v ∧ (∀ x ∉ Q, v x = 0) ∧ ∃ u : H10Function Q,
    u.toH1Function.toFun =ᵐ[volume.restrict Q] v ∧
    IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) + k x) Q
      (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function

/-- The unit-source specialization of Lemma 3.6 used in Lemma 7.7.
Continuity on the open cube and boundedness suffice for the coefficient. -/
@[expose] def unitSourceStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (z : Vec d) (r ν lam : ℝ), 0 < r → 0 < ν → 0 < lam →
    let Q := openCube z r
    ∀ k : CoeffField d, ContinuousOn k Q → (∀ x ∈ Q, matTranspose (k x) = -k x) →
      (∃ B : ℝ, ∀ x ∈ Q, matrixOperatorNorm (k x) ≤ B) →
      ∃ v, represents Q ν lam k (fun _ => 1) v

/-- Lemma 7.7. Discounted exit bound for any bounded continuous skew field
on the open cube. No boundary continuity of the field is required. -/
@[expose] def containmentStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (z : Vec d) (r ν lam : ℝ), 0 < r → 0 < ν → 0 < lam →
    let Q := openCube z r
    ∀ k : CoeffField d, ContinuousOn k Q → (∀ x ∈ Q, matTranspose (k x) = -k x) →
      (∃ B : ℝ, ∀ x ∈ Q, matrixOperatorNorm (k x) ≤ B) →
      let osc := Contain.streamOscillation Q k
      osc < ⊤ ∧ ∃ v, represents Q ν lam k (fun _ => 1) v ∧
        ∀ x ∈ openCube z (r/3), 1 - lam * v x ≤
          C * (1 + osc.toReal / ν) ^ C *
            Real.exp (-(r * Real.sqrt (ν * lam)) / (C * (ν + osc.toReal)))

end

end SpontaneousStochasticity.PathResults
