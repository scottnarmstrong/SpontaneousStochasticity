module

public import SuperdiffusionAudit.Superdiffusivity.SolutionBasic

/-!
# The definitions of the statement of Theorem 1.1

The definitions of Part III of `Comparator/Selection/Challenge.lean`, word for word. Those of Parts I and II are in the library Superdiffusion.
-/

@[expose] public section


namespace SpontaneousStochasticityComparator
open Algsuperdiff.StatementAudit.Superdiffusivity
open MeasureTheory Filter Topology
open scoped ENNReal NNReal Matrix.Norms.Elementwise
noncomputable section

variable {d : ℕ}

/-! ## 11. The stream -/

/-- The Euclidean operator norm of the difference of two derivatives of matrix fields:
the supremum of `|D v - E v|` over the vectors `v` of Euclidean length at most one. -/
def derivDist (D E : MatrixDerivative d) : ℝ :=
  ⨆ v : EuclideanUnitVector d, matrixOperatorNorm (D v.1 - E v.1)

/-- The event `Ω_reg` of regular samples, on which the series of the stream converges: for some `A`, all `k ∈ ℕ` and all
`n ∈ ℤ`, the `n`-th shell satisfies on the ball of radius `2^k` the bound
`3^(-γn) (sup |j_n| + 3^n sup |∇j_n| + 3^(2n) Lip(∇j_n)) ≤ A (1 + k + |n|)^(1/2)`. All norms are Euclidean operator norms.
(Here the numbers `2` and `3` are written as natural numbers, because Lean then generates no auxiliary lemma for them.) -/
def RegularSample (d : ℕ) (gamma : ℝ) : Set (ShellSeq d) :=
  {j | ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : ℕ) (n : ℤ),
    let B : Set (Vec d) := {x | vecNorm x < ((2 : ℕ) : ℝ) ^ k}
    let valueSize := ⨆ x : B, matrixOperatorNorm (j n x.1)
    let derivSize := ⨆ x : B, matrixDerivativeNorm (fderiv ℝ (j n) x.1)
    let derivLip := sSup (insert 0 {r : ℝ | ∃ x y : B, x ≠ y ∧
      r = derivDist (fderiv ℝ (j n) x.1) (fderiv ℝ (j n) y.1) / vecNorm (x.1 - y.1)})
    Real.rpow (3 : ℕ) (-gamma * (n : ℝ)) *
      (valueSize + ((3 : ℕ) : ℝ) ^ n * derivSize + ((3 : ℕ) : ℝ) ^ (2 * n) * derivLip) ≤
        A * Real.sqrt (1 + (k : ℝ) + (n.natAbs : ℝ))}

/-- The anchored stream matrix (1.9), `k(x) = ∑_{n ≤ 0} j_n(x) + ∑_{n ≥ 1} (j_n(x) - j_n(0))`. -/
def stream (j : ShellSeq d) (x : Vec d) : Mat d :=
  (∑' m : ℕ, j (-(m : ℤ)) x) + ∑' m : ℕ, (j ((m : ℤ) + 1) x - j ((m : ℤ) + 1) 0)

/-- A molecular diffusivity, or viscosity: a positive number. -/
abbrev Viscosity := {nu : ℝ // 0 < nu}

/-- The coefficient field `ν Id + k` of the generator `∇·(ν Id + k)∇`. -/
def coefficient (nu : Viscosity) (j : ShellSeq d) (x : Vec d) : Mat d :=
  nu.1 • (1 : Mat d) + stream j x

/-! ## 12. The diffusion -/

/-- Probability measures on the space `C([0, ∞); ℝ^d)` of continuous paths, with the topology of weak convergence. -/
abbrev PathLaw (d : ℕ) := ProbabilityMeasure C(ℝ≥0, Vec d)

/-- The laws `L x`, where `x` is the starting point, form a time-homogeneous strong Markov process: they depend measurably on
`x`, the path starts at `x`, and for every stopping time `τ` and every event `A` of the past of `τ`, on which `τ < ∞`, the path after the time
`τ` has the law of a new path which starts at `w(τ)`. The path does not explode, since it is a continuous function on `[0, ∞)`. -/
def IsStrongMarkov (L : Vec d → PathLaw d) : Prop :=
  Measurable L ∧
  (∀ x, (L x).toMeasure {w | w 0 = x} = 1) ∧
  ∀ (x : Vec d) (τ : C(ℝ≥0, Vec d) → WithTop ℝ≥0),
    (∀ t : ℝ≥0, MeasurableSet[pathHistory t] {w | τ w ≤ t}) →
    ∀ A : Set C(ℝ≥0, Vec d), (∀ t : ℝ≥0, MeasurableSet[pathHistory t] (A ∩ {w | τ w ≤ t})) →
      let μ := (L x).toMeasure.restrict (A ∩ {w | τ w < ⊤})
      μ.map (fun w => pathShift ((τ w).untopD 0) w) =
        μ.bind (fun w => (L (w ((τ w).untopD 0))).toMeasure)

/-- The open cube with center `z` and side length `2r`. -/
def openCube (z : Vec d) (r : ℝ) : Set (Vec d) := {x | ∀ i, |x i - z i| < r}

/-- The first time at which the path `w` is not in `Q`. It is `∞` if the path stays in `Q`. -/
def exitTime (Q : Set (Vec d)) (w : C(ℝ≥0, Vec d)) : ℝ≥0∞ :=
  sInf {s | ∃ t : ℝ≥0, s = t ∧ w t ∉ Q}

/-- The laws `L x` form *the* diffusion process with the generator `∇·a∇`: a strong Markov process such that, in every open cube `Q`,
the exit time has a finite expectation, and for all `λ ≥ 0` and every bounded continuous function `f` on `Q`, the function
`v(x) = E_x ∫_0^{exit time} e^{-λt} f(w(t)) dt` is the solution of `λv - ∇·a∇v = f` in `Q` with zero boundary values. The solution
is a weak solution in `H¹₀(Q)` which is continuous on the closure of `Q`. -/
def IsDiffusion (a : Vec d → Mat d) (L : Vec d → PathLaw d) : Prop :=
  IsStrongMarkov L ∧
  ∀ (z : Vec d) (r : ℝ), 0 < r →
    let Q := openCube z r
    (∀ x ∈ Q, ∫⁻ w, exitTime Q w ∂(L x).toMeasure < ∞) ∧
    ∀ (lam : ℝ), 0 ≤ lam → ∀ f : Vec d → ℝ, ContinuousOn f Q → (∃ M : ℝ, ∀ x ∈ Q, |f x| ≤ M) →
      ∃ (u : H10Function Q) (v : Vec d → ℝ),
        IsResolventSolutionOn a Q lam f u ∧
        ContinuousOn v (closure Q) ∧ (∀ x ∉ Q, v x = 0) ∧
        (∀ᵐ x ∂volume.restrict Q, u.toH1Function.toFun x = v x) ∧
        ∀ x ∈ Q, v x = ∫ w, (∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < exitTime Q w},
          Real.exp (-lam * t) * f (w t.toNNReal)) ∂(L x).toMeasure

end
end SpontaneousStochasticityComparator
