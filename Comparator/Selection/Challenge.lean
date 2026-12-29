module

public import Mathlib

/-!
# Spontaneous stochasticity: Theorem 1.1

S. Armstrong, A. Bou-Rabee and T. Kuusi, *Spontaneous stochasticity and anomalous dissipation in
self-similar random incompressible flows* (`doc/paper.pdf`), Theorem 1.1.

A particle moves in a random incompressible flow on `ℝ^d`, `d ≥ 2`, which does not depend on time, and it has a molecular
diffusivity `ν > 0`. The velocity is the divergence of an antisymmetric matrix field `k`, the stream, which is a sum
over `n ∈ ℤ` of independent random fields, the shells; the `n`-th shell varies on the length scale `3^n` and has size
`3^(γn)`. The particle is the diffusion process with the generator `∇·(ν Id + k)∇`. If the exponent `γ` is small, then for
almost every flow the laws of the paths converge as `ν → 0`, and the particle is still random in the limit: no single path
has positive probability (`pathSelection`).

This file imports only Mathlib and contains every definition which the two theorems at the end use.

* **Part I** defines the random flow. `Model d` contains the assumptions (J0)–(J4) of Section 1.2 on the law of the shells, and
  `RealizesCstar` the constant `c_*` of (J4). The definitions of this part are those of the statement of Theorem A in the
  library [Superdiffusion](https://github.com/scottnarmstrong/Superdiffusion), under the same names and in the same namespace.
  That library proves the estimates at a fixed viscosity. In the comments, ABK stands for the earlier paper of the same authors, in which the
  model was introduced (reference [1] of the paper).
* **Part II** contains Sobolev functions and the Dirichlet problem for `∇·a∇`, and the measurable structure of the space of paths,
  from the same source.
* **Part III** defines the stream, the diffusion with generator `∇·a∇`, and states the theorems.

Notes.

* **Smoothness of the shells.** A shell has two continuous derivatives. The paper assumes in (J2) that its gradient is locally
  Lipschitz. This is the only difference in the assumptions.
* **The diffusion.** For a stream which is only Hölder continuous, the process is not the solution of a stochastic differential equation
  with a drift. `IsDiffusion a L` says that the laws `L x`, `x ∈ ℝ^d`, form a strong Markov process with continuous paths, and that its
  expectations up to the exit from any cube solve the Dirichlet problem for `∇·a∇` in the cube. The first part of the
  theorem asserts that there is exactly one such family of laws.
* **Convergence.** The laws are compared in the topology of weak convergence of probability measures on the space of continuous paths,
  with locally uniform convergence of paths. The limit is taken jointly as `ν → 0` and the starting point tends to `x₀`. Since the limit is
  continuous in `x₀`, this is the same as convergence as `ν → 0` which is uniform for starting points in compact sets, as in
  (1.10) of the paper, for any metric for the weak topology.
* **The viscosity in `Model`.** The structure `Model d` has a field `nu`, as in the library from which it is taken. The theorems do not
  use it: their viscosities are separate variables.
* **The assumptions can be satisfied.** This is the second theorem, `assumptions_satisfiable`.
-/

@[expose] public section

/-! # Part I. The random flow -/

namespace Algsuperdiff
namespace StatementAudit
namespace Superdiffusivity
open MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.Elementwise
noncomputable section

/-! ## 1. Euclidean vectors and matrices -/
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
instance instMatMeasurableSpace (d : ℕ) : MeasurableSpace (Mat d) := by
  change MeasurableSpace (Fin d → Fin d → ℝ); infer_instance
/-- Instance caches for the continuous-linear-map carriers of the shell field's
first and second derivatives.  Under mathlib 4.33 blind instance search does not
reach them through the `Matrix` norm branches; the terms are the ordinary
mathlib ones. -/
instance instNormedAddCommGroupShellDeriv (d : ℕ) :
    NormedAddCommGroup (Vec d →L[ℝ] Mat d) :=
  ContinuousLinearMap.toNormedAddCommGroup
instance instNormedSpaceShellDeriv (d : ℕ) : NormedSpace ℝ (Vec d →L[ℝ] Mat d) :=
  ContinuousLinearMap.toNormedSpace
instance instNormedAddCommGroupShellSecondDeriv (d : ℕ) :
    NormedAddCommGroup (Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :=
  ContinuousLinearMap.toNormedAddCommGroup
instance instNormedSpaceShellSecondDeriv (d : ℕ) :
    NormedSpace ℝ (Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (Vec d) (Vec d →L[ℝ] Mat d)
    _ _ _ _ _ _ (RingHom.id ℝ) _ ℝ _ _ (smulCommClass_self ℝ _)
instance instContinuousAddShellSecondDeriv (d : ℕ) :
    ContinuousAdd (Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :=
  ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd
instance instContinuousENormMat (d : ℕ) : ContinuousENorm (Mat d) := by
  change ContinuousENorm (Fin d → Fin d → ℝ); infer_instance
def vecDot {d : ℕ} (x y : Vec d) : ℝ := ∑ i, x i * y i
def vecNormSq {d : ℕ} (x : Vec d) : ℝ := vecDot x x
def matVecMul {d : ℕ} (A : Mat d) (x : Vec d) : Vec d := fun i => ∑ j, A i j * x j
def matTranspose {d : ℕ} (A : Mat d) : Mat d := Matrix.transpose A
/-- Euclidean `L²` norm of a vector (the ambient norm of `Vec d` itself is the
supremum norm). -/
noncomputable def vecNorm {d : ℕ} (x : Vec d) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖
/-- Euclidean/`L²` operator norm of a square real matrix. -/
noncomputable def matrixOperatorNorm {d : ℕ} (A : Mat d) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖
def IsSignedPermutationMatrix {d : ℕ} (R : Mat d) : Prop :=
  ∃ σ : Equiv.Perm (Fin d), ∃ s : Fin d → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i j, R i j = if i = σ j then s j else 0
def basisVec {d : ℕ} (i : Fin d) : Vec d := Pi.single i (1 : ℝ)

/-! ## 2. Triadic cubes -/
structure TriadicCube (d : ℕ) where
  scale : ℤ
  index : Fin d → ℤ
noncomputable def cubeScaleFactor {d : ℕ} (Q : TriadicCube d) : ℝ := (3 : ℝ) ^ Q.scale
def openCubeSet {d : ℕ} (Q : TriadicCube d) : Set (Vec d) :=
  { x | ∀ i, (((Q.index i : ℝ) - (1 / 2 : ℝ)) * cubeScaleFactor Q < x i) ∧
      (x i < (((Q.index i : ℝ) + (1 / 2 : ℝ)) * cubeScaleFactor Q)) }
/-- The centered triadic cube descriptor at scale `3^m`. -/
def originCube (d : ℕ) (m : ℤ) : TriadicCube d :=
  { scale := m
    index := 0 }

/-! ## 3. Regular shell fields: continuous matrix fields with stored continuous
first and second derivatives, antisymmetric at every point.  The matrix entries
carry the elementwise supremum norm. -/
def ShellField (d : ℕ) :=
  { p :
      ContinuousMap (Vec d) (Mat d) ×
        (ContinuousMap (Vec d) (Vec d →L[ℝ] Mat d) ×
          ContinuousMap (Vec d) (Vec d →L[ℝ] (Vec d →L[ℝ] Mat d))) //
    (∀ x, HasFDerivAt p.1 (p.2.1 x) x) ∧
      (∀ x, HasFDerivAt p.2.1 (p.2.2 x) x) ∧
      ∀ x i j, p.1 x i j = -p.1 x j i }

noncomputable instance shellFieldTopologicalSpace (d : ℕ) :
    TopologicalSpace (ShellField d) := by
  unfold ShellField; infer_instance
noncomputable instance shellFieldMeasurableSpace (d : ℕ) : MeasurableSpace (ShellField d) :=
  borel (ShellField d)
instance shellFieldBorelSpace (d : ℕ) : BorelSpace (ShellField d) := ⟨rfl⟩
namespace ShellField
variable {d : ℕ}
instance : CoeFun (ShellField d) (fun _ => Vec d → Mat d) := ⟨fun j => j.1.1⟩
def deriv (j : ShellField d) : ContinuousMap (Vec d) (Vec d →L[ℝ] Mat d) := j.1.2.1
def secondDeriv (j : ShellField d) : ContinuousMap (Vec d) (Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :=
  j.1.2.2
theorem hasFDerivAt (j : ShellField d) (x : Vec d) : HasFDerivAt j (deriv j x) x := j.2.1 x
theorem deriv_hasFDerivAt (j : ShellField d) (x : Vec d) : HasFDerivAt (deriv j) (secondDeriv j x) x
    := j.2.2.1 x
theorem skew_entry (j : ShellField d) (x : Vec d) (i k : Fin d) : j x i k = -j x k i :=
  j.2.2.2 x i k
end ShellField

/-! ## 4. Shell sequences and their canonical laws -/
abbrev ShellSeq (d : ℕ) := ℤ → ShellField d
namespace ShellField
variable {d : ℕ}
theorem measurable_shellCoordinate (k : ℤ) : Measurable (fun F : ShellSeq d => F k) :=
  measurable_pi_apply k
noncomputable def shellMarginalLaw (P : ProbabilityMeasure (ShellSeq d)) (k : ℤ) :
    ProbabilityMeasure (ShellField d) := P.map (fun F : ShellSeq d => F k)
noncomputable def zeroShellLaw (P : ProbabilityMeasure (ShellSeq d)) : ProbabilityMeasure
    (ShellField d) := P.map (fun F : ShellSeq d => F 0)
end ShellField

/-! ## 5. Regular coefficient fields: the entrywise Borel-measurable, locally
integrable matrix fields, with the σ-algebra generated jointly by point
evaluations and by compactly supported bounded entry integrals. -/
structure RegCoeffField (d : ℕ) where
  toFun : Vec d → Mat d
  entry_measurable : ∀ i j, Measurable (fun x : Vec d => toFun x i j)
  entry_locInt : ∀ i j, LocallyIntegrable (fun x : Vec d => toFun x i j) volume
namespace RegCoeffField
variable {d : ℕ}
instance : CoeFun (RegCoeffField d) (fun _ => Vec d → Mat d) := ⟨toFun⟩
end RegCoeffField
structure IsProbeR {d : ℕ} (φ : Vec d → ℝ) : Prop where
  measurable : Measurable φ
  bounded : ∃ C : ℝ, ∀ x, |φ x| ≤ C
  hasCompactSupport : HasCompactSupport φ

def entryTestR {d : ℕ} (i j : Fin d) (φ : Vec d → ℝ) (a : RegCoeffField d) : ℝ :=
  ∫ x, a x i j * φ x ∂volume
set_option warn.classDefReducibility false in
def pointwiseSigmaR (d : ℕ) : MeasurableSpace (RegCoeffField d) :=
  MeasurableSpace.comap RegCoeffField.toFun MeasurableSpace.pi
set_option warn.classDefReducibility false in
def entryTestSigmaR (d : ℕ) : MeasurableSpace (RegCoeffField d) :=
  MeasurableSpace.generateFrom
    {s | ∃ (i j : Fin d) (φ : Vec d → ℝ), IsProbeR φ ∧
      ∃ t : Set ℝ, MeasurableSet t ∧ s = entryTestR i j φ ⁻¹' t}

/-- The canonical measurable structure: the join of the two σ-algebras. -/
instance instMeasurableSpaceRegCoeffField (d : ℕ) : MeasurableSpace (RegCoeffField d) :=
  pointwiseSigmaR d ⊔ entryTestSigmaR d
set_option warn.classDefReducibility false in
/-- The local carrier σ-algebra on an observation set `U`: generated by the
entry-test preimages using only probes supported in `U`. -/
def LocalSigmaR {d : ℕ} (U : Set (Vec d)) : MeasurableSpace (RegCoeffField d) :=
  MeasurableSpace.generateFrom
    {s | ∃ (i j : Fin d) (φ : Vec d → ℝ), IsProbeR φ ∧ Function.support φ ⊆ U ∧
      ∃ t : Set ℝ, MeasurableSet t ∧ s = entryTestR i j φ ⁻¹' t}
theorem locallyIntegrable_translate {d : ℕ} {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) (z : Vec d) :
    LocallyIntegrable (fun x => f (x + z)) volume := by
  have hmap : Measure.map (Homeomorph.addRight z) (volume : Measure (Vec d)) = volume := by
    simpa [Homeomorph.coe_addRight] using
      (measurePreserving_add_right (volume : Measure (Vec d)) z).map_eq
  have hmapInt : LocallyIntegrable f (Measure.map (Homeomorph.addRight z) volume) := by
    rw [hmap]; exact hf
  exact (locallyIntegrable_map_homeomorph (Homeomorph.addRight z)).mp hmapInt

def translateReg {d : ℕ} (z : Vec d) (a : RegCoeffField d) : RegCoeffField d where
  toFun := fun x => a (x + z)
  entry_measurable := fun i j => (a.entry_measurable i j).comp (measurable_id.add measurable_const)
  entry_locInt := fun i j => locallyIntegrable_translate (a.entry_locInt i j) z

def ShellField.forgetShell {d : ℕ} (j : ShellField d) : RegCoeffField d where
  toFun := j
  entry_measurable := fun i k => ((continuous_apply k).comp ((continuous_apply i).comp
    j.1.1.continuous)).measurable
  entry_locInt := fun i k => ((continuous_apply k).comp ((continuous_apply i).comp
    j.1.1.continuous)).locallyIntegrable

set_option warn.classDefReducibility false in
def lihLocalSigma {d : ℕ} (U : Set (Vec d)) : MeasurableSpace (ShellField d) :=
  MeasurableSpace.comap (ShellField.forgetShell (d := d)) (LocalSigmaR U)
/-- The zero-shell regular-field law: the pushforward of the sequence law along
evaluation at coordinate zero followed by the forgetful map. -/
noncomputable def zeroShellRegMeasure {d : ℕ}
    (P : ProbabilityMeasure (ShellSeq d)) : Measure (RegCoeffField d) :=
  Measure.map (fun F : ShellSeq d => ShellField.forgetShell (F 0)) P.toMeasure

/-! ## 6. The (J2) cube observable: the weighted `C²` norm
`‖j‖_{L^∞(cu_0)} + √d ‖∇j‖ + d ‖∇²j‖` on the open unit cube, with all sizes
measured in exact Euclidean induced norms. -/
section J2Observable
variable {d : ℕ}
abbrev MatrixDerivative (d : ℕ) := Vec d →L[ℝ] Mat d
abbrev MatrixSecondDerivative (d : ℕ) := Vec d →L[ℝ] MatrixDerivative d
abbrev EuclideanUnitVector (d : ℕ) := {v : Vec d // vecNorm v ≤ 1}
def matrixDerivativeNormValue (D : MatrixDerivative d) :
    Option (EuclideanUnitVector d) → ℝ
  | none => 0
  | some v => matrixOperatorNorm (D v.1)

def matrixDerivativeNorm (D : MatrixDerivative d) : ℝ :=
  sSup (Set.range (matrixDerivativeNormValue D))
def matrixSecondDerivativeNormValue (H : MatrixSecondDerivative d) :
    Option (EuclideanUnitVector d) → ℝ
  | none => 0
  | some u => matrixDerivativeNorm (H u.1)

def matrixSecondDerivativeNorm (H : MatrixSecondDerivative d) : ℝ :=
  sSup (Set.range (matrixSecondDerivativeNormValue H))
abbrev UnitOpenCubePoint (d : ℕ) := {x : Vec d // x ∈ openCubeSet (originCube d 0)}
def unitCubeValueAtIndex (j : ShellField d) :
    Option (UnitOpenCubePoint d) → ℝ
  | none => 0
  | some x => matrixOperatorNorm (j x.1)

def unitCubeDerivAtIndex (j : ShellField d) :
    Option (UnitOpenCubePoint d) → ℝ
  | none => 0
  | some x => matrixDerivativeNorm (ShellField.deriv j x.1)

def unitCubeSecondDerivAtIndex (j : ShellField d) :
    Option (UnitOpenCubePoint d) → ℝ
  | none => 0
  | some x => matrixSecondDerivativeNorm (ShellField.secondDeriv j x.1)

/-- Exact Euclidean matrix-operator `L∞` norm of the shell values on the literal
open unit cube.  The defining range includes zero explicitly. -/
def unitCubeValueNorm (j : ShellField d) : ℝ := sSup (Set.range (unitCubeValueAtIndex j))
def unitCubeDerivNorm (j : ShellField d) : ℝ := sSup (Set.range (unitCubeDerivAtIndex j))
def unitCubeSecondDerivNorm (j : ShellField d) : ℝ :=
  sSup (Set.range (unitCubeSecondDerivAtIndex j))
/-- The literal weighted observable in the manuscript's (J2) tail bound. -/
def j2Observable (d : ℕ) (j : ShellField d) : ℝ :=
  unitCubeValueNorm j + Real.sqrt d * unitCubeDerivNorm j + (d : ℝ) * unitCubeSecondDerivNorm j
end J2Observable

/-! ## 7. The stationary potential corrector: the Hilbert-space realization of
`∇ Δ⁻¹ div` on the zero-shell regular-field law.  The potential space is the
closed span of the strong horizontal gradients for the real translation action. -/
section Corrector
variable {d : ℕ}
/-- The Euclidean Hilbert realization of `ℝ^d`. -/
abbrev HilbertVec (d : ℕ) := PiLp 2 (fun _ : Fin d => ℝ)
def originForcing (e : Vec d) (a : RegCoeffField d) : HilbertVec d :=
  WithLp.toLp 2 (matVecMul (a 0) e)
variable {μ : Measure (RegCoeffField d)}
noncomputable def koopman {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hstat : ∀ z : Vec d, MeasurePreserving (translateReg (d := d) z) μ μ) (z : Vec d) :
    Lp E 2 μ →ₗᵢ[ℝ] Lp E 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (translateReg z) (hstat z)

noncomputable def vectorL2Coord (i : Fin d) : Lp (HilbertVec d) 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (PiLp.proj (p := 2) (β := fun _ : Fin d => ℝ) i).compLpL 2 μ
/-- `F` is the full strong horizontal gradient of `φ`. -/
def HasHorizontalGradient (hstat : ∀ z : Vec d, MeasurePreserving (translateReg (d := d) z) μ μ)
    (φ : Lp ℝ 2 μ) (F : Lp (HilbertVec d) 2 μ) : Prop := ∀ i : Fin d,
  HasDerivAt (fun t : ℝ => koopman hstat (t • (Pi.single i 1 : Vec d)) φ)
    (vectorL2Coord (μ := μ) i F) 0
end Corrector
/-- `c` is the (J4) non-degeneracy constant of the law `P`: every Euclidean unit
direction `e` has a stationary potential corrector `chi` — in the closed span of
the strong horizontal gradients, with `originForcing e + chi` orthogonal to every
horizontal gradient — of exact energy `c · log 3`.  Those two properties pin
`chi` to the orthogonal-projection corrector, so the existential is not a
weakening.  The proof-valued arguments are universally quantified; both are
consequences of the model fields, and by proof irrelevance the display does not
depend on which proofs are supplied. -/
def RealizesCstar (d : ℕ) (P : ProbabilityMeasure (ShellSeq d)) (c : ℝ) : Prop :=
  ∀ (hstat : ∀ z : Vec d, MeasurePreserving (translateReg (d := d) z) (zeroShellRegMeasure P)
    (zeroShellRegMeasure P)) (e : Vec d), vecNorm e = 1 →
  ∀ hmem : MemLp (originForcing e) 2 (zeroShellRegMeasure P),
  ∃ chi : Lp (HilbertVec d) 2 (zeroShellRegMeasure P),
    chi ∈ closure {F | ∃ φ, HasHorizontalGradient (μ := zeroShellRegMeasure P) hstat φ F} ∧
    (∀ (φ : Lp ℝ 2 (zeroShellRegMeasure P)) (F : Lp (HilbertVec d) 2 (zeroShellRegMeasure P)),
        HasHorizontalGradient (μ := zeroShellRegMeasure P) hstat φ F →
        inner ℝ (hmem.toLp (originForcing e) + chi) F = 0) ∧
    ‖chi‖ ^ 2 = c * Real.log 3
/-! ## 8. The standing model -/
open ProbabilityTheory in
/-- The standing ABK model.  Fields `nu` through `gamma_le_quarter` are the
paper-wide parameters; `independent` and `marginal_scaling` are the shell-law
prefix; `integrable`/`mean_zero`/`stationary`/`range_dependence` are (J1);
`gaussian_tail` is (J2); `hyperoctahedral`/`negation` are (J3); and
`nondegenerate` is (J4). -/
structure Model (d : ℕ) where
  nu : ℝ
  nu_pos : 0 < nu
  gamma : ℝ
  P : ProbabilityMeasure (ShellSeq d)
  dimension : 2 ≤ d
  gamma_pos : 0 < gamma
  gamma_le_quarter : gamma ≤ (1 : ℝ) / 4
  independent : iIndepFun (fun k : ℤ => fun F : ShellSeq d => F k) P.toMeasure
  marginal_scaling : ∀ (k : ℤ) (T : ShellField d → ShellField d) (_hT : Measurable T),
    (∀ (j : ShellField d) (x : Vec d),
        T j x = Real.rpow 3 (gamma * (k : ℝ)) • j ((((3 : ℝ) ^ k)⁻¹) • x)) →
    ShellField.shellMarginalLaw P k = (ShellField.zeroShellLaw P).map T
  integrable : ∀ x : Vec d,
    Integrable (fun F : ShellSeq d => F 0 x) P.toMeasure
  mean_zero : ∀ x : Vec d,
    ∫ F : ShellSeq d, F 0 x ∂P.toMeasure = 0
  stationary : ∀ (z : Vec d) (T : ShellField d → ShellField d), Measurable T →
    (∀ (j : ShellField d) (x : Vec d), T j x = j (x + z)) →
    Measure.map T (ShellField.zeroShellLaw P).toMeasure =
      (ShellField.zeroShellLaw P).toMeasure
  range_dependence : ∀ U V : Set (Vec d),
    MeasurableSet U → MeasurableSet V →
      (∀ ⦃x y : Vec d⦄, x ∈ U → y ∈ V → Real.sqrt (d : ℝ) ≤ vecNorm (x - y)) →
      Indep (lihLocalSigma U) (lihLocalSigma V)
        (ShellField.zeroShellLaw P).toMeasure
  gaussian_tail : ∀ t : ℝ, 1 ≤ t →
    P.toMeasure {F | t < j2Observable d (F 0)} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2)))
  hyperoctahedral : ∀ (R : Mat d), IsSignedPermutationMatrix R →
    ∀ (T : ShellSeq d → ShellSeq d) (_hT : Measurable T),
      (∀ (F : ShellSeq d) (k : ℤ) (x : Vec d),
          T F k x = matTranspose R * F k (matVecMul R x) * R) →
      P.map T = P
  negation : ∀ (T : ShellSeq d → ShellSeq d) (_hT : Measurable T),
    (∀ (F : ShellSeq d) (k : ℤ) (x : Vec d), T F k x = -(F k x)) →
    P.map T = P
  nondegenerate : ∃ cstar : ℝ, 0 < cstar ∧ RealizesCstar d P cstar

/-! # Part II. The Dirichlet problem and the space of paths -/

/-! ## 9. Weak `H¹` functions on a bounded window -/
section PDE
variable {d : ℕ}
abbrev MemL2On (U : Set (Vec d)) (u : Vec d → ℝ) : Prop := MemLp u 2 (volume.restrict U)
def GradMemL2On (U : Set (Vec d)) (Du : Vec d → Vec d) : Prop :=
  ∀ i : Fin d, MemL2On U (fun x => Du x i)
def HasWeakPartialDerivOn (U : Set (Vec d)) (i : Fin d) (u gi : Vec d → ℝ) : Prop :=
  ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U → ∫ x in U, u x *
  (fderiv ℝ φ x) (basisVec i) ∂volume = -∫ x in U, gi x * φ x ∂volume
def HasWeakGradientOn (U : Set (Vec d)) (u : Vec d → ℝ) (Du : Vec d → Vec d) : Prop :=
  ∀ i : Fin d, HasWeakPartialDerivOn U i u (fun x => Du x i)
/-- A function together with a chosen weak gradient, both `L²` on `U`. -/
structure H1Function (U : Set (Vec d)) where
  toFun : Vec d → ℝ
  grad : Vec d → Vec d
  memL2 : MemL2On U toFun
  gradMemL2 : GradMemL2On U grad
  hasWeakGradient : HasWeakGradientOn U toFun grad

/-- An `H¹` function with the usual smooth compactly supported approximation. -/
structure H10Function (U : Set (Vec d)) extends H1Function U where
  approx : ℕ → Vec d → ℝ
  approx_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (approx n)
  approx_hasCompactSupport : ∀ n, HasCompactSupport (approx n)
  approx_support_subset : ∀ n, tsupport (approx n) ⊆ U
  tendsto_approx : Filter.Tendsto (fun n => eLpNorm (fun x => approx n x - toH1Function.toFun x) 2
    (volume.restrict U)) Filter.atTop (nhds 0)
  tendsto_approx_grad : ∀ i : Fin d, Filter.Tendsto (fun n => eLpNorm (fun x => (fderiv ℝ (approx n)
    x) (basisVec i) - toH1Function.grad x i) 2 (volume.restrict U)) Filter.atTop (nhds 0)
end PDE

/-! ## 10. The Dirichlet problem for `lam u - ∇·a∇u = f`, and the space of paths -/
section Resolvent
variable {d : ℕ}
/-- The weak zero-trace equation `lam u - ∇ · a ∇ u = f` on `W`, tested
against `H¹₀(W)`. -/
def IsResolventSolutionOn (a : Vec d → Mat d) (W : Set (Vec d)) (lam : ℝ)
    (f : Vec d → ℝ) (u : H10Function W) : Prop :=
  ∀ φ : H10Function W,
    lam * ∫ x in W, u.toH1Function.toFun x * φ.toH1Function.toFun x ∂volume +
        ∫ x in W, vecDot (matVecMul (a x) (u.toH1Function.grad x))
          (φ.toH1Function.grad x) ∂volume =
      ∫ x in W, f x * φ.toH1Function.toFun x ∂volume
end Resolvent

/-- The canonical continuous-path space on nonnegative time, with the
compact-open topology and its Borel structure. -/
instance instPathMeasurableSpace (d : ℕ) : MeasurableSpace C(ℝ≥0, Vec d) := borel _
instance instPathBorelSpace (d : ℕ) : BorelSpace C(ℝ≥0, Vec d) := ⟨rfl⟩
/-- The past of a continuous path through time `s`, generated by its evaluations. -/
def pathHistory {d : ℕ} (s : ℝ≥0) : MeasurableSpace C(ℝ≥0, Vec d) :=
  ⨆ t : Set.Iic s, MeasurableSpace.comap
    (fun path : C(ℝ≥0, Vec d) => path t) inferInstance

/-- Shift a continuous path by a nonnegative time. -/
def pathShift {d : ℕ} (s : ℝ≥0) (path : C(ℝ≥0, Vec d)) : C(ℝ≥0, Vec d) :=
  path.comp ⟨fun t => s + t, continuous_const.add continuous_id⟩

open scoped ZeroAtInfty in
/-- Transition expectations preserve continuous functions vanishing at infinity
and depend continuously on time in their uniform norm. -/
def HasFellerTransitions {d : ℕ} (Q : Vec d → Measure C(ℝ≥0, Vec d)) : Prop :=
  ∀ f : C₀(Vec d, ℝ), ∃ u : ℝ≥0 → C₀(Vec d, ℝ),
    (∀ t x, u t x = ∫ path, f (path t) ∂Q x) ∧ Continuous u

end
end Superdiffusivity
end StatementAudit
end Algsuperdiff

/-! # Part III. The stream, the diffusion and the theorems -/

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

/-! ## 13. The theorems -/

/-- **Theorem 1.1 (quenched path selection and spontaneous stochasticity).** Let `d ≥ 2` and `c_* > 0`. There is `γ₀ > 0` such that the
following holds for every law of the shells which satisfies the assumptions with an exponent `γ ≤ γ₀` and with the constant `c_*`.

For every regular sample and every viscosity, there is exactly one diffusion process with the generator `∇·(ν Id + k)∇`. There is a set `A` of regular
samples, of probability one and invariant under the change of sign of the flow, and for each sample in `A` a family of path laws `L x`,
`x ∈ ℝ^d`, with these properties:

* `L` is measurable jointly in the sample and the starting point;
* `L x` is continuous in `x`, and the process is strong Markov and Feller;
* the laws of the diffusions at the viscosity `ν` converge to `L` as `ν → 0`, locally uniformly in the starting point;
* **spontaneous stochasticity**: for every `T > 0`, no path on `[0, T]` has positive probability;
* the process almost surely does not visit a given point `y` at a positive time. -/
theorem pathSelection (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧
      ∀ M : Model d, M.gamma ≤ gamma0 → RealizesCstar d M.P cstar →
        (∀ j ∈ RegularSample d M.gamma, ∀ nu : Viscosity,
          ∃! V : Vec d → PathLaw d, IsDiffusion (coefficient nu j) V) ∧
        ∃ (A : Set (ShellSeq d)) (L : A → Vec d → PathLaw d),
          A ⊆ RegularSample d M.gamma ∧ MeasurableSet A ∧ M.P.toMeasure A = 1 ∧
          (∀ j j' : ShellSeq d, (∀ n x, j' n x = -j n x) → (j' ∈ A ↔ j ∈ A)) ∧
          Measurable[_, borel (PathLaw d)] (fun p : A × Vec d => L p.1 p.2) ∧
          ∀ j : A,
            Continuous (L j) ∧ IsStrongMarkov (L j) ∧
            HasFellerTransitions (fun x => (L j x).toMeasure) ∧
            (∀ V : Viscosity → Vec d → PathLaw d,
              (∀ nu, IsDiffusion (coefficient nu j.1) (V nu)) →
              ∀ x₀ : Vec d, Tendsto (fun p : Viscosity × Vec d => V p.1 p.2)
                (comap Subtype.val (𝓝 (0 : ℝ)) ×ˢ 𝓝 x₀) (𝓝 (L j x₀))) ∧
            (∀ (x : Vec d) (T : ℝ≥0), 0 < T → ∀ w₀ : C(ℝ≥0, Vec d),
              (L j x).toMeasure {w | ∀ t ≤ T, w t = w₀ t} = 0) ∧
            ∀ x y : Vec d, (L j x).toMeasure {w | ∃ t : ℝ≥0, 0 < t ∧ w t = y} = 0 := by
  sorry

/-- **The assumptions can be satisfied.** In every dimension `d ≥ 2`, for every small constant `c_*` and every exponent `γ ≤ 1/4`, there is a law of the
shells which satisfies the assumptions (Appendix A: the shells are built from white noise). So the class of flows in `pathSelection` is not
empty. -/
theorem assumptions_satisfiable (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ 1 / 4 →
        ∃ M : Model d, M.gamma = gamma ∧ RealizesCstar d M.P cstar := by
  sorry

end
end SpontaneousStochasticityComparator
