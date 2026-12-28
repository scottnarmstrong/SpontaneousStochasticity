module

public import Algsuperdiff.Assumptions.ShellField.Basic
public import Algsuperdiff.Assumptions.ShellField.J2Observable
public import Algsuperdiff.Frozen.Assumptions.ShellField
public import Algsuperdiff.Frozen.Assumptions.ShellLawPrefix
public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
public import Homogenization.Ambient.Basic
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Homogenization.Geometry.SignedPermutation
public import Homogenization.Sobolev.WeakDerivatives
public import MarkovProcess.Feller.Semigroup
public import MarkovProcess.Lifetime.ExitTime
public import MarkovProcess.Path.Basic
public import MarkovProcess.Path.Polish
public import MarkovProcess.Trajectory.StoppingLtTop
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Notation
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
meta import Lean.Elab.Command
meta import Lean.Meta.Tactic.AuxLemma

/-!
# Statements: the flow and its path laws, the Gaussian example, and the results of Section 12

Every definition of this development which the statements use is written out here, word for word as in the library
and under the same name. The remaining notions come from Mathlib and from the three libraries which are imported.
The theorems are stated without proof. `Solution.lean` imports their proofs.

The command `run_cmd` at the start of each part has no mathematical content. Lean names the small proofs inside
definitions (for example of `0 < 2`) automatically and uses such a proof again in the same file. The command makes it
start anew, as in the library, where each part is a file.

A line `attribute [-instance]` has no mathematical content either. For example, the product σ-algebra on `Vec d` has
two names in the libraries. The line selects the name which the file of the library uses.
-/

/-! ### `Statements/Defs/ShellSequence.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

/-- The canonical bi-infinite sequence of ABK shell fields. -/
abbrev ShellSequence (d : ℕ) :=
  ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/OmegaReg.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02

/-- The paper's regularity event. The third term uses the Lipschitz seminorm
of the first derivative, in the Euclidean induced norms of the first two terms. -/
@[expose] noncomputable def OmegaReg (d : ℕ) (gamma : ℝ) : Set (ShellSequence d) :=
  {j | ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : ℕ) (n : ℤ),
    let B : Set (Vec d) := {x | vecNorm x < (2 : ℝ) ^ k}
    let valueSize := ⨆ x : B, matrixOperatorNorm (j n x.1)
    let derivSize := ⨆ x : B, ShellField.matrixDerivativeNorm ((j n).deriv x.1)
    let derivLip := sSup (insert 0 {r : ℝ | ∃ x y : B, x ≠ y ∧
      r = ShellField.matrixDerivativeNorm ((j n).deriv x.1 - (j n).deriv y.1) /
        vecNorm (x.1 - y.1)})
    Real.rpow 3 (-gamma * (n : ℝ)) *
      (valueSize + (3 : ℝ) ^ n * derivSize + (3 : ℝ) ^ (2 * n) * derivLip) ≤
        A * Real.sqrt (1 + (k : ℝ) + (n.natAbs : ℝ))}

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/ShellLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 MeasureTheory

/-- The viscosity-independent shell-law assumptions, with the prescribed J4 normalization. -/
@[expose] def ShellLaw (d : ℕ) (gamma cstar : ℝ)
    (P : ProbabilityMeasure (ShellSequence d)) : Prop :=
  ∃ (hPrefix : ShellLawPrefix d gamma P) (j1 : ShellLawJ1 d P)
    (j2 : ShellLawJ2 d P) (j3 : ShellLawJ3 d P)
    (j4 : ShellLawJ4 d P hPrefix.dimension j1 j2),
    Disorder.cstar
      ({ nu := 1
         nu_pos := zero_lt_one
         gamma := gamma
         P := P
         shellPrefix := hPrefix
         J1 := j1
         J2 := j2
         J3 := j3
         J4 := j4 } : ABKModel d) = cstar

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/SignInvariant.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions

/-- Invariance under negation of the entire shell sequence. -/
@[expose] def SignInvariant {d : ℕ} (A : Set (ShellSequence d)) : Prop :=
  ∀ j : ShellSequence d, ShellField.negateSequence j ∈ A ↔ j ∈ A

end SpontaneousStochasticity

end

/-! ### `Statements/OmegaRegProperties.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory

/-- Measurability, full probability and the sample symmetries of the regularity event. -/
theorem omegaReg_properties {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P) :
    MeasurableSet (OmegaReg d gamma) ∧ P.toMeasure (OmegaReg d gamma) = 1 ∧
    SignInvariant (OmegaReg d gamma) ∧
    (∀ (v : Vec d) (j : ShellSequence d),
      ShellField.translateSequence v j ∈ OmegaReg d gamma ↔ j ∈ OmegaReg d gamma) ∧
    ∀ (l : ℤ) (j : ShellSequence d),
      (fun n : ℤ => ShellField.triadicScale gamma (-l) (j (n + l))) ∈ OmegaReg d gamma ↔
        j ∈ OmegaReg d gamma := by
  sorry

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/AnchoredStream.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization
open scoped Matrix.Norms.Elementwise

/-- The anchored matrix stream, subtracting shell values at the origin only at positive levels. -/
@[expose] noncomputable def anchoredStream {d : ℕ} {gamma : ℝ}
    (_hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (x : Vec d) : Mat d :=
  (∑' m : ℕ, j.1 (- (m : ℤ)) x) +
    ∑' m : ℕ, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0)

end SpontaneousStochasticity

end

/-! ### `Statements/AnchoredStreamConvergence.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Filter Homogenization
open scoped BigOperators Matrix.Norms.Elementwise

/-- Each of the two series defining the anchored stream converges locally uniformly. -/
theorem anchoredStream_tendstoLocallyUniformly {d : ℕ} {gamma : ℝ}
    (_hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) :
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d => ∑ m ∈ Finset.range N, j.1 (- (m : ℤ)) x)
      (fun x : Vec d => ∑' m : ℕ, j.1 (- (m : ℤ)) x) atTop ∧
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d =>
        ∑ m ∈ Finset.range N, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0))
      (fun x : Vec d => ∑' m : ℕ, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0)) atTop := by
  sorry

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/PathLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

/-- Probability laws on the Euclidean continuous-path space with the compact-open topology. -/
abbrev PathLaw (d : ℕ) :=
  MeasureTheory.ProbabilityMeasure (MarkovProcess.ContinuousPath (Homogenization.Vec d))

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/IsStrongMarkovPathFamily.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory

/-- A conservative time-homogeneous path family, started at its parameter and
satisfying the restart identity on the finite part of each stopping time. -/
@[expose] def IsStrongMarkovPathFamily {d : ℕ}
    (L : Vec d → PathLaw d) (K : SubMarkovKernelSemigroup (Vec d)) : Prop :=
  Measurable L ∧ K.IsConservative ∧
  (∀ x : Vec d, (L x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1) ∧
  (∀ (t : NNReal) (x : Vec d), (L x).toMeasure.map (ContinuousPath.eval t) = K t x) ∧
  ∀ (x : Vec d) (tau : ContinuousPath (Vec d) → WithTop NNReal)
    (htau : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := Vec d)) tau)
    (A : Set (ContinuousPath (Vec d))), MeasurableSet[htau.measurableSpace] A →
      let mu := (L x).toMeasure.restrict (A ∩ {w | tau w < ⊤})
      mu.map (fun w => ContinuousPath.shift ((tau w).untopD 0) w) =
        mu.bind (fun w => (L (w ((tau w).untopD 0))).toMeasure)

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/OpenCube.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

/-- The axis-parallel open cube of side length `r` with center `z`. -/
@[expose] def openCube {d : ℕ} (z : Homogenization.Vec d) (r : ℝ) :
    Set (Homogenization.Vec d) :=
  Set.pi Set.univ fun i => Set.Ioo (z i - r / 2) (z i + r / 2)

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/IsViscousPathFamily.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory
open scoped BoundedContinuousFunction ENNReal Matrix.Norms.Elementwise

/-- The uniqueness condition for the viscous family: the PDE resolvents on every
bounded open cube are its killed occupation resolvents. -/
@[expose] noncomputable def IsViscousPathFamily {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (L : Vec d → PathLaw d) : Prop := by
  classical
  exact
    (∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily L K) ∧
    ∀ (z : Vec d) (r : ℝ), 0 < r →
      let Q := openCube z r
      (∀ x ∈ Q, (∫⁻ w, ContinuousPath.exitTime Q w ∂(L x).toMeasure) < ⊤) ∧
      ∀ (lam : ℝ), 0 ≤ lam → ∀ f : Q →ᵇ ℝ,
        ∃ (u : H10Function Q) (v : C(closure Q, ℝ)),
          (∀ x : closure Q, (x : Vec d) ∉ Q → v x = 0) ∧
          (∀ᵐ x ∂volume.restrict Q,
            ∀ hx : x ∈ closure Q, u.toH1Function.toFun x = v ⟨x, hx⟩) ∧
          IsScalarForcedWeakSolution
            (fun x => (nu.1 • (1 : Mat d)) + anchoredStream hgamma j x) Q
            (fun x => (if hx : x ∈ Q then f ⟨x, hx⟩ else 0) -
              lam * u.toH1Function.toFun x) u.toH1Function ∧
          ∀ (x : Vec d) (hx : x ∈ Q),
            v ⟨x, subset_closure hx⟩ =
              ∫ w, (∫ t in {t : ℝ | 0 ≤ t ∧
                      ENNReal.ofReal t < ContinuousPath.exitTime Q w},
                    Real.exp (-lam * t) *
                      (if ht : w (Real.toNNReal t) ∈ Q
                        then f ⟨w (Real.toNNReal t), ht⟩ else 0)) ∂(L x).toMeasure

end SpontaneousStochasticity

end

/-! ### `Statements/ViscousPathFamilyProperties.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory

/-- For a fixed viscosity, the characterized families are jointly measurable
in the regular shell sample and the starting point, and each is C₀-Feller. -/
theorem viscousPathFamily_properties {d : ℕ} (_hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (nu : {v : ℝ // 0 < v}) :
    ∃ L : OmegaReg d gamma → Vec d → PathLaw d,
      (∀ j, IsViscousPathFamily hgamma j nu (L j)) ∧
      @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) ∧
      ∀ j, ∃ K : SubMarkovKernelSemigroup (Vec d),
        IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup := by
  sorry

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/Gaussian/IsShellProfile.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- The profile class of the Gaussian example: a nonzero smooth function supported in the
(open, Euclidean) ball of radius `√d / 2` and invariant under permutations and reflections of the
coordinates (equivalently, under every signed permutation matrix). -/
structure IsShellProfile (d : ℕ) (psi : Vec d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ psi
  ne_zero : psi ≠ 0
  tsupport_subset : tsupport psi ⊆ {x | Book.Ch02.vecNorm x < Real.sqrt d / 2}
  signedPerm_invariant :
    ∀ R : Mat d, IsSignedPermutationMatrix R → ∀ x, psi (matVecMul R x) = psi x

end SpontaneousStochasticity.Gaussian

end

/-! ### `Statements/Defs/Gaussian/ProfileAutocorr.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- The autocorrelation `∫ psi(u) psi(u + z) du` of a profile. -/
@[expose] noncomputable def profileAutocorr {d : ℕ} (psi : Vec d → ℝ) (z : Vec d) : ℝ :=
  ∫ u, psi u * psi (u + z)

end SpontaneousStochasticity.Gaussian

end

/-! ### `Statements/Defs/Gaussian/IsGaussianZeroShellLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- Characterization of the law of the zero shell `a (psi * W)` of the Gaussian example:
centred, jointly Gaussian point values, with covariance
`a² (psi ⋆ psi)(y - x) (δ_il δ_km - δ_im δ_kl)` (antisymmetric white noise with independent
standard entries above the diagonal). -/
structure IsGaussianZeroShellLaw (d : ℕ) (a : ℝ) (psi : Vec d → ℝ)
    (mu : ProbabilityMeasure (ShellField d)) : Prop where
  gaussian : IsGaussianProcess
    (fun (p : Vec d × Fin d × Fin d) (j : ShellField d) => j p.1 p.2.1 p.2.2) mu.toMeasure
  mean_zero : ∀ (x : Vec d) (i k : Fin d), ∫ j, j x i k ∂mu.toMeasure = 0
  covariance : ∀ (x y : Vec d) (i k l m : Fin d),
    ∫ j, j x i k * j y l m ∂mu.toMeasure =
      a ^ 2 * profileAutocorr psi (y - x) *
        ((if i = l ∧ k = m then 1 else 0) - (if i = m ∧ k = l then 1 else 0))

end SpontaneousStochasticity.Gaussian

end

/-! ### `Statements/Gaussian/ExistsUniqueGaussianZeroShellLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- Existence and uniqueness of the Gaussian zero-shell law. -/
theorem existsUnique_gaussianZeroShellLaw {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    ∃! mu : ProbabilityMeasure (ShellField d), IsGaussianZeroShellLaw d a psi mu := by
  sorry

end SpontaneousStochasticity.Gaussian

end

/-! ### `Statements/Defs/Gaussian/GaussianZeroShellLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

attribute [-instance] Algsuperdiff.Frozen.Assumptions.ShellField.instTopDerivCarrier
  Algsuperdiff.Frozen.Assumptions.ShellField.instAddCommMonoidDerivCarrier
  Algsuperdiff.Frozen.Assumptions.ShellField.instModuleDerivCarrier
  Algsuperdiff.Frozen.Assumptions.ShellField.instTopHessianCarrier

set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

open scoped Classical in
/-- The law of the zero shell: the unique law with the Gaussian characterization (it exists and is
unique for every admissible profile, `existsUnique_gaussianZeroShellLaw`). The `else` value is never
used; consumers use `isGaussianZeroShellLaw_gaussianZeroShellLaw` only. -/
@[expose] noncomputable def gaussianZeroShellLaw (d : ℕ) (a : ℝ) (psi : Vec d → ℝ) :
    ProbabilityMeasure (ShellField d) :=
  if h : ∃! mu : ProbabilityMeasure (ShellField d), IsGaussianZeroShellLaw d a psi mu then
    h.choose
  else
    diracProba (Subtype.mk ((0 : C(Vec d, Mat d)), (0 : C(Vec d, Vec d →L[ℝ] Mat d)),
        (0 : C(Vec d, Vec d →L[ℝ] (Vec d →L[ℝ] Mat d))))
        ⟨fun x => hasFDerivAt_const (0 : Mat d) x,
          fun x => hasFDerivAt_const (0 : Vec d →L[ℝ] Mat d) x,
          fun _ _ _ => by simp⟩ : ShellField d)

end SpontaneousStochasticity.Gaussian

end

/-! ### `Statements/Gaussian/IsGaussianZeroShellLawGaussianZeroShellLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- Characterization of `gaussianZeroShellLaw`. -/
theorem isGaussianZeroShellLaw_gaussianZeroShellLaw {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    IsGaussianZeroShellLaw d a psi (gaussianZeroShellLaw d a psi) := by
  sorry

end SpontaneousStochasticity.Gaussian

end

/-! ### `Statements/Defs/Gaussian/GaussianCstar.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- The constant `(d - 1) a² ‖psi‖²_{L²} / (d log 3)`: the value of `c*` for the Gaussian example. -/
@[expose] noncomputable def gaussianCstar (d : ℕ) (a : ℝ) (psi : Vec d → ℝ) : ℝ :=
  ((d : ℝ) - 1) * a ^ 2 * (∫ x, psi x ^ 2) / ((d : ℝ) * Real.log 3)

end SpontaneousStochasticity.Gaussian

end

/-! ### `Statements/Defs/Gaussian/ShellSequenceLawOf.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- The sequence law with independent shells, the `n`th distributed as the zero shell rescaled by
`triadicScale gamma n`. -/
@[expose] noncomputable def shellSequenceLawOf {d : ℕ} (gamma : ℝ)
    (mu : ProbabilityMeasure (ShellField d)) : ProbabilityMeasure (ShellSequence d) :=
  ⟨Measure.infinitePi fun n : ℤ => (mu.map (ShellField.triadicScale gamma n)).toMeasure,
    inferInstance⟩

end SpontaneousStochasticity.Gaussian

end

/-! ### `Statements/Defs/Gaussian/GaussianShellLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- The law of the Gaussian shells `j_n(x) = a 3^{γn} (psi * W_n)(3^{-n} x)`. -/
@[expose] noncomputable def gaussianShellLaw (d : ℕ) (gamma a : ℝ) (psi : Vec d → ℝ) :
    ProbabilityMeasure (ShellSequence d) :=
  shellSequenceLawOf gamma (gaussianZeroShellLaw d a psi)

end SpontaneousStochasticity.Gaussian

end

/-! ### `Statements/Gaussian/ShellLawGaussianShellLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- The Gaussian example: for every admissible profile and every small amplitude, the Gaussian shells satisfy the
standing shell-law assumptions, with `c* = gaussianCstar d a psi`, for every `gamma ∈ (0, 1/4]`. -/
theorem shellLaw_gaussianShellLaw (d : ℕ) (hd : 2 ≤ d) (psi : Vec d → ℝ)
    (hpsi : IsShellProfile d psi) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a : ℝ, 0 < a → a ≤ a0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ (1 : ℝ) / 4 →
        ShellLaw d gamma (gaussianCstar d a psi) (gaussianShellLaw d gamma a psi) := by
  sorry

end SpontaneousStochasticity.Gaussian

end

/-! ### `Statements/Gaussian/ExistsShellLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- Non-vacuity of the standing shell-law assumptions: in every dimension `d ≥ 2` there is `c0 > 0` such that
every `c* ∈ (0, c0]` and every `gamma ∈ (0, 1/4]` admit a shell law. -/
theorem exists_shellLaw (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ (1 : ℝ) / 4 →
        ∃ P : ProbabilityMeasure (ShellSequence d), ShellLaw d gamma cstar P := by
  sorry

end SpontaneousStochasticity.Gaussian

end

/-! ### `Statements/Defs/Yaglom/IsWholeSpaceWeakResolvent.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The whole-space weak resolvent equation λu − ∇·(νI + κ)∇u = f, κ the anchored stream of the
sample, with the gradient recorded in its L² class (a copy of
`Interfaces.Energyform.isWholeSpaceWeakResolvent`). -/
noncomputable def IsWholeSpaceWeakResolvent {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (lam : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) : Prop :=
  HasWeakGradientOn Set.univ (⇑u.1) (fun x => WithLp.ofLp (u.2 x)) ∧
    ∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
      lam * (∫ x, u.1 x * phi x) +
        (∫ x, vecDot
          (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (WithLp.ofLp (u.2 x)))
          (fun i => fderiv ℝ (⇑phi) x (basisVec i))) =
        ∫ x, f x * phi x

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/PosReal.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The positive real numbers, used for radii, viscosity and damping. -/
abbrev PosReal := {r : ℝ // 0 < r}

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/RightZero.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The filter for limits through positive real numbers tending to zero. -/
noncomputable def rightZero : Filter PosReal :=
  Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/EVec.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- Euclidean space ℝᵈ, with its Euclidean norm. -/
abbrev EVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/WholeL2.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- Real L²(ℝᵈ) with Lebesgue measure. -/
noncomputable abbrev WholeL2 (d : ℕ) := Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/H1Pair.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- An L² scalar and an L² vector field, used to record the scalar and its weak gradient. -/
noncomputable abbrev H1Pair (d : ℕ) := WholeL2 d × Lp (EVec d) 2 (volume : Measure (Vec d))

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/SmoothStream.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The smooth, compactly supported skew-symmetric matrix fields h on ℝᵈ. -/
abbrev SmoothStream (d : ℕ) := {h : Vec d → Mat d //
  ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ ∀ x, matTranspose (h x) = -h x}

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/IsSmoothResolvent.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The weak equation λθ − ∇·((νI − h)∇θ) = f for a smooth stream h,
with the L² weak gradient of θ recorded alongside θ. -/
noncomputable def IsSmoothResolvent {d : ℕ} (h : SmoothStream d) (nu lam : PosReal)
    (f : WholeL2 d) (w : H1Pair d) : Prop :=
  HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x)) ∧
  ∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
    lam.1 * (∫ x, w.1 x * phi x) +
      (∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) - h.1 x) (WithLp.ofLp (w.2 x)))
        (fun i => fderiv ℝ (⇑phi) x (basisVec i))) = ∫ x, f x * phi x

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/UnitSphere.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The unit sphere ∂B₁ of ℝᵈ. -/
abbrev UnitSphere (d : ℕ) := Metric.sphere (0 : EVec d) 1

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/DirectionMeasure.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- Surface measure σ on ∂B₁ divided by its total mass. -/
noncomputable def directionMeasure (d : ℕ) : Measure (UnitSphere d) :=
  ((volume : Measure (EVec d)).toSphere Set.univ)⁻¹ • (volume : Measure (EVec d)).toSphere

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/SphereMean.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The normalized surface integral ⨍ over the unit sphere ∂B₁. -/
noncomputable def sphereMean {d : ℕ} (a : UnitSphere d → ℝ) : ℝ :=
  ∫ e, a e ∂directionMeasure d

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/StreamVelocity.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The velocity ∇·h of a smooth stream h, with the matrix divergence taken by columns. -/
noncomputable def streamVelocity {d : ℕ} (h : SmoothStream d) (x : Vec d) : Vec d :=
  fun j => ∑ i, fderiv ℝ (fun z => h.1 z i j) x (basisVec i)

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/Increment.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The increment δᵧw(x) = w(x + y) − w(x) at separation y. -/
def increment {d : ℕ} {T : Type*} [Sub T] (w : Vec d → T) (y : EVec d) (x : Vec d) : T :=
  w (x + WithLp.ofLp y) - w x

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/SmoothFluxDensity.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The longitudinal velocity increment at separation re times the squared scalar increment |δᵣₑθ|². -/
noncomputable def smoothFluxDensity {d : ℕ} (h : SmoothStream d) (w : WholeL2 d)
    (r : PosReal) (e : UnitSphere d) (x : Vec d) : ℝ :=
  vecDot (increment (streamVelocity h) (r.1 • e.1) x) (WithLp.ofLp e.1) * (increment (⇑w) (r.1 • e.1) x)^2

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/SmoothFlux.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The flux Y_h^ν(r) for a smooth stream h, obtained by integrating the flux density in space
and averaging over unit directions. -/
noncomputable def smoothFlux {d : ℕ} (h : SmoothStream d) (w : WholeL2 d) (r : PosReal) : ℝ :=
  sphereMean (fun e => ∫ x, smoothFluxDensity h w r e x)

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/Approximates.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

attribute [-instance] Matrix.instUniformSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- Local uniform convergence of the smooth streams to the target stream k̃. -/
noncomputable def Approximates {d : ℕ} (h : ℕ → SmoothStream d) (k : Vec d → Mat d) : Prop :=
  TendstoLocallyUniformly (fun n => (h n).1) k atTop

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/IsFluxLimit.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The common flux limit Y^ν(r) of the smooth resolvent fluxes for every locally uniform
smooth approximation of k̃, with at least one such approximation. -/
noncomputable def IsFluxLimit {d : ℕ} (k : Vec d → Mat d) (nu lam : PosReal) (f : WholeL2 d)
    (r : PosReal) (Y : ℝ) : Prop :=
  (∃ h : ℕ → SmoothStream d, Approximates h k) ∧
  ∀ h : ℕ → SmoothStream d, Approximates h k →
    ∃ w : ℕ → H1Pair d, (∀ n, IsSmoothResolvent (h n) nu lam f (w n)) ∧
      Tendsto (fun n => smoothFlux (h n) (w n).1 r) atTop (𝓝 Y)

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/StructureFunction.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The direction average of the squared L² increment ‖δᵣₑθ‖₂². -/
noncomputable def structureFunction {d : ℕ} (w : WholeL2 d) (r : ℝ) : ℝ :=
  sphereMean (fun e => ∫ x, (increment (⇑w) (r • e.1) x)^2)

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/BallMean.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The normalized Lebesgue integral ⨍ over the ball Bᵣ centered at zero. -/
noncomputable def ballMean {d : ℕ} (r : PosReal) (a : EVec d → ℝ) : ℝ :=
  ((volume : Measure (EVec d)).real (Metric.ball 0 r.1))⁻¹ * ∫ y in Metric.ball 0 r.1, a y

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/ScalarProduct.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The real L² pairing ⟨f,w⟩ given by the spatial integral of the product. -/
noncomputable def scalarProduct {d : ℕ} (f w : Vec d → ℝ) : ℝ := ∫ x, f x * w x

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/SourceDensity.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The source pairing ⟨δᵧθ, δᵧ(f − λθ)⟩ at separation y. -/
noncomputable def sourceDensity {d : ℕ} (w f : WholeL2 d) (lam : PosReal) (y : EVec d) : ℝ :=
  scalarProduct (increment (⇑w) y) (increment (⇑(f - lam.1 • w)) y)

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/RadialDensity.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The radial derivative of the squared L² increment in direction e,
given by twice the pairing of δᵣₑθ with the translated directional gradient. -/
noncomputable def radialDensity {d : ℕ} (w : H1Pair d) (r : PosReal) (e : UnitSphere d) : ℝ :=
  2 * ∫ x, increment (⇑w.1) (r.1 • e.1) x *
    vecDot (WithLp.ofLp e.1) (WithLp.ofLp (w.2 (x + WithLp.ofLp (r.1 • e.1))))

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/BalanceRhs.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The diffusion, dissipation and source terms in the two-point formula for Y^ν(r)/r. -/
noncomputable def balanceRhs {d : ℕ} (nu lam : PosReal) (f : WholeL2 d) (w : H1Pair d) (r : PosReal) : ℝ :=
  (2 * nu.1 / r.1) * sphereMean (radialDensity w r) -
    (4 / (d : ℝ)) * (nu.1 * ‖w.2‖^2) + (2 / (d : ℝ)) * ballMean r (sourceDensity w.1 f lam)

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/IsBalance.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The two-point identity for Y^ν(r)/r, including the radial derivative of the direction-averaged
squared increment and integrability of the terms. -/
noncomputable def IsBalance {d : ℕ} (nu lam : PosReal) (f : WholeL2 d) (w : H1Pair d)
    (r : PosReal) (Y : ℝ) : Prop :=
  (∀ e : UnitSphere d, Integrable (fun x => (increment (⇑w.1) (r.1 • e.1) x)^2) ∧
    Integrable (fun x => increment (⇑w.1) (r.1 • e.1) x *
      vecDot (WithLp.ofLp e.1) (WithLp.ofLp (w.2 (x + WithLp.ofLp (r.1 • e.1)))))) ∧
  Integrable (fun e : UnitSphere d => ∫ x, (increment (⇑w.1) (r.1 • e.1) x)^2) (directionMeasure d) ∧
  Integrable (radialDensity w r) (directionMeasure d) ∧
  (∀ y : EVec d, Integrable (fun x => increment (⇑w.1) y x * increment (⇑(f - lam.1 • w.1)) y x)) ∧
  IntegrableOn (sourceDensity w.1 f lam) (Metric.ball 0 r.1) ∧
  HasDerivAt (structureFunction w.1) (sphereMean (radialDensity w r)) r.1 ∧
  Y / r.1 = balanceRhs nu lam f w r

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Yaglom/TwoPointBalance.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The two-point balance for the stationary scalar of a smooth stream and of the model (Lemma 12.5). -/
theorem twoPointBalance (d : ℕ) (_hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (lam nu : PosReal) (f : WholeL2 d) :
    (∀ h : SmoothStream d, ∃! w : H1Pair d, IsSmoothResolvent h nu lam f w) ∧
    (∀ h w, IsSmoothResolvent h nu lam f w → ∀ r : PosReal,
      (∀ e : UnitSphere d, Integrable (smoothFluxDensity h w.1 r e)) ∧
      Integrable (fun e : UnitSphere d => ∫ x, smoothFluxDensity h w.1 r e x) (directionMeasure d) ∧
      IsBalance nu lam f w r (smoothFlux h w.1 r)) ∧
    ∃ Y : OmegaReg d gamma → PosReal → ℝ,
      (∀ r, Measurable (fun j => Y j r)) ∧
      ∀ j : OmegaReg d gamma, ∃! w : H1Pair d,
        IsWholeSpaceWeakResolvent hg j nu lam.1 f w ∧
        let k := fun x => -anchoredStream hg j x
        (∀ h : ℕ → SmoothStream d, Approximates h k →
          ∃ wSeq : ℕ → H1Pair d, (∀ n, IsSmoothResolvent (h n) nu lam f (wSeq n)) ∧
            Tendsto wSeq atTop (𝓝 w)) ∧
        (∀ r, IsFluxLimit k nu lam f r (Y j r) ∧ IsBalance nu lam f w r (Y j r)) ∧
        Tendsto (fun r : PosReal => Y j r / r.1) rightZero (𝓝 0) := by
  sorry

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/DomainFluxPairing.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

attribute [-instance] CommCStarAlgebra.toNormedCommRing

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The Sobolev pairing of the localized gradient with the transposed stream times a test, the
two Bessel potentials of opposite orders (a copy of `Interfaces.Domain.hasDomainFluxPairing`). -/
noncomputable def domainFluxPairing {d : ℕ} (theta : ℝ)
    (kappa : Vec d → Mat d) (u zeta : Vec d → ℝ)
    (psi : EuclideanSpace ℝ (Fin d) → Fin d → ℂ) (value : ℂ) : Prop :=
  let E := EuclideanSpace ℝ (Fin d)
  let L2 := Lp ℂ 2 (volume : Measure E)
  ∃ (w : L2) (D b B : Fin d → L2),
    (∀ᵐ x ∂(volume : Measure E), w x =
      Complex.ofReal (zeta (WithLp.ofLp x) * u (WithLp.ofLp x))) ∧
    (∀ i,
      besselPotential E ℂ (-theta)
        (LineDeriv.lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistribution w)) =
          Lp.toTemperedDistribution (D i) ∧
      (∀ᵐ x ∂(volume : Measure E), b i x =
        ∑ k, Complex.ofReal (kappa (WithLp.ofLp x) k i) * psi x k) ∧
      besselPotential E ℂ theta (Lp.toTemperedDistribution (b i)) = Lp.toTemperedDistribution (B i)) ∧
    value = ∑ i, inner ℂ (D i) (B i)

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/IsCurrentPair.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The real Sobolev pairing ⟨J,ψ⟩ for a test supported in K, computed with a cutoff
equal to one near K and an order between γ/2 and γ. -/
noncomputable def IsCurrentPair {d : ℕ} {G : Opens (Vec d)} (gamma : ℝ)
    (k : Vec d → Mat d) (u : Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
    (K : Set (Vec d)) (psi : Vec d → Vec d) (a : ℝ) : Prop :=
  ∃ (q : ℝ) (zeta : 𝓓(G, ℝ)), gamma / 2 < q ∧ q < gamma ∧
    K ⊆ interior {x | zeta x = 1} ∧ (∀ x ∉ K, psi x = 0) ∧
    ∃ b : ℂ, domainFluxPairing q k (⇑u) (⇑zeta)
      (fun x i => Complex.ofReal (psi (WithLp.ofLp x) i)) b ∧ b.re = a

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/WindowGrad.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The vector test w∇χ obtained by multiplying the window gradient by the scalar w. -/
noncomputable def windowGrad {d : ℕ} {G : Opens (Vec d)} (chi : 𝓓(G, ℝ))
    (w : Vec d → ℝ) (x : Vec d) : Vec d := fun i => w x * fderiv ℝ (⇑chi) x (basisVec i)

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/IsLocalDissipation.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The window dissipation 𝒟(θ;χ) = −∫ χθ Lθ − ⟨J,θ∇χ⟩,
with the spatial product integrable and the current pairing defined. -/
noncomputable def IsLocalDissipation {d : ℕ} {G : Opens (Vec d)} (gamma : ℝ)
    (k : Vec d → Mat d) (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
    (chi : 𝓓(G, ℝ)) (D : ℝ) : Prop :=
  IntegrableOn (fun x => chi x * u x * v x) (G : Set (Vec d)) ∧
  ∃ a : ℝ, IsCurrentPair gamma k u (tsupport (⇑chi)) (windowGrad chi (⇑u)) a ∧
    D = -(∫ x in (G : Set (Vec d)), chi x * u x * v x) - a

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/SepBall.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The open ball Bᵣ₀ of separation vectors with length less than r₀. -/
abbrev SepBall (d : ℕ) (r0 : PosReal) := Metric.ball (0 : EVec d) r0.1

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/NormalComponent.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The outward normal component F(re) · e on the sphere of radius r. -/
noncomputable def normalComponent {d : ℕ} {r r0 : PosReal} (hr : r.1 < r0.1)
    (F : SepBall d r0 → EVec d) (e : UnitSphere d) : ℝ :=
  vecDot (WithLp.ofLp (F ⟨r.1 • e.1, by
    have he : ‖e.1‖ = 1 := by simp
    simpa [SepBall, norm_smul, abs_of_pos r.2, he] using hr⟩)) (WithLp.ofLp e.1)

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/OddNormalComponent.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The longitudinal flux −2(F(re) − F(−re)) · e in direction e. -/
noncomputable def oddNormalComponent {d : ℕ} {r r0 : PosReal} (hr : r.1 < r0.1)
    (F : SepBall d r0 → EVec d) (e : UnitSphere d) : ℝ :=
  -2 * vecDot (WithLp.ofLp (F ⟨r.1 • e.1, by
      have he : ‖e.1‖ = 1 := by simp
      simpa [SepBall, norm_smul, abs_of_pos r.2, he] using hr⟩ -
    F ⟨-(r.1 • e.1), by
      have he : ‖e.1‖ = 1 := by simp
      simpa [SepBall, norm_smul, abs_of_pos r.2, he] using hr⟩)) (WithLp.ofLp e.1)

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/SeparationOpen.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The separation ball Bᵣ₀ as the open domain for compactly supported smooth tests. -/
noncomputable def separationOpen (d : ℕ) (r0 : PosReal) : Opens (EVec d) :=
  ⟨SepBall d r0, Metric.isOpen_ball⟩

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/HasWeakDivergence.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The identity ∇ᵧ·F = g on Bᵣ₀, expressed by integration by parts
against every compactly supported smooth scalar test. -/
noncomputable def HasWeakDivergence {d : ℕ} {r0 : PosReal} (F : SepBall d r0 → EVec d)
    (g : SepBall d r0 → ℝ) : Prop :=
  let mu := (volume : Measure (EVec d)).comap (Subtype.val : SepBall d r0 → EVec d)
  ∀ psi : 𝓓(separationOpen d r0, ℝ),
    let a := fun y : SepBall d r0 => g y * psi y.1
    let b := fun y : SepBall d r0 => fderiv ℝ (⇑psi) y.1 (F y)
    Integrable a mu ∧ Integrable b mu ∧ (∫ y, a y ∂mu) = -(∫ y, b y ∂mu)

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/HolderExponent.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The Hölder estimate on Bᵣ₀ with exponent β and one constant for all pairs of separations. -/
def HolderExponent {d : ℕ} {r0 : PosReal} {T : Type*} [PseudoMetricSpace T]
    (F : SepBall d r0 → T) (beta : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, dist (F x) (F y) ≤ C * Real.rpow (dist x y) beta

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/IsLocalField.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The pointwise formulas for F_χ(y) = ⟨J,χ δᵧθ⟩ and its divergence value g(y),
using the translated scalar in the window-gradient term and in the pairing with Lθ. -/
noncomputable def IsLocalField {d : ℕ} {G : Opens (Vec d)} (gamma : ℝ)
    (k : Vec d → Mat d) (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
    (chi : 𝓓(G, ℝ)) (r0 : PosReal) (F : SepBall d r0 → EVec d) (g : SepBall d r0 → ℝ) : Prop :=
  ∀ y : SepBall d r0,
    let translate := fun x : Vec d => u (x + WithLp.ofLp y.1)
    (∀ i, IsCurrentPair gamma k u (tsupport (⇑chi))
      (fun x j => if j = i then chi x * increment (⇑u) y.1 x else 0) (F y i)) ∧
    IntegrableOn (fun x => chi x * translate x * v x) (G : Set (Vec d)) ∧
    ∃ a : ℝ, IsCurrentPair gamma k u (tsupport (⇑chi)) (windowGrad chi translate) a ∧
      g y = -(∫ x in (G : Set (Vec d)), chi x * translate x * v x) - a

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/WindowBuffer.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The support condition supp χ + B̄ᵣ₀ ⊆ G for all translations up to radius r₀. -/
noncomputable def WindowBuffer {d : ℕ} {G : Opens (Vec d)} (chi : 𝓓(G, ℝ)) (r0 : PosReal) : Prop :=
  ∀ x ∈ tsupport (⇑chi), ∀ y ∈ Metric.closedBall (0 : EVec d) r0.1,
    x + WithLp.ofLp y ∈ (G : Set (Vec d))

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/NonconstantOnComponent.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The condition that θ is not almost everywhere constant on some connected component of {χ > 0}. -/
noncomputable def NonconstantOnComponent {d : ℕ} {G : Opens (Vec d)}
    (u : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) (chi : 𝓓(G, ℝ)) : Prop :=
  ∃ x ∈ {y | 0 < chi y}, ¬ ∃ a : ℝ, ∀ᵐ y ∂volume.restrict (connectedComponentIn {z | 0 < chi z} x), u y = a

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/PathTransition.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory
open scoped ENNReal NNReal

/-- Expected value at time `t`, killed on exiting `G`. Taking `G = univ`
gives the whole-space transition. For unbounded data the (L^2) action
uses the integrable expectation at almost every starting point. -/
@[expose] noncomputable def pathTransition {d : ℕ} (L : Vec d → PathLaw d)
    (G : TopologicalSpace.Opens (Vec d)) (t : ℝ≥0) (f : Vec d → ℝ) (x : Vec d)
    (_hf : Integrable (fun w : ContinuousPath (Vec d) => f (w t))
      ((L x).toMeasure.restrict {w | (t : ℝ≥0∞) < ContinuousPath.exitTime G w})) : ℝ :=
  ∫ w in {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime G w},
    f (w t) ∂(L x).toMeasure

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/IsL2PathOrbit.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory
open scoped ENNReal NNReal

/-- The (L^2(G)) orbit of a datum under the path transitions, using zero extension
on the spatial side and integrable expectations at a.e. starting point. -/
@[expose] noncomputable def IsL2PathOrbit {d : ℕ} (L : Vec d → PathLaw d)
    (G : TopologicalSpace.Opens (Vec d)) (f : Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
    (orbit : ℝ≥0 → Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) : Prop :=
  let U : Set (Vec d) := G
  ∀ t, ∀ᵐ x ∂volume.restrict U,
    ∃ hf : Integrable (fun w : ContinuousPath (Vec d) => U.indicator (⇑f) (w t))
      ((L x).toMeasure.restrict {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}),
      orbit t x = pathTransition L G t (U.indicator (⇑f)) x hf

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/HasPathGeneratorValue.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Filter Homogenization MeasureTheory
open scoped NNReal Topology

/-- The graph of the strong (L^2) generator, with zero extension for the
killed transitions and a strong right difference quotient at zero. -/
@[expose] noncomputable def HasPathGeneratorValue {d : ℕ} (L : Vec d → PathLaw d)
    (G : TopologicalSpace.Opens (Vec d)) (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) : Prop :=
  ∃ orbit, IsL2PathOrbit L G u orbit ∧
    Tendsto (fun t : ℝ≥0 => ((t : ℝ)⁻¹) • (orbit t - u))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 v)

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/IsInviscidLimitFamily.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

attribute [-instance] T35Space.toT0Space

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory

/-- A locally uniform Lévy–Prokhorov limit on a measurable, sign-invariant
full-probability subset of the regular samples. -/
@[expose] noncomputable def IsInviscidLimitFamily {d : ℕ} {gamma : ℝ}
    (P : ProbabilityMeasure (ShellSequence d))
    (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d)
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) : Prop :=
  letI : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  SignInvariant A ∧ MeasurableSet A ∧ P.toMeasure A = 1 ∧
  ∀ j : A, ∀ E : Set (Vec d), IsCompact E →
    ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
      ∀ nu : {v : ℝ // 0 < v}, nu.1 < delta → ∀ x ∈ E,
        levyProkhorovDist (viscous ⟨j.1, hAreg j.2⟩ nu x).toMeasure (L j x).toMeasure < eps

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/TriadicCube.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

attribute [-instance] HasSolidNorm.orderClosedTopology

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization TopologicalSpace

/-- The open cube of side length `3^M` centred at the origin. -/
@[expose] noncomputable def triadicCube (d : ℕ) (M : ℕ+) : Opens (Vec d) :=
  ⟨openCube 0 ((3 : ℝ) ^ (M : ℕ)), by
    exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)⟩

end SpontaneousStochasticity

end

/-! ### `Statements/Yaglom/YaglomLocal.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- Yaglom's law in a window at zero viscosity (Theorem 12.3). -/
theorem yaglomLocal (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → PosReal → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ (B : Set (ShellSequence d)), B ⊆ A ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ k : A, (k.1 = j ∨ k.1 = ShellField.negateSequence j) →
          let K := anchoredStream hg ⟨k.1, hAreg k.2⟩
          ∀ G : Opens (Vec d), (G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M) →
          ∀ u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d))), HasPathGeneratorValue (L k) G u v →
          ∀ chi : 𝓓(G, ℝ), (∀ x, 0 ≤ chi x) → ∀ r0 : PosReal, WindowBuffer chi r0 →
          ∃ (D : ℝ) (F : SepBall d r0 → EVec d) (g : SepBall d r0 → ℝ),
            IsLocalDissipation gamma K u v chi D ∧ IsLocalField gamma K u v chi r0 F g ∧
            HasWeakDivergence F g ∧
            (∀ beta : ℝ, 0 < beta → beta < 1 - gamma → HolderExponent F beta ∧ HolderExponent g beta) ∧
            (let z : SepBall d r0 := ⟨0, by simpa [SepBall] using r0.2⟩
             F z = 0 ∧ g z = D ∧ 0 ≤ D) ∧
            (∀ eps : ℝ, 0 < eps → ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : PosReal) (hr : r.1 < r0.1),
              Integrable (normalComponent hr F) (directionMeasure d) ∧
              Integrable (oddNormalComponent hr F) (directionMeasure d) ∧
              |sphereMean (normalComponent hr F) - (r.1 / (d : ℝ)) * D| ≤
                C * Real.rpow r.1 (2 - gamma - eps) ∧
              |sphereMean (oddNormalComponent hr F) + (4 * r.1 / (d : ℝ)) * D| ≤
                4 * C * Real.rpow r.1 (2 - gamma - eps)) ∧
            (NonconstantOnComponent u chi → 0 < D) := by
  sorry

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/TotalDissipation.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The whole-space dissipation 𝒟(θ) = −⟨θ,Lθ⟩. -/
noncomputable def totalDissipation {d : ℕ} (u v : WholeL2 d) : ℝ := -scalarProduct (⇑u) (⇑v)

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/DilatedWindow.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

attribute [-instance] NonUnitalNonAssocSemiring.toDistribSMul

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The window χ_R(x) = χ(x/R) at scale R. -/
noncomputable def dilatedWindow {d : ℕ} (chi : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (R : PosReal) : 𝓓((⊤ : Opens (Vec d)), ℝ) := by
  let H : Vec d ≃ₜ Vec d := Homeomorph.smulOfNeZero R.1⁻¹ (inv_ne_zero R.2.ne')
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => R.1⁻¹ • x) := contDiff_const_smul _
  exact ⟨fun x => chi (R.1⁻¹ • x), chi.contDiff.comp hs,
    chi.hasCompactSupport.comp_homeomorph H, Set.subset_univ _⟩

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/WindowSup.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The essential supremum norm ‖χ‖∞ of the window. -/
noncomputable def windowSup {d : ℕ} (chi : 𝓓((⊤ : Opens (Vec d)), ℝ)) : ℝ :=
  (eLpNorm (fun x : Vec d => chi x) ∞ (volume : Measure (Vec d))).toReal

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Yaglom/YaglomMass.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The total mass of the local dissipation (Proposition 12.3). -/
theorem yaglomMass (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → PosReal → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ (B : Set (ShellSequence d)), B ⊆ A ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ k : A, (k.1 = j ∨ k.1 = ShellField.negateSequence j) →
          let K := anchoredStream hg ⟨k.1, hAreg k.2⟩
          ∀ u v : WholeL2 d, HasPathGeneratorValue (L k) ⊤ u v →
          Integrable (fun x => u x * v x) ∧
          ∀ chi : 𝓓((⊤ : Opens (Vec d)), ℝ), (∀ x, 0 ≤ chi x) →
          ∃ D : ℝ, IsLocalDissipation gamma K u v chi D ∧
            0 ≤ D ∧ D ≤ windowSup chi * totalDissipation u v ∧
            ((∀ x, chi x ≤ 1) → (∀ᶠ x in 𝓝 0, chi x = 1) →
              ∃ DR JR : PosReal → ℝ,
                (∀ R : PosReal,
                  let chiR := dilatedWindow chi R
                  IsLocalDissipation (G := ⊤) gamma K u v chiR (DR R) ∧
                  IsCurrentPair (G := ⊤) gamma K u (tsupport (⇑chiR))
                    (windowGrad chiR (⇑u)) (JR R)) ∧
                Tendsto DR (Filter.comap Subtype.val atTop) (𝓝 (totalDissipation u v)) ∧
                Tendsto JR (Filter.comap Subtype.val atTop) (𝓝 0)) := by
  sorry

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Yaglom/IsCurrentPairUnique.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The value of the current on a test supported in a compact set does not depend on the Sobolev order or on the cutoff used
to compute it. -/
theorem isCurrentPair_unique {d : ℕ} {G : Opens (Vec d)} (gamma : ℝ) (k : Vec d → Mat d)
    (u : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) (K : Set (Vec d)) (_hK : IsCompact K)
    (psi : Vec d → Vec d) (a a' : ℝ) :
    IsCurrentPair gamma k u K psi a → IsCurrentPair gamma k u K psi a' → a = a' := by
  sorry

end SpontaneousStochasticity.Yaglom

end
