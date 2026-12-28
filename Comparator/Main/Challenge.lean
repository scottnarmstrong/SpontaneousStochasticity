module

public import Algsuperdiff.Assumptions.ShellField.J2Observable
public import Algsuperdiff.Frozen.Assumptions.ShellField
public import Algsuperdiff.Frozen.Assumptions.ShellLawPrefix
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
public import Homogenization.Ambient.Basic
public import Homogenization.Ambient.Euclidean
public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Sobolev.WeakDerivatives
public import MarkovProcess.Feller.Semigroup
public import MarkovProcess.Lifetime.ExitTime
public import MarkovProcess.Path.Basic
public import MarkovProcess.Path.ExitTime
public import MarkovProcess.Path.Polish
public import MarkovProcess.Trajectory.StoppingLtTop
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Sets.Opens
-- CoarseGraining and Superdiffusion both prove one lemma on cubes, under the same name, and Lean keeps the version loaded last.
-- In the library this is the version of the following module, so it is loaded here after the others.
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Regularity.NestedCubeCutoff
meta import Lean.Elab.Command
meta import Lean.Meta.Tactic.AuxLemma

/-!
# Statements: the main theorems of the introduction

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

/-! ### `Statements/QuenchedPathSelection.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory
open scoped NNReal

/-- Quenched path selection and spontaneous stochasticity (Theorem 1.1).
The viscous witness is specified by its unique defining property. -/
theorem quenchedPathSelection (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    letI : MetricSpace (ContinuousPath (Vec d)) :=
      TopologicalSpace.metrizableSpaceMetric _
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        ∃ viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d,
          (∀ j nu, IsViscousPathFamily ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
            j nu (viscous j nu)) ∧
          ∃ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d),
            SignInvariant A ∧ MeasurableSet A ∧ P.toMeasure A = 1 ∧
            @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) ∧
            ∀ j : A,
              Continuous (L j) ∧
              (∃ K : SubMarkovKernelSemigroup (Vec d),
                IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup) ∧
              (∀ E : Set (Vec d), IsCompact E →
                ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
                  ∀ nu : {v : ℝ // 0 < v}, nu.1 < delta → ∀ x ∈ E,
                    levyProkhorovDist (viscous ⟨j.1, hAreg j.2⟩ nu x).toMeasure
                      (L j x).toMeasure < eps) ∧
              (∀ (x : Vec d) (T : ℝ≥0), 0 < T →
                ∀ w : C(Set.Icc (0 : ℝ≥0) T, Vec d),
                  (L j x).toMeasure
                    {p | ∀ t : Set.Icc (0 : ℝ≥0) T, p t.1 = w t} = 0) ∧
              ∀ x y : Vec d,
                (L j x).toMeasure {w | ∃ s : ℝ≥0, 0 < s ∧ w s = y} = 0 := by
  sorry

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

/-! ### `Statements/Defs/InviscidSpreadingLength.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open scoped NNReal

/-- The inviscid spreading length at nonnegative time, with the shell-strength
normalization. -/
@[expose] noncomputable def inviscidSpreadingLength {gamma cstar : ℝ}
    (_hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (_hcstar : 0 < cstar)
    (t : ℝ≥0) : ℝ :=
  Real.rpow (Real.sqrt (cstar / gamma) * (t : ℝ)) (1 / (2 - gamma))

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/RescaledTimeLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory
open scoped NNReal

/-- Pushforward by the positive-time coordinate divided by the inviscid spreading length. -/
@[expose] noncomputable def rescaledTimeLaw {d : ℕ} {gamma cstar : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (t : ℝ≥0) (_ht : 0 < t) (L : PathLaw d) : ProbabilityMeasure (Vec d) := by
  let f : ContinuousPath (Vec d) → Vec d :=
    fun w => (inviscidSpreadingLength hgamma hcstar t)⁻¹ • ContinuousPath.eval t w
  have hf : Continuous f :=
    (ContinuousPath.continuous_eval t).const_smul (inviscidSpreadingLength hgamma hcstar t)⁻¹
  exact ⟨L.toMeasure.map f,
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance⟩

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/RescaledDifferenceLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory
open scoped NNReal

/-- The rescaled difference of the time coordinates of two independent paths of law `L`. -/
@[expose] noncomputable def rescaledDifferenceLaw {d : ℕ} {gamma cstar : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (t : ℝ≥0) (_ht : 0 < t) (L : PathLaw d) : ProbabilityMeasure (Vec d) := by
  let f : ContinuousPath (Vec d) × ContinuousPath (Vec d) → Vec d :=
    fun w => (inviscidSpreadingLength hgamma hcstar t)⁻¹ •
      (ContinuousPath.eval t w.1 - ContinuousPath.eval t w.2)
  have hf : Continuous f := by
    dsimp only [f]
    exact (((ContinuousPath.continuous_eval t).comp
      (continuous_fst : Continuous (Prod.fst :
        ContinuousPath (Vec d) × ContinuousPath (Vec d) → ContinuousPath (Vec d)))).sub
      ((ContinuousPath.continuous_eval t).comp continuous_snd)).const_smul
        (inviscidSpreadingLength hgamma hcstar t)⁻¹
  exact ⟨(L.toMeasure.prod L.toMeasure).map f,
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance⟩

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/BoundedLipschitzDist.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory
open scoped BoundedContinuousFunction

/-- The supremum over tests with sup norm plus Euclidean Lipschitz seminorm at most one. -/
@[expose] noncomputable def boundedLipschitzDist {d : ℕ}
    (mu eta : ProbabilityMeasure (Vec d)) : ℝ :=
  sSup {v : ℝ | ∃ (g : Vec d →ᵇ ℝ) (K : ℝ), 0 ≤ K ∧ ‖g‖ + K ≤ 1 ∧
    (∀ x y, |g x - g y| ≤ K * euclideanDist x y) ∧
    v = |(∫ x, g x ∂mu.toMeasure) - (∫ x, g x ∂eta.toMeasure)|}

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/GaussianLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory ProbabilityTheory

/-- The Gaussian with mean `a` and positive semidefinite covariance `S`,
including singular covariances. -/
@[expose] noncomputable def gaussianLaw {d : ℕ} (a : Vec d)
    (S : Mat d) (_hS : S.PosSemidef) : ProbabilityMeasure (Vec d) := by
  let mu := multivariateGaussian (HilbertVec.ofVec a) S
  have hf : Continuous (HilbertVec.toVec : HilbertVec d → Vec d) :=
    PiLp.continuous_ofLp _ _
  exact ⟨mu.map HilbertVec.toVec,
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance⟩

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/GaussianFitDistance.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory

/-- The infimum of the bounded-Lipschitz distance over Gaussian means and all
positive semidefinite covariances. -/
@[expose] noncomputable def gaussianFitDistance {d : ℕ}
    (mu : ProbabilityMeasure (Vec d)) : ℝ :=
  sInf {v : ℝ | ∃ (a : Vec d) (S : Mat d) (hS : S.PosSemidef),
    v = boundedLipschitzDist mu (gaussianLaw a S hS)}

end SpontaneousStochasticity

end

/-! ### `Statements/SpreadingAtFixedTime.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory
open scoped ENNReal NNReal

/-- Gaussian approximation, small-ball and two-particle separation estimates, and
matching annealed bounds, up to a logarithm, on the distance to the Gaussian laws
(Theorem 1.2). -/
theorem spreadingAtFixedTime (d : ℕ) (_hd : 2 ≤ d) :
    ∃ c0 Cd : ℝ, 0 < c0 ∧ 0 < Cd ∧
      ∀ (cstar : ℝ) (hcstar : 0 < cstar),
        ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (c C : ℝ), 0 < c ∧ 0 < C ∧
          ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
            (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
            let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
              ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
            ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
              (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
              ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
                (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
                ∀ (t : ℝ≥0) (ht : 0 < t),
                  let timeLaw := fun j : A => rescaledTimeLaw hg hcstar t ht (L j 0)
                  let normal2 := gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => 2))
                    (Matrix.PosSemidef.diagonal (fun _ => by norm_num))
                  let normal4 := gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => 4))
                    (Matrix.PosSemidef.diagonal (fun _ => by norm_num))
                  (∃ G : Set (ShellSequence d), ∃ hGA : G ⊆ A,
                    MeasurableSet G ∧
                    ENNReal.ofReal
                      (1 - Real.exp (-(Real.rpow gamma (-(1 : ℝ) / 2) *
                        Real.rpow (1 + |Real.log gamma|) (-8)))) ≤ P.toMeasure G ∧
                    ∀ j, ∀ hj : j ∈ G,
                      let sample : A := ⟨j, hGA hj⟩
                      let law := timeLaw sample
                      let paths := L sample 0
                      boundedLipschitzDist law normal2 ≤ C * Real.rpow gamma (1 / 4) ∧
                      (∀ r : ℝ, 0 < r → ∀ y : Vec d,
                        law.toMeasure {z | euclideanDist z y ≤ r} ≤ ENNReal.ofReal
                          (Cd * r ^ d + C *
                            Real.rpow gamma ((d : ℝ) / (4 * ((d : ℝ) + 1))))) ∧
                      boundedLipschitzDist (rescaledDifferenceLaw hg hcstar t ht paths) normal4
                        ≤ 2 * C * Real.rpow gamma (1 / 4) ∧
                      (3 / 4 : ℝ≥0∞) ≤ (paths.toMeasure.prod paths.toMeasure)
                        {w : ContinuousPath (Vec d) × ContinuousPath (Vec d) |
                          c0 * inviscidSpreadingLength hg hcstar t <
                            euclideanNorm (w.1 t - w.2 t)}) ∧
                  Measurable (fun j : A => gaussianFitDistance (timeLaw j)) ∧
                  c * Real.sqrt gamma ≤
                    ∫ j : A, gaussianFitDistance (timeLaw j)
                      ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)) ∧
                  ∫ j : A, gaussianFitDistance (timeLaw j)
                      ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)) ≤
                    C * Real.sqrt gamma * Real.rpow (1 + |Real.log gamma|) (9 / 2) := by
  sorry

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/AnnealedPathLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

attribute [-instance] TopologicalSpace.metrizableSpace_of_t3_secondCountable

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory

/-- Average the path law started at zero over the full-measure shell subtype. -/
@[expose] noncomputable def annealedPathLaw {d : ℕ}
    (P : ProbabilityMeasure (ShellSequence d)) {A : Set (ShellSequence d)}
    (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
    (L : A → Vec d → PathLaw d)
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)) :
    PathLaw d := by
  let mu := P.toMeasure.comap ((↑) : A → ShellSequence d)
  let f := fun j : A => (L j 0).toMeasure
  have hf : Measurable f := by
    let : ∀ j, IsProbabilityMeasure (f j) := fun j => (L j 0).2
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (BorelSpace.measurable_eq (α := ContinuousPath (Vec d))) isPiSystem_isOpen ?_
    intro U hU
    have hEval : @Measurable _ _ (borel (PathLaw d)) inferInstance
        (fun mu : PathLaw d => mu.toMeasure U) := by
      let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
      let : BorelSpace (PathLaw d) := ⟨rfl⟩
      apply LowerSemicontinuous.measurable
      apply lowerSemicontinuous_iff_le_liminf.mpr
      intro mu
      exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        (show Filter.Tendsto id (nhds mu) (nhds mu) from Filter.tendsto_id) hU
    exact hEval.comp (hL.comp (measurable_id.prodMk measurable_const))
  refine ⟨mu.bind f, ⟨?_⟩⟩
  rw [Measure.bind_apply MeasurableSet.univ hf.aemeasurable]
  simp only [f, measure_univ, lintegral_const, one_mul]
  change P.toMeasure.comap ((↑) : A → ShellSequence d) Set.univ = 1
  simpa only [(MeasurableEmbedding.subtype_coe hA).comap_apply, Set.image_univ,
    Subtype.range_coe] using hfull

end SpontaneousStochasticity

end

/-! ### `Statements/TailsAtFixedTime.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
open scoped ENNReal NNReal

/-- Two-sided annealed directional tails and the almost-sure quenched radial
upper bound (Theorem 1.3). -/
theorem tailsAtFixedTime (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L),
            let q := (2 - gamma) / (1 - gamma)
            ∃ hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L),
            let avg := annealedPathLaw P hL.2.1 hL.2.2.1 L hMeas
            (∀ t : ℝ≥0, 0 < t → ∀ e : Vec d, euclideanNorm e = 1 → ∀ r : ℝ, 1 ≤ r →
              let probability := avg.toMeasure
                {w : ContinuousPath (Vec d) |
                  r * inviscidSpreadingLength hg hcstar t < vecDot e (w t)}
              ENNReal.ofReal (Real.exp (-C * Real.rpow r q)) ≤ probability ∧
              probability ≤ ENNReal.ofReal (C * Real.exp (-c * Real.rpow r q))) ∧
            ∃ B : Set (ShellSequence d), ∃ hBA : B ⊆ A,
              MeasurableSet B ∧ P.toMeasure B = 1 ∧
              ∀ j, ∀ hj : j ∈ B,
                let sample : A := ⟨j, hBA hj⟩
                ∀ (x : Vec d) (t : ℝ≥0), 0 < t →
                  Filter.limsup (fun r : ℝ =>
                    (Real.rpow r (-q) : EReal) *
                      ENNReal.log ((L sample x).toMeasure {w : ContinuousPath (Vec d) |
                        r * inviscidSpreadingLength hg hcstar t < euclideanNorm (w t - x)}))
                    atTop ≤ ((-c) : EReal) := by
  sorry

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/ScalarGradient.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory

/-- A spatial L² gradient square-integrable in time on every positive finite horizon. -/
@[expose] def ScalarGradient (d : ℕ) : Type :=
  {grad : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)) //
    ∀ T : ℝ, 0 < T → MemLp grad 2 (volume.restrict (Set.Ioo 0 T))}

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/IsViscousScalar.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory TopologicalSpace
open scoped Distributions NNReal

/-- A weak solution of the viscous scalar equation with square-integrable spatial gradient. -/
@[expose] noncomputable def IsViscousScalar {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (flow : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v})
    (theta0 : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (theta : ℝ≥0 → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (grad : ScalarGradient d) : Prop :=
  Continuous theta ∧ theta 0 = theta0 ∧
  (∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
    HasWeakGradientOn Set.univ (⇑(theta t.toNNReal)) (fun x => WithLp.ofLp (grad.1 t x))) ∧
  ∀ (t : ℝ≥0) (phi : 𝓓((⊤ : Opens (Vec d)), ℝ)),
    (∫ x, theta t x * phi x) =
      (∫ x, theta0 x * phi x) -
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ x,
          vecDot (matVecMul (nu.1 • (1 : Mat d) - anchoredStream hgamma flow x)
            (WithLp.ofLp (grad.1 s x))) (fun i => fderiv ℝ (⇑phi) x (basisVec i))

end SpontaneousStochasticity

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

/-! ### `Statements/Defs/ScalarDissipation.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory
open scoped NNReal

/-- Twice viscosity times the time-integrated squared (L^2) gradient. -/
@[expose] noncomputable def scalarDissipation {d : ℕ}
    (nu : {v : ℝ // 0 < v}) (T : ℝ≥0)
    (grad : ScalarGradient d) : ℝ :=
  2 * nu.1 * (∫ t in (0 : ℝ)..(T : ℝ), ‖grad.1 t‖ ^ 2)

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/HasPathEnergyLoss.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory
open scoped NNReal

/-- The energy lost at time `T` by the whole-space path orbit of the datum. -/
@[expose] noncomputable def HasPathEnergyLoss {d : ℕ} (L : Vec d → PathLaw d)
    (T : ℝ≥0) (theta0 : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (loss : ℝ) : Prop :=
  ∃ orbit, IsL2PathOrbit L ⊤ theta0 orbit ∧ loss = ‖theta0‖ ^ 2 - ‖orbit T‖ ^ 2

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/HalfEnergyTime.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open scoped NNReal

/-- Observation time whose inviscid spreading length equals `A * ell`. -/
@[expose] noncomputable def halfEnergyTime (gamma cstar A ell : {r : ℝ // 0 < r}) : ℝ≥0 :=
  ⟨Real.sqrt (gamma.1 / cstar.1) * Real.rpow (A.1 * ell.1) (2 - gamma.1),
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (mul_nonneg A.2.le ell.2.le) _)⟩

end SpontaneousStochasticity

end

/-! ### `Statements/AnomalousDissipation.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
open scoped NNReal Topology

/-- Anomalous dissipation for both stream signs (Theorem 1.4). -/
theorem anomalousDissipation (d : ℕ) (_hd : 2 ≤ d) :
    ∃ a : {r : ℝ // 3 ≤ r}, ∀ (cstar : ℝ) (hcstar : 0 < cstar),
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hsmall : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
        ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hsmall j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      let L2 := Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))
      (∀ (flow rev : OmegaReg d gamma), rev.1 = ShellField.negateSequence flow.1 →
        ∀ (nu : {v : ℝ // 0 < v}) (theta0 : L2),
          (∃ theta grad, IsViscousScalar hsmall flow nu theta0 theta grad) ∧
          ∀ theta grad, IsViscousScalar hsmall flow nu theta0 theta grad →
            IsL2PathOrbit (viscous rev nu) ⊤ theta0 theta ∧
            ∀ T, scalarDissipation nu T grad = ‖theta0‖ ^ 2 - ‖theta T‖ ^ 2) ∧
      (∃ B : Set (ShellSequence d), ∃ hBA : B ⊆ A,
        SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ (flow rev : A),
          (flow.1 = j ∨ flow.1 = ShellField.negateSequence j) →
          rev.1 = ShellField.negateSequence flow.1 →
          ∀ theta0 : L2, theta0 ≠ 0 → ∀ T : ℝ≥0, 0 < T →
            ∃ thetaStar : ℝ≥0 → L2,
              IsL2PathOrbit (L rev) ⊤ theta0 thetaStar ∧
              let loss := ‖theta0‖ ^ 2 - ‖thetaStar T‖ ^ 2
              let variance := fun x : Vec d =>
                (∫ p : ContinuousPath (Vec d), (theta0 (p T)) ^ 2 ∂(L rev x).toMeasure) -
                (∫ p : ContinuousPath (Vec d), theta0 (p T) ∂(L rev x).toMeasure) ^ 2
              (∀ (thetaNu : {v : ℝ // 0 < v} → ℝ≥0 → L2)
                (gradNu : {v : ℝ // 0 < v} → ScalarGradient d),
                (∀ nu, IsViscousScalar hsmall ⟨flow.1, hAreg flow.2⟩ nu
                  theta0 (thetaNu nu) (gradNu nu)) →
                let rightZero : Filter {v : ℝ // 0 < v} :=
                  Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))
                Tendsto (fun nu => thetaNu nu T) rightZero (𝓝 (thetaStar T)) ∧
                Tendsto (fun nu => scalarDissipation nu T (gradNu nu)) rightZero (𝓝 loss)) ∧
              (∀ᵐ x ∂volume, Integrable (fun p : ContinuousPath (Vec d) => (theta0 (p T)) ^ 2)
                (L rev x).toMeasure) ∧
              Integrable variance volume ∧ loss = (∫ x, variance x) ∧ 0 < loss) ∧
      ∀ (ell : ℝ) (hell : 0 < ell) (nu : {v : ℝ // 0 < v}),
        nu.1 ≤ Real.rpow ell gamma →
        ∀ theta0 : L2,
          (∃ z : Vec d, ∀ᵐ x ∂volume, ell < ‖WithLp.toLp 2 (x - z)‖ → theta0 x = 0) →
          let T := halfEnergyTime ⟨gamma, hgamma.1⟩ ⟨cstar, hcstar⟩
            ⟨a.1, lt_of_lt_of_le (by norm_num) a.2⟩ ⟨ell, hell⟩
          ∃ (positiveLoss : OmegaReg d gamma → ℝ) (limitLoss : A → ℝ),
            (∀ j, HasPathEnergyLoss (viscous j nu) T theta0 (positiveLoss j)) ∧
            (∀ j, HasPathEnergyLoss (L j) T theta0 (limitLoss j)) ∧
            (∀ (flow rev : OmegaReg d gamma), rev.1 = ShellField.negateSequence flow.1 →
              ∀ theta grad, IsViscousScalar hsmall flow nu theta0 theta grad →
                scalarDissipation nu T grad = positiveLoss rev) ∧
            ∀ mu : Measure (ShellSequence d),
              (mu = P.toMeasure ∨ mu = P.toMeasure.map ShellField.negateSequence) →
              let muReg := mu.comap (Subtype.val : OmegaReg d gamma → ShellSequence d)
              let muA := mu.comap (Subtype.val : A → ShellSequence d)
              Integrable positiveLoss muReg ∧ Integrable limitLoss muA ∧
              (1 / 2 : ℝ) * ‖theta0‖ ^ 2 ≤ (∫ j, positiveLoss j ∂muReg) ∧
              (1 / 2 : ℝ) * ‖theta0‖ ^ 2 ≤ (∫ j, limitLoss j ∂muA) := by
  sorry

end SpontaneousStochasticity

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

/-! ### `Statements/Defs/Yaglom/OccupationIntegral.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- Discounted real occupation up to the first exit, with strict survival (a copy of
`Viscous.occupationIntegral`). -/
noncomputable def occupationIntegral {X : Type*} [TopologicalSpace X]
    (Q : Set X) (lam : ℝ) (F : X → ℝ) (w : ContinuousPath X) : ℝ :=
  ∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w},
    Real.exp (-lam * t) * F (w (Real.toNNReal t))

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/Yaglom/OccupationVariance.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The variance of the discounted whole-space occupation integral O_λ f under the path law started at x. -/
noncomputable def occupationVariance {d : ℕ} (L : Vec d → PathLaw d) (lam : PosReal)
    (f : WholeL2 d) (x : Vec d) : ℝ :=
  ProbabilityTheory.variance (occupationIntegral Set.univ lam.1 (⇑f)) (L x).toMeasure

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

/-! ### `Statements/Yaglom/YaglomGlobal.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- Yaglom's law for the damped stationary scalar (Theorem 1.5). -/
theorem yaglomGlobal (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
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
          ∀ lam : PosReal, ∀ f : WholeL2 d, f ≠ 0 →
          ∃ (u : WholeL2 d) (w : PosReal → H1Pair d) (Y : PosReal → PosReal → ℝ),
            HasPathGeneratorValue (L k) ⊤ u (lam.1 • u - f) ∧
            (∀ u' : WholeL2 d, HasPathGeneratorValue (L k) ⊤ u' (lam.1 • u' - f) → u' = u) ∧
            (∀ nu, IsWholeSpaceWeakResolvent hg ⟨k.1, hAreg k.2⟩ nu lam.1 f (w nu)) ∧
            (∀ nu r, IsFluxLimit (fun x => -anchoredStream hg ⟨k.1, hAreg k.2⟩ x) nu lam f r (Y nu r)) ∧
            let D := totalDissipation u (lam.1 • u - f)
            let V := occupationVariance (L k) lam f
            Integrable (fun x => f x * u x) ∧ Integrable (fun x => u x * (lam.1 • u - f) x) ∧
            (∀ᵐ x ∂volume,
              (∀ᵐ p : ContinuousPath (Vec d) ∂(L k x).toMeasure,
                IntegrableOn (fun t : ℝ => Real.exp (-lam.1 * t) * f (p t.toNNReal)) (Set.Ici 0)) ∧
              Integrable (occupationIntegral Set.univ lam.1 (⇑f)) (L k x).toMeasure ∧
              Integrable (fun p => (occupationIntegral Set.univ lam.1 (⇑f) p)^2)
                (L k x).toMeasure) ∧
            Integrable V ∧ D = scalarProduct (⇑f) (⇑u) - lam.1 * ‖u‖^2 ∧
            Tendsto (fun nu => nu.1 * ‖(w nu).2‖^2) rightZero (𝓝 D) ∧
            D = lam.1 * (∫ x, V x) ∧ 0 < D ∧
            (∃ Y0 : PosReal → ℝ, (∀ r, Tendsto (fun nu => Y nu r) rightZero (𝓝 (Y0 r))) ∧
              Tendsto (fun r => Y0 r / r.1) rightZero (𝓝 (-(4 / (d : ℝ)) * D))) ∧
            ∀ R : PosReal → PosReal, Tendsto R rightZero rightZero →
              Tendsto (fun nu => (R nu).1 / Real.sqrt nu.1) rightZero atTop →
              Tendsto (fun nu => Y nu (R nu) / (R nu).1) rightZero (𝓝 (-(4 / (d : ℝ)) * D)) := by
  sorry

end SpontaneousStochasticity.Yaglom

end

/-! ### `Statements/Defs/EffectiveDiffusivity.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 MeasureTheory

/-- The effective diffusivity of the stationary cutoff at level `m`. The ABK
model uses the same shell law at every positive viscosity. -/
@[expose] noncomputable def effectiveDiffusivity {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (nu : {v : ℝ // 0 < v}) : {s : ℝ // 0 < s} := by
  have hPrefix : ShellLawPrefix d gamma P := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h
  have hj1 : ShellLawJ1 d P := by
    obtain ⟨_, h, _, _, _, _⟩ := hP
    exact h
  have hj2 : ShellLawJ2 d P := by
    obtain ⟨_, _, h, _, _, _⟩ := hP
    exact h
  have hj3 : ShellLawJ3 d P := by
    obtain ⟨_, _, _, h, _, _⟩ := hP
    exact h
  have hj4 : ShellLawJ4 d P hPrefix.dimension hj1 hj2 := by
    obtain ⟨_, _, _, _, h, _⟩ := hP
    exact h
  exact Annealed.sigmaBar
    { nu := nu.1
      nu_pos := nu.2
      gamma := gamma
      P := P
      shellPrefix := hPrefix
      J1 := hj1
      J2 := hj2
      J3 := hj3
      J4 := hj4 } m

end SpontaneousStochasticity

end

/-! ### `Statements/InviscidEffectiveDiffusivity.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Filter MeasureTheory
open scoped Topology

/-- The positive inviscid limit of the effective diffusivity, its exact triadic
scaling, leading-order size, and algebraic convergence rate (Theorem 1.6). -/
theorem inviscidEffectiveDiffusivity (d : ℕ) (_hd : 2 ≤ d)
    (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (kappa1 C : ℝ),
      0 < kappa1 ∧
      ∀ (gamma : ℝ), 0 < gamma ∧ gamma ≤ gamma0.1 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          ∃ s0 : ℤ → ℝ,
            (∀ m : ℤ, 0 < s0 m ∧
              Tendsto (fun nu => (effectiveDiffusivity P hP m nu : ℝ))
                (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (s0 m)) ∧
              s0 m = Real.rpow 3 (gamma * (m : ℝ)) * s0 0) ∧
            |s0 0 - Real.sqrt (cstar / gamma)| ≤ C * Real.sqrt gamma * |Real.log gamma| * s0 0 ∧
            ∀ (m : ℤ) (nu : {v : ℝ // 0 < v}),
              nu.1 ≤ Real.sqrt (cstar / gamma) * Real.rpow 3 (gamma * (m : ℝ)) →
              |(effectiveDiffusivity P hP m nu : ℝ) - s0 m| ≤
                C * s0 m * Real.rpow (nu.1 / s0 m) kappa1 := by
  sorry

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

/-! ### `Statements/Defs/CurrentWithDivergence.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory TopologicalSpace
open scoped Distributions

/-- A square-integrable current paired with its negative distributional divergence. -/
@[expose] def CurrentWithDivergence {d : ℕ} (Q : Opens (Vec d)) : Type :=
  {p : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Q : Set (Vec d))) ×
      Lp ℝ 2 (volume.restrict (Q : Set (Vec d))) //
    ∀ phi : 𝓓(Q, ℝ),
      (∫ x in (Q : Set (Vec d)),
        ∑ i : Fin d, p.1 x i * fderiv ℝ (⇑phi) x (basisVec i)) =
      ∫ x in (Q : Set (Vec d)), p.2 x * phi x}

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/CurrentResidual.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization TopologicalSpace

/-- The residual `j - k̃ ∇v` appearing in the trial energy. -/
@[expose] noncomputable def currentResidual {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    {Q : Opens (Vec d)} (v : H1Function (Q : Set (Vec d)))
    (current : CurrentWithDivergence Q) (x : Vec d) : EuclideanSpace ℝ (Fin d) :=
  current.1.1 x - WithLp.toLp 2 (matVecMul (anchoredStream hgamma j x) (v.grad x))

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/DirichletTrial.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization TopologicalSpace

/-- A trial with zero trace on the potential and square-integrable current and divergence. -/
@[expose] def DirichletTrial {d : ℕ} (Q : Opens (Vec d)) : Type :=
  H10Function (Q : Set (Vec d)) × CurrentWithDivergence Q

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/CurrentRelaxation.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Filter Homogenization MeasureTheory TopologicalSpace
open scoped ENNReal Topology

/-- The relaxed product of the gradient and residual norms. The empty
infimum is infinity. -/
@[expose] noncomputable def currentRelaxation {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    {Q : Opens (Vec d)}
    (u w : Lp ℝ 2 (volume.restrict (Q : Set (Vec d)))) : ℝ≥0∞ :=
  let mu := volume.restrict (Q : Set (Vec d))
  sInf {a | ∃ trial : ℕ → DirichletTrial Q,
    Tendsto (fun n => eLpNorm (fun x => (trial n).1.toH1Function.toFun x - u x) 2 mu)
      atTop (𝓝 0) ∧
    Tendsto (fun n => (trial n).2.1.2) atTop (𝓝 w) ∧
    Tendsto (fun n => eLpNorm (currentResidual hgamma j (trial n).1.toH1Function (trial n).2) 2 mu) atTop (𝓝 0) ∧
    a = liminf (fun n =>
      eLpNorm (fun x => WithLp.toLp 2 ((trial n).1.toH1Function.grad x)) 2 mu *
        eLpNorm (currentResidual hgamma j (trial n).1.toH1Function (trial n).2) 2 mu) atTop}

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/IsEqualityCasePotential.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory TopologicalSpace
open scoped ENNReal

/-- The equality case `Φ_k(u,w) = ⟨u,w⟩`, comparing in extended
nonnegative reals only after requiring the pairing to be nonnegative. -/
@[expose] noncomputable def IsEqualityCasePotential {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    {Q : Opens (Vec d)}
    (u w : Lp ℝ 2 (volume.restrict (Q : Set (Vec d)))) : Prop :=
  let pairing := ∫ x in (Q : Set (Vec d)), u x * w x
  0 ≤ pairing ∧ currentRelaxation hgamma j u w = ENNReal.ofReal pairing

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/IsCurrentLimit.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Filter Homogenization MeasureTheory TopologicalSpace
open scoped Distributions Topology

/-- A trial sequence converges distributionally after extending its currents
by zero. A vector distribution is represented by its scalar components. -/
@[expose] noncomputable def IsCurrentLimit {d : ℕ} {Q : Opens (Vec d)}
    (trial : ℕ → DirichletTrial Q)
    (J : Fin d → 𝓓'((⊤ : Opens (Vec d)), ℝ)) : Prop :=
  ∀ (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ)),
    Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.1 x i * psi x)
      atTop (𝓝 (J i psi))

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/CurrentEnergy.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory TopologicalSpace
open scoped ENNReal

/-- Trial energy at viscosity `ν`, with Euclidean vector norms and
unnormalized Lebesgue measure. -/
@[expose] noncomputable def currentEnergy {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    {Q : Opens (Vec d)} (nu : {v : ℝ // 0 < v})
    (v : H1Function (Q : Set (Vec d))) (current : CurrentWithDivergence Q) : ℝ≥0∞ :=
  let mu := volume.restrict (Q : Set (Vec d))
  ENNReal.ofReal nu.1 *
    eLpNorm (fun x => WithLp.toLp 2 (v.grad x)) 2 mu ^ 2 +
  (ENNReal.ofReal nu.1)⁻¹ * eLpNorm (currentResidual hgamma j v current) 2 mu ^ 2

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/IsBoundedEnergyTrialSequence.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Filter Homogenization MeasureTheory TopologicalSpace
open scoped ENNReal Topology

/-- Positive viscosities tending to zero, bounded trial energy, and weak
convergence of potentials and sources to the displayed (L^2) pair. -/
@[expose] noncomputable def IsBoundedEnergyTrialSequence {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    {Q : Opens (Vec d)}
    (u w : Lp ℝ 2 (volume.restrict (Q : Set (Vec d))))
    (nu : ℕ → {v : ℝ // 0 < v}) (trial : ℕ → DirichletTrial Q) : Prop :=
  Tendsto (fun n => (nu n).1) atTop (𝓝 0) ∧
  (⨆ n, currentEnergy hgamma j (nu n) (trial n).1.toH1Function (trial n).2) < ⊤ ∧
  ∀ f : Lp ℝ 2 (volume.restrict (Q : Set (Vec d))),
    Tendsto (fun n => ∫ x in (Q : Set (Vec d)),
      (trial n).1.toH1Function.toFun x * f x) atTop
      (𝓝 (∫ x in (Q : Set (Vec d)), u x * f x)) ∧
    Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.2 x * f x) atTop
      (𝓝 (∫ x in (Q : Set (Vec d)), w x * f x))

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/StoppedPotentialProcess.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory
open scoped NNReal

/-- The discounted potential evaluated at the stopped path, plus the
discounted source occupation up to the same stopping time. -/
@[expose] noncomputable def stoppedPotentialProcess {d : ℕ}
    (Q : TopologicalSpace.Opens (Vec d)) (lam : ℝ) (u f : C(Vec d, ℝ))
    (t : ℝ≥0) (p : ContinuousPath (Vec d)) : ℝ :=
  let stopped := ContinuousPath.exitTimeTrunc Q t p
  Real.exp (-lam * (stopped : ℝ)) * u (p stopped) +
    ∫ s in (0 : ℝ)..(stopped : ℝ), Real.exp (-lam * s) * f (p s.toNNReal)

end SpontaneousStochasticity

end

/-! ### `Statements/PotentialCurrentPathLaw.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory
open ProbabilityTheory TopologicalSpace
open scoped Distributions ENNReal NNReal

/-- Potential, current and path law (Theorem 1.7). -/
theorem potentialCurrentPathLaw (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hsmall : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
        ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hsmall j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ B : Set (ShellSequence d), ∃ hBA : B ⊆ A,
        MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j, ∀ hj : j ∈ B,
          let k : A := ⟨j, hBA hj⟩
          let sample : OmegaReg d gamma := ⟨k.1, hAreg k.2⟩
          let IsTest := fun (M : ℕ+) (lam : ℝ) (f : 𝓓(triadicCube d M, ℝ))
            (u : Lp ℝ 2 (volume.restrict (triadicCube d M : Set (Vec d)))) =>
              let fL2 := (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp (⇑f)
              IsEqualityCasePotential hsmall sample u (fL2 - lam • u)
          let Represents := fun (M : ℕ+)
            (u : Lp ℝ 2 (volume.restrict (triadicCube d M : Set (Vec d))))
            (v : C(Vec d, ℝ)) =>
              (∀ x ∉ (triadicCube d M : Set (Vec d)), v x = 0) ∧
                ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), v x = u x
          (∀ M : ℕ+,
            let Q := triadicCube d M
            ∀ (u w : Lp ℝ 2 (volume.restrict (Q : Set (Vec d)))) nu trial,
              IsBoundedEnergyTrialSequence hsmall sample u w nu trial →
              ∃! J : Fin d → 𝓓'((⊤ : Opens (Vec d)), ℝ),
                ∀ (w' : Lp ℝ 2 (volume.restrict (Q : Set (Vec d)))) nu' trial',
                  IsBoundedEnergyTrialSequence hsmall sample u w' nu' trial' →
                  IsCurrentLimit trial' J ∧ ∀ phi : 𝓓(Q, ℝ),
                    (∑ i : Fin d, J i
                      (TestFunction.lineDerivCLM ℝ (basisVec i)
                        ⟨⇑phi, phi.contDiff, phi.hasCompactSupport, Set.subset_univ _⟩)) =
                    ∫ x in (Q : Set (Vec d)), w' x * phi x) ∧
          (∀ (M : ℕ+) (lam : ℝ), 0 < lam → ∀ f : 𝓓(triadicCube d M, ℝ),
            (∃! u, IsTest M lam f u) ∧
              ∀ u, IsTest M lam f u → ∃ v, Represents M u v) ∧
          (∀ (M : ℕ+) (u w : Lp ℝ 2 (volume.restrict (triadicCube d M : Set (Vec d)))),
            IsEqualityCasePotential hsmall sample u w ↔
              HasPathGeneratorValue (L k) (triadicCube d M) u (-w)) ∧
          ∀ x : Vec d,
            let Solves := fun law : PathLaw d =>
              law.toMeasure {p : ContinuousPath (Vec d) | p 0 = x} = 1 ∧
              ∀ (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
                ∀ (lam : ℝ), 0 < lam → ∀ (f : 𝓓(triadicCube d M, ℝ)) u v,
                  IsTest M lam f u → Represents M u v →
                  Martingale (stoppedPotentialProcess (triadicCube d M)
                    lam v ⟨⇑f, f.continuous⟩) ContinuousPath.canonicalFiltration law.toMeasure
            Solves (L k x) ∧ ∀ law, Solves law → law = L k x := by
  sorry

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/HasSobolevNormLE.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

attribute [-instance] Homogenization.instMeasurableSpaceVec

attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory TemperedDistribution
open scoped ENNReal

/-- The Bessel-potential norm bound for an (L^2) function in Euclidean
coordinates, including negative real orders. -/
@[expose] noncomputable def HasSobolevNormLE {d : ℕ} (s : ℝ)
    (f : Vec d → ℝ) (C : ℝ) : Prop :=
  let E := EuclideanSpace ℝ (Fin d)
  ∃ (u v : Lp ℂ 2 (volume : Measure E)),
    (∀ᵐ x ∂(volume : Measure E), u x = Complex.ofReal (f (WithLp.ofLp x))) ∧
    besselPotential E ℂ s (MeasureTheory.Lp.toTemperedDistribution u) =
      MeasureTheory.Lp.toTemperedDistribution v ∧
    ‖v‖ ≤ C

end SpontaneousStochasticity

end

/-! ### `Statements/Defs/MemLocalSobolev.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization TopologicalSpace
open scoped Distributions

/-- Local Bessel-potential membership, by multiplication with every smooth
cutoff compactly supported in the open set. -/
@[expose] noncomputable def MemLocalSobolev {d : ℕ}
    (s : ℝ) (U : Opens (Vec d)) (u : Vec d → ℝ) : Prop :=
  ∀ zeta : 𝓓(U, ℝ), ∃ C : ℝ, HasSobolevNormLE s (fun x => zeta x * u x) C

end SpontaneousStochasticity

end

/-! ### `Statements/GeneratorDomainRegularity.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory TopologicalSpace
open scoped Distributions

/-- Subcritical regularity and endpoint rigidity of the generator domain
(Theorem 1.8). -/
theorem generatorDomainRegularity (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hsmall : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
        ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hsmall j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ B : Set (ShellSequence d), ∃ _hBA : B ⊆ A,
        SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ k : A, (k.1 = j ∨ k.1 = ShellField.negateSequence j) →
          let critical := 1 - gamma / 2
          let IsDomain := fun G : Opens (Vec d) => G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M
          (∀ s : ℝ, s < critical → ∀ zeta : 𝓓((⊤ : Opens (Vec d)), ℝ),
            ∃ C : ℝ, 0 ≤ C ∧ ∀ G : Opens (Vec d), IsDomain G →
              tsupport (⇑zeta) ⊆ (G : Set (Vec d)) →
              ∀ (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))),
                HasPathGeneratorValue (L k) G u v →
                HasSobolevNormLE s (fun x => zeta x * u x) (C * (‖u‖ + ‖v‖))) ∧
          (∀ (M : ℕ+) (s : ℝ), s < critical →
            let G := triadicCube d M
            ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))),
              HasPathGeneratorValue (L k) G u v →
              HasSobolevNormLE s ((G : Set (Vec d)).indicator (⇑u)) (C * (‖u‖ + ‖v‖))) ∧
          ∀ G : Opens (Vec d), IsDomain G →
            ∀ (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))),
              HasPathGeneratorValue (L k) G u v →
              (∀ U : Opens (Vec d), U ≤ G → IsConnected (U : Set (Vec d)) →
                let IsConstant := ∃ a : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = a
                (MemLocalSobolev critical U (⇑u) ↔ IsConstant) ∧
                  (IsConstant → ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), v x = 0)) ∧
              (MemLocalSobolev critical G (⇑u) ↔ u = 0) ∧
              (MemLocalSobolev 1 G (⇑u) → u = 0) ∧
              ((∃ f : Vec d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f (G : Set (Vec d)) ∧
                ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), u x = f x) → u = 0) := by
  sorry

end SpontaneousStochasticity

end

/-! ### `Statements/ExistsUniqueViscousPathFamily.lean` -/

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization

/-- Existence and uniqueness of the positive-viscosity path family at every
regular sample. -/
theorem existsUniqueViscousPathFamily {d : ℕ} (_hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) :
    ∃! L : Vec d → PathLaw d, IsViscousPathFamily hgamma j nu L := by
  sorry

end SpontaneousStochasticity

end
