module

public import SpontaneousStochasticity.Deductions.Results.FixedTime
public import SpontaneousStochasticity.Deductions.Results.Diffusivity
public import SpontaneousStochasticity.Deductions.Results.Supplement
public import SpontaneousStochasticity.Deductions.Results.Remarks
public import SpontaneousStochasticity.Deductions.Results.Yaglom
public import SpontaneousStochasticity.Deductions.Results.CurrentRoot
public import SpontaneousStochasticity.Deductions.Results.Gaussian
public import SpontaneousStochasticity.Deductions.Angular.Main
public import SpontaneousStochasticity.Deductions.Mass.Main
public import SpontaneousStochasticity.Deductions.Spreading.Main
public import SpontaneousStochasticity.Deductions.Domain.Main
public import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
public import SpontaneousStochasticity.Model.OmegaReg.Invariance
import SpontaneousStochasticity.Model.OmegaReg.Properties
public import SpontaneousStochasticity.Deductions.Results.Stream

public import SpontaneousStochasticity.Deductions.Results.AdditionalRoots
public import Homogenization.Ambient.Euclidean
public import MarkovProcess.Feller.Semigroup
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Martingale.Basic
public import SpontaneousStochasticity.Statements.Defs.AnnealedPathLaw
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
public import SpontaneousStochasticity.Statements.Defs.GaussianFitDistance
public import SpontaneousStochasticity.Statements.Defs.HalfEnergyTime
public import SpontaneousStochasticity.Statements.Defs.HasPathEnergyLoss
public import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
public import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
public import SpontaneousStochasticity.Statements.Defs.IsBoundedEnergyTrialSequence
public import SpontaneousStochasticity.Statements.Defs.IsCurrentLimit
public import SpontaneousStochasticity.Statements.Defs.IsEqualityCasePotential
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.IsL2PathOrbit
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.IsViscousScalar
public import SpontaneousStochasticity.Statements.Defs.MemLocalSobolev
public import SpontaneousStochasticity.Statements.Defs.OmegaReg
public import SpontaneousStochasticity.Statements.Defs.RescaledDifferenceLaw
public import SpontaneousStochasticity.Statements.Defs.RescaledTimeLaw
public import SpontaneousStochasticity.Statements.Defs.ScalarDissipation
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.SignInvariant
public import SpontaneousStochasticity.Statements.Defs.StoppedPotentialProcess
public import SpontaneousStochasticity.Statements.Defs.TriadicCube

/-! # The main results of spontaneous stochasticity -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity.Deductions.Results

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
open ProbabilityTheory TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

/-- Theorem 1.1: quenched path selection and spontaneous stochasticity. The process at a positive
viscosity is given by its unique characterization. -/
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
                (L j x).toMeasure {w | ∃ s : ℝ≥0, 0 < s ∧ w s = y} = 0 :=
  Event.quenchedPathSelection viscousLaws centeredExit exitGrid gridTight occupationModulusI
    duality polarEvent sampleSelectionUniform d _hd cstar _hcstar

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
                    C * Real.sqrt gamma * Real.rpow (1 + |Real.log gamma|) (9 / 2) :=
  spreading d _hd

/-- Theorem 1.3: the two-sided annealed bounds for the tails in a direction, and the quenched upper
bound for almost every flow. -/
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
                    atTop ≤ ((-c) : EReal) :=
  tails d _hd cstar hcstar

/-- Theorem 1.4: anomalous dissipation, for both signs of the stream matrix. -/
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
              (1 / 2 : ℝ) * ‖theta0‖ ^ 2 ≤ (∫ j, limitLoss j ∂muA) :=
  Spreading.anomalousDissipation gaussianApproximation rigidity dissInvarianceIi dissipation
    autocorrelation viscousLaws d _hd

/-- Theorem 1.6: the effective diffusivities have a positive limit at zero viscosity, with exact
scaling, a bound for its size and a rate of convergence. -/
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
  obtain ⟨g, k, C, hk, h⟩ := effectiveLimitFromRates d _hd cstar _hcstar
  refine ⟨g, k, C, hk, fun γ hγ P hP => ?_⟩
  obtain ⟨s, hlim, hsize, hrate⟩ := h γ hγ P hP
  exact ⟨s, fun m => ⟨(hlim m).1.1, (hlim m).1.2, (hlim m).2⟩, hsize, hrate⟩

/-- Theorem 1.7: potential, current and path law. -/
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
            Solves (L k x) ∧ ∀ law, Solves law → law = L k x :=
  currentPathLaw d _hd cstar _hcstar

/-- Theorem 1.8: regularity of the domain of the generator, and rigidity at the endpoint. -/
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
                ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), u x = f x) → u = 0) :=
  Domain.generatorDomainRegularity localDissipation endpointCommutator d _hd cstar _hcstar

/-- Measurability, full probability and the sample symmetries of the regularity event. -/
theorem omegaReg_properties {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P) :
    MeasurableSet (OmegaReg d gamma) ∧ P.toMeasure (OmegaReg d gamma) = 1 ∧
    SignInvariant (OmegaReg d gamma) ∧
    (∀ (v : Vec d) (j : ShellSequence d),
      ShellField.translateSequence v j ∈ OmegaReg d gamma ↔ j ∈ OmegaReg d gamma) ∧
    ∀ (l : ℤ) (j : ShellSequence d),
      (fun n : ℤ => ShellField.triadicScale gamma (-l) (j (n + l))) ∈ OmegaReg d gamma ↔
        j ∈ OmegaReg d gamma :=
  Model.omegaReg_properties P hP

end SpontaneousStochasticity.Deductions.Results
