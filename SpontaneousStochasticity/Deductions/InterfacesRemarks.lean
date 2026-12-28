module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
public import SpontaneousStochasticity.Endpoint.Logarithmic
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.PathResults.Interfaces.Events
public import SpontaneousStochasticity.UniformRates.Interfaces.Rates
public import Algsuperdiff.Frozen.Assumptions.ShellLawJ2
public import Algsuperdiff.Section5.Support.VecGauge
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.ContinuousMap.Compact
public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
public import SpontaneousStochasticity.Interfaces.Current

/-! # Gaussian shell restrictions, sample paths and generator domains -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions

open Algsuperdiff.Frozen.Assumptions CurrentResults Filter Gaussian Homogenization
open Homogenization.Book.Ch02 MarkovProcess MeasureTheory PathResults ProbabilityTheory
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open Set TopologicalSpace Viscous Yaglom
open Interfaces.Domain Interfaces.Gridselect Interfaces.Lpselect Interfaces.Tight
open scoped SchwartzMap Distributions ENNReal NNReal Topology ZeroAtInfty Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ}

/-- The closed unit cube, in the maximum norm on coordinates. -/
abbrev ShellCube (d : ℕ) := Fin d → Icc (-(1 / 2) : ℝ) (1 / 2)

/-- The value and the first two derivatives of a shell on the closed unit cube,
in matrix entries and coordinate directions. -/
def shellJet (j : ShellField d) :
    C(ShellCube d, Fin d → Fin d → ℝ × (Fin d → ℝ) × (Fin d → Fin d → ℝ)) :=
  let point : ShellCube d → Vec d := fun x i => (x i).val
  ⟨fun x i l => (j.val.1 (point x) i l,
      fun k => j.val.2.1 (point x) (basisVec k) i l,
      fun k m => j.val.2.2 (point x) (basisVec k) (basisVec m) i l),
    by
      unfold point
      fun_prop⟩

/-- Lemma A.1. The restriction of each shell of amplitude a together with its first
two derivatives has a Gaussian law and an exponential square moment in the uniform norm.
At sufficiently small amplitudes the weighted cube norms have the prescribed tail. -/
def shellFerniqueStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ ψ : Vec d → ℝ, IsShellProfile d ψ →
    Measurable (shellJet (d := d)) ∧
    (∀ a : ℝ, let μ := (gaussianZeroShellLaw d a ψ).toMeasure
      IsGaussian (μ.map shellJet) ∧
        ∃ b : ℝ, 0 < b ∧ Integrable (fun j : ShellField d => Real.exp (b * ‖shellJet j‖ ^ 2)) μ) ∧
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∀ γ : ℝ, ShellLawJ2 d (gaussianShellLaw d γ a ψ)

/-- After Theorem 1.1. For each selected sample and start a single full path event
works for every finite horizon, every subcritical exponent and every sequence of
partitions with vanishing mesh. The squared increments sum to zero in the limit. -/
def pathsStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32)
    (c : ℝ) (k : ℕ → ℕ), c ∈ Ioc (0 : ℝ) 1 →
    (∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N)) →
    ∀ j : OmegaReg d γ, gridBounds hd hg c k j →
    ∀ L : Family d, isSelectedPathLaw hd hg j L → ∀ x : Vec d,
    ∀ᵐ w ∂(L x).toMeasure, ∀ T : ℝ≥0,
      (∀ α ∈ Ioo (0 : ℝ) (1 / (2 - γ)), ∃ H ≥ (0 : ℝ), ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
        vecNorm (w t - w s) ≤ H * ((t : ℝ) - (s : ℝ)) ^ α) ∧
      ∀ (n : ℕ → ℕ) (u : ℕ → ℕ → ℝ≥0),
        (∀ j, u j 0 = 0) → (∀ j, u j (n j) = T) →
        (∀ j i, i < n j → u j i ≤ u j (i + 1)) →
        ∀ mesh : ℕ → ℝ, (∀ j, 0 ≤ mesh j) →
          (∀ j i, i < n j → (u j (i + 1) : ℝ) - (u j i : ℝ) ≤ mesh j) →
          Tendsto mesh atTop (𝓝 0) →
          Tendsto (fun j => ∑ i ∈ Finset.range (n j),
            vecNorm (w (u j (i + 1)) - w (u j i)) ^ 2) atTop (𝓝 0)

/-- After Theorem 1.3. Almost surely every positive-time marginal, from every
starting point, is non-Gaussian, including the case of singular covariance. -/
def nonGaussianStmt : Prop :=
  OnSignedPaths fun d _ _ _ _ L _ => ∀ (x : Vec d) (t : ℝ≥0), 0 < t →
    ¬ IsGaussian ((L x).toMeasure.map fun w => w t)

/-- Every smooth compact localization has finite squared Fourier integral
with the critical weight divided by the square root of the logarithm. -/
def LocalEndpoint (γ : ℝ) (U : Opens (Vec d)) (u : Vec d → ℝ) : Prop :=
  ∀ ξ : 𝓓(U, ℝ), ∃ w : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume,
    (∀ᵐ x ∂volume, w x = Complex.ofReal (ξ (WithLp.ofLp x) * u (WithLp.ofLp x))) ∧
    Endpoint.MemLogarithmicEndpoint γ w

/-- A representative is Hölder of order α in a neighborhood of each point. -/
def LocalHolder (α : ℝ) (U : Opens (Vec d)) (u : Vec d → ℝ) : Prop :=
  ∃ f : Vec d → ℝ, (∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = f x) ∧
    ∀ x ∈ U, ∃ V ∈ 𝓝 x, V ⊆ (U : Set (Vec d)) ∧ ∃ C ≥ (0 : ℝ),
      ∀ y ∈ V, ∀ z ∈ V, |f y - f z| ≤ C * dist y z ^ α

/-- Before Theorem 1.8 and in Section 2. At the logarithmic endpoint the absolute
local commutators divided by one plus the scale index are summable. Above the
critical order their decay is geometric up to a square-root logarithm. -/
def commutatorRateStmt : Prop :=
  OnSignedPaths fun d _ γ hg k L _ =>
    let K := anchoredStream hg k
    ∀ G : Opens (Vec d), isScalarGeneratorDomainSet G →
    ∀ u v, HasPathGeneratorValue L G u v →
    ∀ U : Opens (Vec d), U ≤ G → ∀ χ : 𝓓(U, ℝ), (∀ x, 0 ≤ χ x) →
    ∀ η : 𝓓(G, ℝ), tsupport (⇑χ) ⊆ interior {x | η x = 1} →
    ∀ J, isLocalizedDomainFlux (3 * γ / 4) K (⇑u) η J →
      let a := domainCommutatorIntegral K (⇑u) (⇑χ) (⇑η) J
      (LocalEndpoint γ U (⇑u) → Summable (fun n => |a n| / (1 + (n : ℝ)))) ∧
      ∀ s ∈ Ioo (1 - γ / 2) (1 : ℝ), MemLocalSobolev s U (⇑u) →
        ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
          |a n| ≤ C * ((2 : ℝ) ^ n) ^ (-(γ + 2 * (s - 1))) * Real.sqrt (1 + (n : ℝ))

/-- After Theorem 1.8. On a connected open subset the logarithmic endpoint
is equivalent to constancy. Local Hölder regularity above the critical order
also forces constancy. At the endpoint on the full domain only zero remains. -/
def endpointStmt : Prop :=
  OnSignedPaths fun d _ γ _ _ L _ =>
    ∀ G : Opens (Vec d), isScalarGeneratorDomainSet G →
    ∀ u v, HasPathGeneratorValue L G u v →
      (LocalEndpoint γ G (⇑u) ↔ u = 0) ∧
      ∀ U : Opens (Vec d), U ≤ G → IsConnected (U : Set (Vec d)) →
        let constant := ∃ a : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = a
        (LocalEndpoint γ U (⇑u) ↔ constant) ∧
        (constant → ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), v x = 0) ∧
        ∀ α : ℝ, 1 - γ / 2 < α → LocalHolder α U (⇑u) → constant

/-- After Theorem 1.8. Almost surely the resolvent of every bounded square-integrable
load has a locally Hölder representative up to and including the cutoff exponent,
simultaneously for all positive discounts and all the generator domains. -/
def boundedResolventStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : 2 ≤ d) (c : ℝ) (hc : 0 < c),
    let C := UniformRates.regularityConstant d c hc
    ∃ g : Ioc (0 : ℝ) (1/32), C * Real.sqrt g.1 ≤ 1/4 ∧
    ∀ (γ : ℝ) (h : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ c P →
    let hg := And.intro h.1 (h.2.trans g.2.2)
    ∀ (A : Set (ShellSequence d)) (hA : A ⊆ OmegaReg d γ) (L : A → Vec d → PathLaw d),
    IsInviscidLimitFamily P (livePathLawFor hd hg) A hA L →
    ∃ B : Set (ShellSequence d), B ⊆ A ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
      ∀ j : A, j.1 ∈ B → ∀ G : Opens (Vec d), isScalarGeneratorDomainSet G →
      ∀ (lam : ℝ), 0 < lam → ∀ f : ScalarL2 (G : Set (Vec d)),
        MemLp (⇑f) ∞ (volume.restrict (G : Set (Vec d))) →
        ∀ u, HasPathGeneratorValue (L j) G u (lam • u - f) →
        ∀ α ∈ Ioc (0 : ℝ) (1 - C * Real.sqrt γ), LocalHolder α G (⇑u)

/-- After Theorem 1.8. For the whole-space Feller generator the ordinary and
logarithmic endpoints both characterize constancy on connected open sets.
On the whole space a domain function at either endpoint vanishes. -/
def fellerEndpointStmt : Prop :=
  OnSignedPaths fun d _ γ _ _ L _ =>
    ∀ u v : C₀(Vec d, ℝ),
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ∀ x : Vec d,
        |(t : ℝ)⁻¹ * ((∫ w, u (w t) ∂(L x).toMeasure) - u x) - v x| ≤ ε) →
      (LocalEndpoint γ ⊤ (⇑u) ↔ u = 0) ∧ (MemLocalSobolev (1 - γ / 2) ⊤ (⇑u) ↔ u = 0) ∧
      ∀ U : Opens (Vec d), IsConnected (U : Set (Vec d)) →
        let constant := ∃ a : ℝ, ∀ x ∈ U, u x = a
        (LocalEndpoint γ U (⇑u) ↔ constant) ∧
        (MemLocalSobolev (1 - γ / 2) U (⇑u) ↔ constant) ∧
        (constant → ∀ x ∈ U, v x = 0)

/-- In the introduction the energy minimized over positive viscosities equals twice
the product of the gradient and residual norms, even if either norm vanishes. -/
def energyInfimumStmt : Prop :=
  ∀ (d : ℕ) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32) (k : OmegaReg d γ) (M : ℕ+),
    let Q := triadicCube d M
    let μ := volume.restrict (Q : Set (Vec d))
    ∀ p : DirichletTrial Q, let v := p.1.toH1Function
    (⨅ ν : PosReal, currentEnergy hg k ν v p.2) =
      2 * eLpNorm (fun x => WithLp.toLp 2 (v.grad x)) 2 μ *
        eLpNorm (currentResidual hg k v p.2) 2 μ

/-- Adding a constant skew matrix to the stream gives a bijection of trials
preserving the potential, source and residual, hence every relaxation cost.
In the distributional limit the current gains the same matrix times the gradient
of the zero extension of the limiting potential. -/
def streamShiftStmt : Prop :=
  ∀ (d : ℕ) (M : ℕ+) (c : Mat d), matTranspose c = -c →
    let Q := triadicCube d M
    let μ := volume.restrict (Q : Set (Vec d))
    ∃ F : DirichletTrial Q ≃ DirichletTrial Q,
      (∀ p, (F p).1 = p.1 ∧ (F p).2.1.2 = p.2.1.2 ∧
        ∀ᵐ x ∂μ, (F p).2.1.1 x = p.2.1.1 x +
          WithLp.toLp 2 (matVecMul c (p.1.toH1Function.grad x))) ∧
      ∀ (p : ℕ → DirichletTrial Q) (u : ScalarL2 (Q : Set (Vec d))),
        (∀ f : ScalarL2 (Q : Set (Vec d)),
          Tendsto (fun n => ∫ x in (Q : Set (Vec d)), potential (p n) x * f x)
            atTop (𝓝 (∫ x in (Q : Set (Vec d)), u x * f x))) →
        ∀ (i : Fin d) (ψ : 𝓓((⊤ : Opens (Vec d)), ℝ)),
          Tendsto (fun n => ∫ x in (Q : Set (Vec d)),
            ((F (p n)).2.1.1 x i - (p n).2.1.1 x i) * ψ x) atTop
            (𝓝 (-(∫ x in (Q : Set (Vec d)), u x *
              ∑ l, c i l * fderiv ℝ (⇑ψ) x (basisVec l))))

/-- In Section 2 bounded-energy trials converge strongly after zero extension
in every Sobolev order strictly below the critical exponent. Their gradients converge
one order lower, where the stream products are Cauchy as well. The limiting current is their
Sobolev pairing at every admissible order. -/
def strongTrialsStmt : Prop :=
  OnSignedTrials fun d γ hg k M =>
    let Q := triadicCube d M
    ∀ u w ν (p : ℕ → DirichletTrial Q), IsBoundedEnergyTrialSequence hg k u w ν p →
      (∀ s : ℝ, s < 1 - γ / 2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        let e := extendedPotential (p n) - (Q : Set (Vec d)).indicator (⇑u)
        HasSobolevNormLE s e ε ∧ hasDomainGradientSobolevNormLE (s - 1) e ε ∧
        ∀ i : Fin d, ∀ᶠ m in atTop, HasSobolevNormLE (s - 1)
          ((Q : Set (Vec d)).indicator (fun x => matVecMul (anchoredStream hg k x)
            ((p n).1.toH1Function.grad x - (p m).1.toH1Function.grad x) i)) ε) ∧
      ∀ J, IsCurrentLimit p J → ∀ s ∈ Ioo (1 - γ) (1 - γ / 2),
        ∀ ψ : Fin d → 𝓓((⊤ : Opens (Vec d)), ℝ),
          hasDomainFluxPairing (1 - s) (anchoredStream hg k)
            ((Q : Set (Vec d)).indicator (⇑u)) (fun _ => 1)
            (fun x i => Complex.ofReal (ψ i (WithLp.ofLp x)))
            (Complex.ofReal (∑ i, J i (ψ i)))

end

end SpontaneousStochasticity.Deductions
