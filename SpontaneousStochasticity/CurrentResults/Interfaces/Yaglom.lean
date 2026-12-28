module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsWholeSpaceWeakResolvent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsFluxLimit
public import SpontaneousStochasticity.Statements.Defs.Yaglom.RightZero
public import SpontaneousStochasticity.Statements.Defs.Yaglom.BallMean
public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
public import SpontaneousStochasticity.Yaglom.SmoothBalance.Radial
public import SpontaneousStochasticity.Gauge.Cutoff

/-! # The translated-source balance and the angular law for arbitrary currents -/

@[expose] public section

namespace SpontaneousStochasticity.CurrentResults

open Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

noncomputable section

open TemperedDistribution
open scoped SchwartzMap

variable {d : ℕ}

/-- The molecular term pairs the unshifted directional gradient with the increment. -/
def molecularPair (w : H1Pair d) (r : PosReal) (e : UnitSphere d) : ℝ :=
  inner ℝ (balanceDirection e.1 (balanceGrad w.2)) (balanceIncrement w.1 (r.1 • e.1))

/-- The source is paired with the translated scalar. -/
def sourceCorrelation (lam : PosReal) (f : WholeL2 d) (w : H1Pair d) (y : EVec d) : ℝ :=
  inner ℝ (f - lam.1 • w.1) (balanceTranslate y w.1)

/-- The two integrable averages in Lemma 12.1. -/
def TranslatedBalance (ν lam : PosReal) (f : WholeL2 d) (w : H1Pair d)
    (r : PosReal) (Y : ℝ) : Prop :=
  Integrable (molecularPair w r) (directionMeasure d) ∧
  IntegrableOn (sourceCorrelation lam f w) (Metric.ball 0 r.1) ∧
  Y / r.1 = (4 * ν.1 / r.1) * sphereMean (molecularPair w r) -
    (4 / (d : ℝ)) * ballMean r (sourceCorrelation lam f w)

/-- Lemma 12.1. Approximation of the stream by arbitrary smooth compact
streams gives a common flux with the translated-source identity. The scalar
is transported by the velocity of k, so its resolvent uses the reversed sample. -/
def twoPointBalanceStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (lam ν : PosReal) (f : WholeL2 d) (k : OmegaReg d γ),
    (∀ h : SmoothStream d, ∃! w : H1Pair d, IsSmoothResolvent h ν lam f w) ∧
    (∀ h w, IsSmoothResolvent h ν lam f w → ∀ r : PosReal,
      (∀ e : UnitSphere d, Integrable (smoothFluxDensity h w.1 r e)) ∧
      Integrable (fun e : UnitSphere d => ∫ x, smoothFluxDensity h w.1 r e x) (directionMeasure d)) ∧
    ∃ (w : H1Pair d) (Y : PosReal → ℝ),
      IsWholeSpaceWeakResolvent hg (Gauge.negateOmegaReg k) ν lam.1 f w ∧
      (∀ h : ℕ → SmoothStream d, Approximates h (anchoredStream hg k) →
        ∃ v : ℕ → H1Pair d, (∀ n, IsSmoothResolvent (h n) ν lam f (v n)) ∧
          Tendsto v atTop (𝓝 w)) ∧
      (∀ r, IsFluxLimit (anchoredStream hg k) ν lam f r (Y r) ∧
        TranslatedBalance ν lam f w r (Y r)) ∧
      Tendsto (fun r : PosReal => Y r / r.1) rightZero (𝓝 0)

/-- Componentwise L² representatives of the Bessel potential of order s−1
of a real distributional current. The current itself need not be in L². -/
abbrev CurrentImage (d : ℕ) := Fin d → Lp ℂ 2 (volume : Measure (EVec d))

/-- The image characterizes the current in H^(s−1). -/
def RepresentsCurrent (s : ℝ) (J : Fin d → 𝓢'(EVec d, ℂ)) (a : CurrentImage d) : Prop :=
  ∀ i, besselPotential (EVec d) ℂ (s - 1) (J i) = Lp.toTemperedDistribution (a i) ∧
    ∀ᵐ x ∂volume, (a i x).im = 0

/-- Duality with an H^(1−s) vector test. Existence of every Bessel image
is part of the relation, including for nonsmooth tests. -/
def DualValue (s : ℝ) (a : CurrentImage d) (ψ : Vec d → Vec d) (z : ℝ) : Prop :=
  ∃ b B : CurrentImage d,
    (∀ i, (∀ᵐ x ∂volume, b i x = Complex.ofReal (ψ (WithLp.ofLp x) i)) ∧
      besselPotential (EVec d) ℂ (1 - s) (Lp.toTemperedDistribution (b i)) =
        Lp.toTemperedDistribution (B i)) ∧
    z = (∑ i, inner ℂ (a i) (B i)).re

/-- The distributional equation −div J = g on an open neighbourhood of the support. -/
def WindowSource (s : ℝ) (a : CurrentImage d) (g : WholeL2 d) (χ : Vec d → ℝ) : Prop :=
  ∃ U : Opens (Vec d), tsupport χ ⊆ (U : Set (Vec d)) ∧
    ∀ φ : 𝓓(U, ℝ), Integrable (fun x => g x * φ x) ∧
      DualValue s a (fun x i => fderiv ℝ (⇑φ) x (basisVec i)) (∫ x, g x * φ x)

/-- The separation field F and scalar B of Lemma 12.6, before taking divergence. -/
def AngularFields (s : ℝ) (a : CurrentImage d) (g W : WholeL2 d) (χ : Vec d → ℝ)
    (F : EVec d → EVec d) (B : EVec d → ℝ) : Prop :=
  ∀ y : EVec d,
    let V := fun x => W (x + WithLp.ofLp y)
    (∀ i, DualValue s a
      (fun x j => if j = i then χ x * (V x - W x) else 0) (F y i)) ∧
    Integrable (fun x => χ x * g x * V x) ∧
    ∃ z, DualValue s a (fun x i => V x * fderiv ℝ χ x (basisVec i)) z ∧
      B y = (∫ x, χ x * g x * V x) - z

/-- The two-point estimate of Lemma 12.6, uniform on norm balls. -/
def AngularEstimate (s C N : ℝ) (F : EVec d → EVec d) (B : EVec d → ℝ) : Prop :=
  ∀ y y', ‖F y - F y'‖ + |B y - B y'| ≤ C * ‖y - y'‖ ^ (2 * s - 1) * N

/-- Weak divergence and every spherical mean on the whole separation space. -/
def AngularIdentity (F : EVec d → EVec d) (B : EVec d → ℝ) : Prop :=
  (∀ φ : EVec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    Integrable (fun y => B y * φ y) ∧ Integrable (fun y => fderiv ℝ φ y (F y)) ∧
    (∫ y, B y * φ y) = -(∫ y, fderiv ℝ φ y (F y))) ∧
  ∀ r : PosReal,
    let f := fun e : UnitSphere d => inner ℝ (F (r.1 • e.1)) e.1
    Integrable f (directionMeasure d) ∧ IntegrableOn B (Metric.ball 0 r.1) ∧
    sphereMean f = (r.1 / (d : ℝ)) * ballMean r B

/-- Lemma 12.6. Both windows, the endpoint s = 1, all currents with the
stated local source, all separations and all positive radii are included. -/
def angularFluxStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, 1 / 2 < s → s ≤ 1 →
  ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → (HasCompactSupport χ ∨ χ = fun _ => 1) →
  ∀ A G : ℝ, 0 ≤ A → 0 ≤ G → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (J : Fin d → 𝓢'(EVec d, ℂ)) (a : CurrentImage d) (g : WholeL2 d),
    RepresentsCurrent s J a → Real.sqrt (∑ i, ‖a i‖ ^ 2) ≤ A → ‖g‖ ≤ G →
    WindowSource s a g χ →
  ∀ (W : WholeL2 d) (N : ℝ), HasSobolevNormLE s (⇑W) N →
    ∃ (F : EVec d → EVec d) (B : EVec d → ℝ),
      AngularFields s a g W χ F B ∧ AngularEstimate s C N F B ∧ AngularIdentity F B

end

end SpontaneousStochasticity.CurrentResults
