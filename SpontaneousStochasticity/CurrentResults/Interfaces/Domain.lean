module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
public import SpontaneousStochasticity.CurrentResults.Interfaces.Operators
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsLocalDissipation
public import SpontaneousStochasticity.Statements.Defs.Yaglom.RightZero
public import SpontaneousStochasticity.Interfaces.Domain
public import SpontaneousStochasticity.Statements.Defs.Yaglom.EVec

/-! # Local estimates, the current and dissipation on the generator graph -/

@[expose] public section

namespace SpontaneousStochasticity.CurrentResults

open Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped SchwartzMap Distributions ENNReal Topology

noncomputable section

open Interfaces.Domain TemperedDistribution

variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}

/-- The weak unit resolvent equation, with zero trace precisely in the cube case. -/
def UnitSolution (K : Vec d → Mat d) (G : Opens (Vec d))
    (f : ScalarL2 (G : Set (Vec d))) (ν : PosReal) (w : H1Function (G : Set (Vec d))) : Prop :=
  ((∃ M : ℕ+, G = triadicCube d M) →
    ∃ z : H10Function (G : Set (Vec d)), z.toH1Function = w) ∧
  ∀ φ : 𝓓(G, ℝ),
    (∫ x in (G : Set (Vec d)), (w.toScalarL2 x - f x) * φ x) =
      -(∫ x in (G : Set (Vec d)),
        vecDot (matVecMul (ν.1 • (1 : Mat d) + K x) (w.grad x))
          (fun i => fderiv ℝ (⇑φ) x (basisVec i)))

/-- The convergence and uniqueness of the approximants in Lemma 10.9. -/
def UnitApproximation (K : Vec d → Mat d) (G : Opens (Vec d))
    (u v : ScalarL2 (G : Set (Vec d))) : Prop :=
  ∃ w : PosReal → H1Function (G : Set (Vec d)),
    Tendsto (fun ν => (w ν).toScalarL2) rightZero (𝓝 u) ∧
    ∀ ν, UnitSolution K G (u - v) ν (w ν) ∧ ‖(w ν).toScalarL2‖ ≤ ‖u - v‖ ∧
      2 * ν.1 * ‖(w ν).gradToHilbertVectorL2‖ ^ 2 ≤ ‖u - v‖ ^ 2 ∧
      ∀ z, UnitSolution K G (u - v) ν z →
        z.toScalarL2 = (w ν).toScalarL2 ∧ z.gradToHilbertVectorL2 = (w ν).gradToHilbertVectorL2

/-- Lemma 10.9(ii). A common pairing at every order and cutoff, the local
Sobolev distributions representing it, and the divergence equation. -/
def GraphCurrent (γ : ℝ) (K : Vec d → Mat d) (G : Opens (Vec d))
    (u v : ScalarL2 (G : Set (Vec d))) : Prop :=
  (∀ ψ : 𝓓(G, EVec d), ∃ a : ℝ,
    ∀ q : ℝ, γ / 2 < q → q < γ → ∀ ζ : 𝓓(G, ℝ),
      tsupport (⇑ψ) ⊆ interior {x | ζ x = 1} →
      domainFluxPairing q K (⇑u) (⇑ζ)
        (fun x i => Complex.ofReal (ψ (WithLp.ofLp x) i)) (Complex.ofReal a)) ∧
  (∀ η : 𝓓(G, ℝ), ∃! J : Fin d → 𝓢'(EVec d, ℂ),
    (∀ q : ℝ, γ / 2 < q → q < γ → isLocalizedDomainFlux q K (⇑u) η J) ∧
    ∀ s : ℝ, s < 1 - γ / 2 → ∀ i, MemSobolev (s - 1) 2 (J i)) ∧
  ∀ φ : 𝓓(G, ℝ),
    IntegrableOn (fun x => v x * φ x) (G : Set (Vec d)) ∧
    IsCurrentPair γ K u (tsupport (⇑φ)) (fun x i => fderiv ℝ (⇑φ) x (basisVec i))
      (-(∫ x in (G : Set (Vec d)), v x * φ x))

/-- Lemma 10.9(iv). Vanishing local dissipation forces the distributional
gradient to vanish on the given open subset. -/
def DissipationRigidity (γ : ℝ) (K : Vec d → Mat d) (G : Opens (Vec d))
    (u v : ScalarL2 (G : Set (Vec d))) : Prop :=
  ∀ U : Opens (Vec d), U ≤ G →
    (∀ χ : 𝓓(G, ℝ), tsupport (⇑χ) ⊆ (U : Set (Vec d)) → (∀ x, 0 ≤ χ x) →
      IsLocalDissipation γ K u v χ 0) →
    ∀ ψ : 𝓓(U, EVec d),
      let a := fun x => u x * ∑ i, fderiv ℝ (⇑ψ) x (basisVec i) i
      IntegrableOn a (U : Set (Vec d)) ∧ (∫ x in (U : Set (Vec d)), a x) = 0

/-- Graph assertions of Lemma 10.9 which precede the choice of a common sequence. -/
def GraphFacts (γ : ℝ) (K : Vec d → Mat d) (L : Vec d → PathLaw d) : Prop :=
  ∀ G : Opens (Vec d), isScalarGeneratorDomainSet G →
  ∀ u v, HasPathGeneratorValue L G u v →
    UnitApproximation K G u v ∧ GraphCurrent γ K G u v ∧ DissipationRigidity γ K G u v ∧
    ∀ χ : 𝓓(G, ℝ), ∃ D : ℝ, IsLocalDissipation γ K u v χ D ∧
      (∀ D', IsLocalDissipation γ K u v χ D' → D' = D) ∧ ((∀ x, 0 ≤ χ x) → 0 ≤ D)

/-- The extension bound of Lemma 10.9(i), uniform on each cube. -/
def CubeBounds (γ : ℝ) (L : Vec d → PathLaw d) : Prop :=
  ∀ s : ℝ, s < 1 - γ / 2 → ∀ M : ℕ+, ∃ C : ℝ, 0 ≤ C ∧
    ∀ u v, HasPathGeneratorValue L (triadicCube d M) u v →
      HasSobolevNormLE s ((triadicCube d M : Set (Vec d)).indicator (⇑u)) (C * ‖u - v‖)

/-- Convergence, cube regularity, current, positivity and rigidity in Lemma 10.9. -/
def graphFactsStmt : Prop :=
  OnSignedPaths fun _ _ γ hg k L _ => GraphFacts γ (anchoredStream hg k) L ∧ CubeBounds γ L

/-- Lemma 10.9(i). The two arbitrary pointwise upper bounds can be taken
to be the exact supremum norms, since the functions are smooth with compact support. -/
def CutoffBounds (γ : ℝ) (L : Vec d → PathLaw d) : Prop :=
  ∀ s : ℝ, s < 1 - γ / 2 →
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ G : Opens (Vec d), isScalarGeneratorDomainSet G →
      ∀ u v, HasPathGeneratorValue L G u v →
      ∀ ρ : ℝ, 1 ≤ ρ → ∀ ζ : 𝓓(G, ℝ),
        (∀ x ∈ tsupport (⇑ζ), ‖HilbertVec.ofVec x‖ < ρ) →
        ∀ A B : ℝ, (∀ x, |ζ x| ≤ A) →
          (∀ x, ‖HilbertVec.ofVec (fun i => fderiv ℝ (⇑ζ) x (basisVec i))‖ ≤ B) →
          HasSobolevNormLE s (fun x => ζ x * u x) (C * ρ ^ δ * (A + B) * ‖u - v‖)

/-- Uniform cutoff bounds of Lemma 10.9(i). -/
def cutoffBoundsStmt : Prop :=
  OnSignedPaths fun _ _ γ _ _ L _ => CutoffBounds γ L

/-- Lemma 10.9(iii). Any increasing sequence along which the indicated
factors stay bounded works simultaneously for the whole graph. On cubes the
full right limit holds. -/
def DefectLimits (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (L : Vec d → PathLaw d) : Prop :=
  let K := anchoredStream hg k
  let factors := dyadicBudget hg k (5 * γ / 4) 1
  let good := fun I : ℕ → ℕ => StrictMono I ∧ (⨆ n, factors (I n)) < ⊤
  (∃ I, good I) ∧
  ∀ I, good I →
    let ν := fun n => Cellprob.cellDyadicViscosity (I n)
    Tendsto ν atTop rightZero ∧
    ∀ G : Opens (Vec d), isScalarGeneratorDomainSet G →
    ∀ u v, HasPathGeneratorValue L G u v →
    ∀ w : PosReal → H1Function (G : Set (Vec d)), (∀ r, UnitSolution K G (u - v) r (w r)) →
    ∀ χ : 𝓓(G, ℝ), (∀ x, 0 ≤ χ x) →
      let e := fun (r : PosReal) x => χ x * r.1 * vecNormSq ((w r).grad x)
      let E := fun r => ∫ x in (G : Set (Vec d)), e r x
      (∀ r, IntegrableOn (e r) (G : Set (Vec d))) ∧
      ∃ D : ℝ, IsLocalDissipation γ K u v χ D ∧ 0 ≤ D ∧
        Tendsto (fun n => E (ν n)) atTop (𝓝 D) ∧
        ((∃ M : ℕ+, G = triadicCube d M) → Tendsto E rightZero (𝓝 D))

/-- Lemma 10.9. The unit resolvents, cutoff estimates, current and both
viscous dissipation limits hold on the same event, with local rigidity. -/
def localDissipationStmt : Prop :=
  OnSignedPaths fun _ _ γ hg k L _ =>
    (GraphFacts γ (anchoredStream hg k) L ∧ CubeBounds γ L) ∧ CutoffBounds γ L ∧ DefectLimits hg k L

end

end SpontaneousStochasticity.CurrentResults
