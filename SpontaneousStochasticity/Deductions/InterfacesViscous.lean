module

public import SpontaneousStochasticity.Brown.Path
public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
public import SpontaneousStochasticity.Statements.Defs.Yaglom.Approximates

/-! # Smooth approximations and selection at positive viscosity -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set TopologicalSpace Yaglom
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ}

/-- The drift is the divergence of the columns of the stream. -/
def drift (h : SmoothStream d) (x : Vec d) : Vec d :=
  fun k => ∑ i, fderiv ℝ (fun y => (h.1 y) i k) x (basisVec i)

/-- The pathwise equation with additive noise of variance rate twice the viscosity. -/
def IsDiffusion (h : SmoothStream d) (ν : Ioi (0 : ℝ)) (L : Family d) : Prop :=
  ∃ X : ContinuousPath (Vec d) → ContinuousPath (Vec d), Measurable X ∧
    (∀ w t, X w t = w t + ∫ s in Ioc (0 : ℝ) t.val, drift h (X w s.toNNReal)) ∧
    ∀ x, (L x).toMeasure = (Brown.brownianPathLaw ν x).toMeasure.map X

/-- Smooth diffusions in Proposition 7.8, with joint measurability for fixed viscosity. -/
def smoothDiffusionsStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (Ω : Type) [MeasurableSpace Ω] (h : Ω → SmoothStream d),
    Measurable (Function.uncurry (fun j => drift (h j))) →
    ∀ ν : Ioi (0 : ℝ), ∃ L : Ω → Family d,
      @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) ∧
      ∀ j, markovFamily (L j) ∧ IsDiffusion (h j) ν (L j)

/-- The discounted generator applied to a smooth test. -/
def discountedSource (h : SmoothStream d) (ν a : ℝ) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  a * f x - ν * (∑ i, fderiv ℝ (fun y => fderiv ℝ f y (basisVec i)) x (basisVec i)) -
    fderiv ℝ f x (drift h x)

/-- Discounted Dynkin formula at deterministic times. The restart identity gives
the martingale and hence the bounded stopping formula used in Proposition 7.8. -/
def dynkinStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (h : SmoothStream d) (ν : Ioi (0 : ℝ)) (L : Family d),
    markovFamily L → IsDiffusion h ν L →
    ∀ (a : ℝ), 0 < a → ∀ (f : 𝓓((⊤ : Opens (Vec d)), ℝ)) (x : Vec d) (t : ℝ≥0),
    f x = ∫ w, (Real.exp (-a * t.val) * f (w t) +
      ∫ s in Ioc (0 : ℝ) t.val, Real.exp (-a * s) *
        discountedSource h ν a f (w s.toNNReal)) ∂(L x).toMeasure

/-- The smooth killed identity of Step 1, including ambient tests equal to one
on the entire cube. -/
def SmoothOccupations (h : SmoothStream d) (ν : Ioi (0 : ℝ)) (L : Family d) : Prop :=
  ∀ (z : Vec d) (r : ℝ), 0 < r → ∀ a : ℝ, 0 < a →
    ∀ f : 𝓓((⊤ : Opens (Vec d)), ℝ),
      let Q := openCube z r
      ∃ v, represents Q ν a h.1 f v ∧
        ∀ x ∈ closure Q, v x = ∫ w, Viscous.occupationIntegral Q a f w ∂(L x).toMeasure

/-- Identification by stopping on strictly interior cubes in Proposition 7.8. -/
def smoothKilledStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (h : SmoothStream d) (ν : Ioi (0 : ℝ)) (L : Family d),
    markovFamily L → IsDiffusion h ν L → SmoothOccupations h ν L

/-- The uniform growth bound used in all three applications of Lemma 7.7. -/
def Controlled (H : ℕ → SmoothStream d) (k : Vec d → Mat d) : Prop :=
  Approximates H k ∧ ∃ C : ℝ, 0 < C ∧
    ∀ n x, ‖(H n).1 x‖ ≤ C * Real.sqrt (1 + ‖x‖)

/-- Jointly measurable smooth drifts obtained by cutting off and mollifying. -/
def smoothApproximationStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32),
    ∃ H : ℕ → OmegaReg d γ → SmoothStream d,
      (∀ n, Measurable (Function.uncurry (fun j => drift (H n j)))) ∧
      ∀ j, Controlled (fun n => H n j) (anchoredStream hg j)

/-- All open cubes, with no countability restriction on their centers or radii. -/
def cubes (d : ℕ) : Set (Opens (Vec d)) :=
  {Q | ∃ z r, 0 < r ∧ (Q : Set (Vec d)) = openCube z r}

/-- Steps 2 and 3 of Proposition 7.8 for any sequence of viscosities with positive
limit. The exit and convergence assertions concern the same laws. -/
def smoothSelectionDataStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ)
    (H : ℕ → SmoothStream d), Controlled H (anchoredStream hg j) →
    ∀ (ν : Ioi (0 : ℝ)) (a : ℕ → Ioi (0 : ℝ)), Tendsto a atTop (𝓝 ν) →
    ∀ V : ℕ → Family d, (∀ n, markovFamily (V n) ∧ SmoothOccupations (H n) (a n) (V n)) →
    farField V ∧ ∃ U : Potentials d, selectionData (cubes d) V U ∧
      ∀ Q ∈ cubes d, ∀ b : ℝ, 0 < b → ∀ f : 𝓓(Q, ℝ),
        represents Q ν b (anchoredStream hg j) f (U Q b f)

/-- Properties of the family constructed by Proposition 7.8 before making
the canonical choice. Centered tests suffice for comparison. -/
def Constructed {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32)
    (V : OmegaReg d γ → Ioi (0 : ℝ) → Family d) : Prop :=
  (∀ ν, @Measurable _ _ inferInstance (borel (PathLaw d))
    (Function.uncurry (fun j => V j ν))) ∧
  ∀ j, Continuous (Function.uncurry (V j)) ∧ ∀ ν,
    IsViscousPathFamily hg j ν (V j ν) ∧
    (∃ K : SubMarkovKernelSemigroup (Vec d),
      IsStrongMarkovPathFamily (V j ν) K ∧ K.IsFellerKernelSemigroup) ∧
    ∀ L : Family d, markovFamily L →
      (∀ M : ℕ+, ∀ a : ℝ, 0 < a → ∀ f : 𝓓(triadicCube d M, ℝ),
        let Q := triadicCube d M
        ∃ v, represents Q ν a (anchoredStream hg j) (⇑f) v ∧
          EqOn v (occupation L Q a f) (Q : Set (Vec d))) →
      L = V j ν

/-- Simultaneous construction of the laws of Proposition 7.8 by smooth approximation. -/
def constructionStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32), ∃ V, Constructed (d := d) hg V

end

end SpontaneousStochasticity.Deductions
