module

public import SpontaneousStochasticity.PathResults.Interfaces.Elliptic
public import SpontaneousStochasticity.Sharp.Spectrum.GaussianFourier

/-! # The Dirichlet heat comparison and the full Green operator on a cube -/

public section

namespace SpontaneousStochasticity.PathResults

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ}

abbrev Wave (d : ℕ) := Vec d → ℂ

/-- Smooth complex tests supported strictly inside the open cube. -/
@[expose] def smoothTest (Q : Set (Vec d)) (f : Wave d) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Q

/-- The ordinary spatial Laplacian applied to each real component. -/
@[expose] def lap (f : Wave d) : Wave d := fun x =>
  (euclideanCoordLaplacian (fun y => (f y).re) x : ℂ) +
    (euclideanCoordLaplacian (fun y => (f y).im) x : ℂ) * Complex.I

/-- Odd reflection in every face, continued with period twice the side length.
The reflected coordinate runs from the lower face to the upper face on even tiles. -/
@[expose] def oddExtension (z : Vec d) (r : ℝ) (f : Wave d) (x : Vec d) : ℂ :=
  let t := fun i => (x i - (z i - r/2)) / r
  let sign := fun i => (-1 : ℝ) ^ (⌊t i⌋ : ℤ)
  let y := fun i => z i + r * sign i * (Int.fract (t i) - 1/2)
  (↑(∏ i, sign i) : ℂ) * f y

/-- Heat with zero boundary values on the cube, including its initial value. -/
@[expose] def dirichletHeat (z : Vec d) (r a : ℝ) (f : Wave d) (s : ℝ) : Wave d :=
  fun x => ∫ y, oddExtension z r f (x + y) ∂Spectrum.heatLaw d (a*s).toNNReal

/-- The killed diffusion semigroup extended to complex tests. -/
@[expose] def killedAt (Q : Set (Vec d)) (L : Vec d → PathLaw d) (s : ℝ)
    (f : Wave d) (x : Vec d) : ℂ :=
  ∫ w in {w | ENNReal.ofReal s < ContinuousPath.exitTime Q w},
    f (w s.toNNReal) ∂(L x).toMeasure

/-- The complex Green equation is a pair of real variational equations. -/
@[expose] def greenValue (Q : Set (Vec d)) (ν : ℝ) (k : CoeffField d) (f v : Wave d) : Prop :=
  represents Q ν 0 k (fun x => (f x).re) (fun x => (v x).re) ∧
  represents Q ν 0 k (fun x => (f x).im) (fun x => (v x).im)

/-- The two continuous Dirichlet representatives determine their difference
for every essentially bounded load, independently of its null-set values. -/
@[expose] def greenDifference (Q : Set (Vec d)) (ν a : ℝ) (k : CoeffField d)
    (G : Wave d → Wave d) : Prop :=
  ∀ f, MemLp f ∞ (volume.restrict Q) →
    ∃ u v, greenValue Q ν k f u ∧ greenValue Q a 0 f v ∧ G f = u - v

/-- The full essential supremum operator norm on the cube, before proving finiteness. -/
@[expose] def greenNorm (Q : Set (Vec d)) (G : Wave d → Wave d) : ℝ≥0∞ :=
  ⨆ f : Wave d, ⨆ (_ : MemLp f ∞ (volume.restrict Q)),
    ⨆ (_ : eLpNorm f ∞ (volume.restrict Q) ≤ 1), eLpNorm (G f) ∞ (volume.restrict Q)

/-- The complex Green operators in Lemmas 9.1 and 9.2. The difference is
unique on bounded loads, linear there and bounded by its full operator norm
at every point of the cube. -/
@[expose] def greenOperatorStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (z : Vec d) (r ν a : ℝ), 0 < r → 0 < ν → 0 < a →
    let Q := openCube z r
    ∀ k : CoeffField d, ContinuousOn k (closure Q) →
      (∀ x ∈ Q, matTranspose (k x) = -k x) →
      (∃ G, greenDifference Q ν a k G) ∧
      ∀ G, greenDifference Q ν a k G →
        greenNorm Q G < ⊤ ∧
        ∀ f, MemLp f ∞ (volume.restrict Q) →
          Continuous (G f) ∧ (∀ x ∉ Q, G f x = 0) ∧
          (∀ x ∈ Q, ‖G f x‖ₑ ≤ greenNorm Q G * eLpNorm f ∞ (volume.restrict Q)) ∧
          (∀ H, greenDifference Q ν a k H → G f = H f) ∧
          ∀ g, MemLp g ∞ (volume.restrict Q) → ∀ c : ℂ, G (f + c • g) = G f + c • G g

/-- The heat identities used in the proof of Lemma 9.1, including the initial
time and the Green equation for the first two Laplacians. -/
@[expose] def dirichletHeatStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (z : Vec d) (r a : ℝ), 0 < r → 0 < a →
    let Q := openCube z r
    ∀ f : Wave d, smoothTest Q f →
      let H := dirichletHeat z r a f
      EqOn (H 0) f (closure Q) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ x : Vec d, Integrable (fun y => oddExtension z r f (x+y))
        (Spectrum.heatLaw d (a*s).toNNReal)) ∧
      (∀ s : ℝ, 0 ≤ s → ContDiff ℝ (⊤ : ℕ∞) (H s)) ∧
      ContinuousOn (fun p : ℝ × Vec d => fderiv ℝ (H p.1) p.2) (Ici 0 ×ˢ closure Q) ∧
      (∀ B : ℝ, 0 ≤ B → (∀ x ∈ Q, ‖fderiv ℝ f x‖ ≤ B) →
        ∀ s : ℝ, 0 ≤ s → ∀ x ∈ Q, ‖fderiv ℝ (H s) x‖ ≤ B) ∧
      ∀ k : ℕ,
        let D := fun s => lap^[k] (H s)
        ContinuousOn (Function.uncurry D) (Ici 0 ×ˢ closure Q) ∧
        ∀ s ∈ Ici (0 : ℝ),
          EqOn (D s) (dirichletHeat z r a (lap^[k] f) s) (closure Q) ∧
          (∀ x ∈ closure Q, x ∉ Q → D s x = 0) ∧
          (∀ x ∈ closure Q, ‖D s x‖ ≤ (eLpNorm (lap^[k] f) ∞ (volume.restrict Q)).toReal) ∧
          (∀ x ∈ closure Q, HasDerivWithinAt (fun t => D t x) ((a : ℂ) * lap (D s) x) (Ici 0) s) ∧
          greenValue Q a 0 (fun x => (a : ℂ) * lap (D s) x)
            (Q.indicator (fun x => -D s x))

/-- The sharp pointwise and supremum conclusions of Lemma 9.1. -/
@[expose] def comparisonAtTime (z : Vec d) (r a h : ℝ) (L : Vec d → PathLaw d)
    (G : Wave d → Wave d) (f : Wave d) : Prop :=
  let Q := openCube z r
  let P := killedAt Q L
  let F := dirichletHeat z r a f
  let D := P h f - F h
  let normQ := fun v : Wave d => (eLpNorm v ∞ (volume.restrict Q)).toReal
  (∀ x ∈ Q,
    let u := fun s => P s (G (lap (lap (F (h-s))))) x
    IntegrableOn u (Ioc 0 h) ∧
      D x = (a : ℂ) * P h (G (lap f)) x - (a : ℂ) * G (lap (F h)) x +
        (a : ℂ)^2 * ∫ s in Ioc 0 h, u s) ∧
  MemLp D ∞ (volume.restrict Q) ∧
  eLpNorm D ∞ (volume.restrict Q) ≤ greenNorm Q G *
    ENNReal.ofReal (2*a * normQ (lap f) + h*a^2 * normQ (lap (lap f)))

/-- First part of Lemma 9.1. The pointwise identity and norm bound hold for
every choice of the Green representatives. -/
@[expose] def pointwiseComparisonStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ)
    (ν : Ioi (0 : ℝ)) (z : Vec d) (r a : ℝ), 0 < r → 0 < a →
    let Q := openCube z r
    ∀ G, greenDifference Q ν a (anchoredStream hg j) G →
      ∀ h : ℝ, 0 < h → ∀ f, smoothTest Q f →
        comparisonAtTime z r a h (livePathLawFor hd hg j ν) G f

/-- The bilinear estimate in Lemma 9.1 uses no complex conjugation. -/
@[expose] def bilinearEstimate (z : Vec d) (r a h : ℝ) (L : Vec d → PathLaw d)
    (G R : Wave d → Wave d) (f g : Wave d) : Prop :=
  let Q := openCube z r
  let H := dirichletHeat z r a
  let D := killedAt Q L h f - H f h
  let B := fun s x => lap (H g s) x * G (lap (H f (h-s))) x
  let normQ := fun v : Wave d => (eLpNorm v ∞ (volume.restrict Q)).toReal
  IntegrableOn (fun x => g x * D x) Q ∧
  (∀ s ∈ Icc 0 h, IntegrableOn (B s) Q) ∧
  IntegrableOn (fun s => ∫ x in Q, B s x) (Ioc 0 h) ∧
    ‖(∫ x in Q, g x * D x) - (a : ℂ)^2 * ∫ s in Ioc 0 h, ∫ x in Q, B s x‖ ≤
      r^d * (greenNorm Q G).toReal * (greenNorm Q R).toReal *
        (2*a * normQ (lap g) + h*a^2 * normQ (lap (lap g))) *
        (a * normQ (lap f) + h*a^2 * normQ (lap (lap f)))

/-- Lemma 9.1. Exact identity and both estimates for the Dirichlet heat
semigroup and the killed diffusion, on every cube and at every positive time. -/
@[expose] def semigroupComparisonStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ)
    (ν : Ioi (0 : ℝ)) (z : Vec d) (r a : ℝ), 0 < r → 0 < a →
    let Q := openCube z r
    let L := livePathLawFor hd hg j ν
    let k := anchoredStream hg j
    ∃ G R, greenDifference Q ν a k G ∧ greenDifference Q ν a (-k) R ∧
      greenNorm Q G < ⊤ ∧ greenNorm Q R < ⊤ ∧
      ∀ h : ℝ, 0 < h → ∀ f, smoothTest Q f →
        comparisonAtTime z r a h L G f ∧
        ∀ g, smoothTest Q g → bilinearEstimate z r a h L G R f g

end

end SpontaneousStochasticity.PathResults
