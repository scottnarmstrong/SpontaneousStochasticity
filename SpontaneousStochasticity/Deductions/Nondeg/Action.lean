module

public import SpontaneousStochasticity.Riesz.RealCoordinates
public import Algsuperdiff.Probability.StationaryProjection
public import SpontaneousStochasticity.Riesz.MatrixMultiplier
import Algsuperdiff.Section3.Provider.Corrector.MollifiedDecorrelation

/-! # The unitary action on a stationary carrier and its real coordinates -/

public section

namespace SpontaneousStochasticity.Deductions.Nondeg

open MeasureTheory Homogenization TranslationSpectral Riesz EuclideanProjection Filter
  Algsuperdiff.Probability.Stationary
open scoped ENNReal Topology ComplexInnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [AddAction (Vec d) Ω] [MeasurableConstVAdd (Vec d) Ω] [VAddInvariantMeasure (Vec d) Ω μ]

abbrev Freq (d : ℕ) := EuclideanSpace ℝ (Fin d)

@[expose] def shift (x : Vec d) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (x +ᵥ ·) (measurePreserving_const_vadd x)

theorem shift_add (x y : Vec d) (f : Lp ℂ 2 μ) :
    shift (x + y) f = shift x (shift y f) := by
  let hx := measurePreserving_const_vadd (μ := μ) x
  let hy := measurePreserving_const_vadd (μ := μ) y
  let hz := measurePreserving_const_vadd (μ := μ) (x + y)
  refine Eq.trans (Lp.ext ?_) (Lp.compMeasurePreserving_comp_apply f hy hx)
  filter_upwards [Lp.coeFn_compMeasurePreserving f hz,
    Lp.coeFn_compMeasurePreserving f (hy.comp hx)] with ω h₁ h₂
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  simp [Function.comp_def, add_comm x y, add_vadd]

theorem shift_zero (f : Lp ℂ 2 μ) : shift (0 : Vec d) f = f := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving f (measurePreserving_const_vadd (0 : Vec d))).trans
    (ae_of_all _ fun ω => by simp)

/-- The unitary shifts in Euclidean frequency coordinates. -/
@[expose] def U (x : Freq d) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (shift x.ofLp) fun f =>
    ⟨shift (-x.ofLp) f, by rw [← shift_add, add_neg_cancel, shift_zero]⟩

theorem Uzero (f : Lp ℂ 2 μ) : U (0 : Freq d) f = f := shift_zero f

theorem Uadd (x y : Freq d) (f : Lp ℂ 2 μ) : U (x + y) f = U x (U y f) :=
  shift_add x.ofLp y.ofLp f

omit [AddAction (Vec d) Ω] [MeasurableConstVAdd (Vec d) Ω] [VAddInvariantMeasure (Vec d) Ω μ] in
theorem complexCoord (i : Fin d) (F : VectorL2 d μ) :
    Complex.ofRealCLM.compLpL 2 μ (vectorL2Coord i F) = rieszComplexCoordinate i F := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (vectorL2Coord i F),
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).coeFn_compLpL F,
    ae_rieszComplexCoordinate i F] with ω h₁ h₂ h₃
  exact h₁.trans ((congrArg Complex.ofRealCLM h₂).trans h₃.symm)

omit [AddAction (Vec d) Ω] [MeasurableConstVAdd (Vec d) Ω] [VAddInvariantMeasure (Vec d) Ω μ] in
theorem realCoord (v : Fin d → Lp ℂ 2 μ) (i : Fin d) :
    Complex.reCLM.compLpL 2 μ (v i) = vectorL2Coord i (rieszRealVector v) := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (v i), ae_rieszRealVector v,
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).coeFn_compLpL (rieszRealVector v)]
    with ω h₁ h₂ h₃
  exact h₁.trans (h₃.trans (congrArg (fun x : HilbertVec d => x i) h₂)).symm

theorem shift_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : Vec d)
    (L : E →L[ℝ] F) (f : Lp E 2 μ) :
    L.compLpL 2 μ (koopman x f) = koopman x (L.compLpL 2 μ f) := by
  let hx := measurePreserving_const_vadd (μ := μ) x
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (koopman x f), Lp.coeFn_compMeasurePreserving f hx,
    Lp.coeFn_compMeasurePreserving (L.compLpL 2 μ f) hx,
    hx.quasiMeasurePreserving.ae_eq_comp (L.coeFn_compLpL f)] with ω h₁ h₂ h₃ h₄
  exact h₁.trans ((congrArg L h₂).trans (h₃.trans h₄).symm)

/-- Strong continuity is expressed directly on L² so it also applies
to a measurable factor of a continuous action. -/
class ContinuousOrbits (d : ℕ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [AddAction (Vec d) Ω] [MeasurableConstVAdd (Vec d) Ω] [VAddInvariantMeasure (Vec d) Ω μ] : Prop where
  continuous : ∀ f : Lp ℂ 2 μ, Continuous fun x : Vec d => koopman x f

variable [ContinuousOrbits d μ]

theorem Ucont (f : Lp ℂ 2 μ) : Continuous fun x : Freq d => U x f :=
  (ContinuousOrbits.continuous (d := d) f).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous

/-- Each entry of the stationary projection symbol acts by the joint calculus. -/
@[expose] def entry (i j : Fin d) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  unitaryBoundedMultiplier U Uzero Uadd Ucont _
    (measurable_complexGradientSymbol_entry i j) (norm_complexGradientSymbol_entry_le i j)

end

end SpontaneousStochasticity.Deductions.Nondeg
