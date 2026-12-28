module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.BallMean
public import SpontaneousStochasticity.Statements.Defs.Yaglom.HasWeakDivergence
public import SpontaneousStochasticity.Statements.Defs.Yaglom.NormalComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.OddNormalComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SphereMean
import SpontaneousStochasticity.Yaglom.Sphere.Divergence
import SpontaneousStochasticity.Yaglom.Sphere.Moment
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Normal flux on a separation ball

Transport the compactly supported tests and their integrals from the separation
subtype to the ambient space, then apply the Euclidean ball divergence theorem.
-/

public section

namespace SpontaneousStochasticity.Yaglom

open Filter Homogenization MeasureTheory
open scoped Distributions ENNReal Topology

private theorem extend_sepBall_apply {d : ℕ} {r0 : PosReal} {V : Type*} [Zero V]
    (f : SepBall d r0 → V) (x : SepBall d r0) :
    Function.extend Subtype.val f (fun _ => 0) x.1 = f x :=
  Subtype.val_injective.extend_apply f _ x

private theorem continuousOn_extend_sepBall {d : ℕ} {r0 : PosReal}
    {V : Type*} [Zero V] [TopologicalSpace V] {f : SepBall d r0 → V}
    (hf : Continuous f) :
    ContinuousOn (Function.extend Subtype.val f (fun _ => 0)) (SepBall d r0) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact hf.congr (fun x => (extend_sepBall_apply f x).symm)

private theorem weakDivergence_extend_sepBall {d : ℕ} {r0 : PosReal}
    {F : SepBall d r0 → EVec d} {g : SepBall d r0 → ℝ} (hdiv : HasWeakDivergence F g)
    (psi : EVec d → ℝ) (hpsi : ContDiff ℝ (⊤ : ℕ∞) psi) (hc : HasCompactSupport psi)
    (hs : tsupport psi ⊆ SepBall d r0) :
    (∫ y, Function.extend Subtype.val g (fun _ => 0) y * psi y) =
      -(∫ y, fderiv ℝ psi y (Function.extend Subtype.val F (fun _ => 0) y)) := by
  let test : 𝓓(separationOpen d r0, ℝ) := ⟨psi, hpsi, hc, hs⟩
  let a := fun y => Function.extend Subtype.val g (fun _ => 0) y * psi y
  let b := fun y => fderiv ℝ psi y (Function.extend Subtype.val F (fun _ => 0) y)
  have ha : ∫ y in SepBall d r0, a y = ∫ y, a y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)))
  have hb : ∫ y in SepBall d r0, b y = ∫ y, b y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      change fderiv ℝ psi y _ = 0
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hy (hs h)), zero_apply]
  change (∫ y, a y) = -(∫ y, b y)
  rw [← ha, ← hb, ← integral_subtype_comap Metric.isOpen_ball.measurableSet,
    ← integral_subtype_comap Metric.isOpen_ball.measurableSet]
  simp only [a, b, extend_sepBall_apply]
  exact (hdiv test).2.2

private theorem vecDot_eq_inner_eVec {d : ℕ} (u v : EVec d) :
    vecDot (WithLp.ofLp u) (WithLp.ofLp v) = inner ℝ u v := by
  simp only [vecDot, PiLp.inner_apply, Real.inner_apply]

private theorem radial_mem_sepBall {d : ℕ} {r r0 : PosReal} (hr : r.1 < r0.1)
    (e : UnitSphere d) : r.1 • e.1 ∈ SepBall d r0 := by
  rwa [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos r.2,
    Sphere.norm_direction e, mul_one]

private theorem neg_radial_mem_sepBall {d : ℕ} {r r0 : PosReal} (hr : r.1 < r0.1)
    (e : UnitSphere d) : -(r.1 • e.1) ∈ SepBall d r0 := by
  rw [Metric.mem_ball, dist_zero_right, norm_neg, ← dist_zero_right]
  exact radial_mem_sepBall hr e

private theorem normalComponent_eq_inner_extend {d : ℕ} {r r0 : PosReal} (hr : r.1 < r0.1)
    (F : SepBall d r0 → EVec d) :
    normalComponent hr F =
      fun e => inner ℝ (Function.extend Subtype.val F (fun _ => 0) (r.1 • e.1)) e.1 := by
  funext e
  rw [normalComponent, vecDot_eq_inner_eVec,
    ← extend_sepBall_apply F ⟨r.1 • e.1, radial_mem_sepBall hr e⟩]

private theorem oddNormalComponent_eq_inner_extend {d : ℕ} {r r0 : PosReal} (hr : r.1 < r0.1)
    (F : SepBall d r0 → EVec d) :
    oddNormalComponent hr F = fun e =>
      -2 * inner ℝ (Function.extend Subtype.val F (fun _ => 0) (r.1 • e.1) -
        Function.extend Subtype.val F (fun _ => 0) (-(r.1 • e.1))) e.1 := by
  funext e
  rw [oddNormalComponent, vecDot_eq_inner_eVec,
    ← extend_sepBall_apply F ⟨r.1 • e.1, radial_mem_sepBall hr e⟩,
    ← extend_sepBall_apply F ⟨-(r.1 • e.1), neg_radial_mem_sepBall hr e⟩]

private theorem integrable_directionMeasure_of_continuous {d : ℕ}
    {a : UnitSphere d → ℝ} (ha : Continuous a) : Integrable a (directionMeasure d) := by
  cases d with
  | zero => exact Integrable.of_isEmpty
  | succ d =>
    have : IsProbabilityMeasure (directionMeasure (d + 1)) :=
      Sphere.dirMeasure_isProbabilityMeasure (Nat.succ_pos d)
    exact ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace a)

/-- Continuous weak divergence on the separation ball controls the mean normal flux. -/
theorem sphereMean_normalComponent {d : ℕ} (hd : 1 ≤ d) {r r0 : PosReal} (hr : r.1 < r0.1)
    (F : SepBall d r0 → EVec d) (g : SepBall d r0 → ℝ)
    (hF : Continuous F) (hg : Continuous g) (hdiv : HasWeakDivergence F g) :
    let g₀ := Function.extend (Subtype.val : SepBall d r0 → EVec d) g (fun _ => 0)
    Integrable (normalComponent hr F) (directionMeasure d) ∧
    IntegrableOn g₀ (Metric.ball 0 r.1) ∧
    sphereMean (normalComponent hr F) = (r.1 / (d : ℝ)) * ballMean r g₀ := by
  dsimp only
  rw [normalComponent_eq_inner_extend hr F]
  exact Sphere.dirMeasure_ball_divergence hd _ _ (continuousOn_extend_sepBall hF)
    (continuousOn_extend_sepBall hg) (weakDivergence_extend_sepBall hdiv) r.2 hr

/-- Antipodal symmetry multiplies the mean normal flux by minus four in its odd form. -/
theorem sphereMean_oddNormalComponent {d : ℕ} {r r0 : PosReal} (hr : r.1 < r0.1)
    (F : SepBall d r0 → EVec d) (hF : Continuous F) :
    Integrable (normalComponent hr F) (directionMeasure d) ∧
    Integrable (oddNormalComponent hr F) (directionMeasure d) ∧
    sphereMean (oddNormalComponent hr F) = -4 * sphereMean (normalComponent hr F) := by
  rw [normalComponent_eq_inner_extend hr F, oddNormalComponent_eq_inner_extend hr F]
  let F₀ := Function.extend Subtype.val F (fun _ => 0)
  have hF₀ : ContinuousOn F₀ (SepBall d r0) := continuousOn_extend_sepBall hF
  have hplus : Continuous (fun e : UnitSphere d => F₀ (r.1 • e.1)) :=
    hF₀.comp_continuous (by fun_prop) (radial_mem_sepBall hr)
  have hminus : Continuous (fun e : UnitSphere d => F₀ (-(r.1 • e.1))) :=
    hF₀.comp_continuous (by fun_prop) (neg_radial_mem_sepBall hr)
  have hnormal := integrable_directionMeasure_of_continuous (hplus.inner continuous_subtype_val)
  have hodd := integrable_directionMeasure_of_continuous
    (((hplus.sub hminus).inner continuous_subtype_val).const_mul (-2))
  exact ⟨hnormal, hodd, Sphere.integral_odd_normal F₀ r.1 hnormal⟩

/-- Whole-space continuous weak divergence controls the mean normal flux at every positive radius. -/
theorem sphereMean_ballMean_of_weakDivergence {d : ℕ} (hd : 1 ≤ d) (r : PosReal)
    (F : EVec d → EVec d) (g : EVec d → ℝ) (hF : Continuous F) (hg : Continuous g)
    (hdiv : ∀ psi : EVec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) psi → HasCompactSupport psi →
      (∫ y, g y * psi y) = -(∫ y, fderiv ℝ psi y (F y))) :
    Integrable (fun e : UnitSphere d => inner ℝ (F (r.1 • e.1)) e.1) (directionMeasure d) ∧
    IntegrableOn g (Metric.ball 0 r.1) ∧
    sphereMean (fun e : UnitSphere d => inner ℝ (F (r.1 • e.1)) e.1) =
      (r.1 / (d : ℝ)) * ballMean r g :=
  Sphere.dirMeasure_ball_divergence hd (r0 := r.1 + 1) F g hF.continuousOn hg.continuousOn
    (fun psi hpsi hc _ => hdiv psi hpsi hc) r.2 (lt_add_of_pos_right _ zero_lt_one)

end SpontaneousStochasticity.Yaglom
