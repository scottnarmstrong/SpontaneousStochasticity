module

public import SpontaneousStochasticity.Deductions.BoundedResolvent.Bounds
public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
public import SpontaneousStochasticity.Interfaces.Energyform
import SpontaneousStochasticity.Energyform.WeakOperators
import SpontaneousStochasticity.Deductions.BoundedResolvent.Depth
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Homogenization.Sobolev.H1.BasicLemmas

/-! # Maximum bounds for the inviscid graph and its viscous approximations -/

public section

namespace SpontaneousStochasticity.Deductions.BoundedResolvent

open Homogenization MeasureTheory Filter Set TopologicalSpace CurrentResults Yaglom Viscous
open Interfaces.Invariance Interfaces.Energyform Interfaces.Killedgraph Interfaces.Domain
open MarkovProcess MarkovProcess.Semigroup DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal NNReal Topology Distributions

variable {d : ℕ} {γ : ℝ}

/-- The whole-space semigroup acts on the bounded representative of a scalar
class, so its resolvent has the essential maximum bound. -/
theorem whole_resolvent_bound {L : Vec d → PathLaw d}
    (S : StronglyContinuousContractionSemigroup (WholeL2 d)) (hS : isWholeSpacePathSemigroup L S)
    (lam : PositiveShift) (f : WholeL2 d) (D : ℝ) (hD : 0 ≤ D)
    (hf : ∀ᵐ x ∂volume.restrict (Set.univ : Set (Vec d)), |f x| ≤ D) :
    ∀ᵐ x ∂volume.restrict (Set.univ : Set (Vec d)), |S.resolvent lam f x| ≤ (lam : ℝ)⁻¹ * D := by
  apply semigroup_resolvent_bound _ S lam f D hD
  let F (x : Vec d) := max (-D) (min D (f x))
  have hFm : Measurable F := measurable_const.max (measurable_const.min (Lp.stronglyMeasurable f).measurable)
  have hFb (x : Vec d) : |F x| ≤ D := abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith only [hD]) (min_le_left _ _)⟩
  have hF : F =ᵐ[volume] ⇑f := by
    have hf' : ∀ᵐ x ∂volume, |f x| ≤ D := by simpa only [Measure.restrict_univ] using hf
    filter_upwards [hf'] with x hx
    simp only [F, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]
  intro t
  apply ae_mono Measure.restrict_le_self
  filter_upwards [(hS f).2 F hFm hF t] with x hx
  rw [hx.2, ← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const (C := D) (μ := (L x).toMeasure)
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hFb (p t))
  simpa only [probReal_univ, mul_one] using hb

variable [NeZero d]

/-- The positive-discount killed solution satisfies the maximum-principle bound
in its L² class before the strong operator limit is taken. -/
theorem cube_viscous_bound (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ)
    (M : ℕ+) (lam ν : PosReal) (f : ScalarL2 (triadicCube d M : Set (Vec d)))
    (D : ℝ) (hD : 0 ≤ D) (hf : ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), |f x| ≤ D) :
    ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)),
      |toL2 (Resolvent.killedResolvent hg k 0 ((3 : ℝ) ^ M.val) ν.2 lam.2.le f) x| ≤ lam.1⁻¹ * D := by
  obtain ⟨z, hz, hweak⟩ := Resolvent.killedResolvent_exists_weak_lift hg k 0
    ((3 : ℝ) ^ M.val) ν.2 lam.2.le f
  have hb := Resolvent.killedWeak_abs_le (Resolvent.killed_openCube_domain 0 ((3 : ℝ) ^ M.val))
    ν.2 lam.2 (Eventually.of_forall (anchoredStream_skew hg k)) z hweak hD hf
  rw [← hz, toL2_ofH10Function]
  filter_upwards [z.toH1Function.coeFn_toScalarL2, hb] with x hx hy
  rwa [hx]

/-- The strong killed resolvent limit retains the maximum bound for every
positive discount. -/
theorem cube_graph_bound (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ)
    (M : ℕ+) (lam : PosReal) (R : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ]
      ScalarL2 (triadicCube d M : Set (Vec d)))
    (hR : Interfaces.Closed.isStrongKilledResolventLimit hg k 0 ((3 : ℝ) ^ M.val) lam R)
    (f : ScalarL2 (triadicCube d M : Set (Vec d))) (D : ℝ) (hD : 0 ≤ D)
    (hf : ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), |f x| ≤ D) :
    ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), |R f x| ≤ lam.1⁻¹ * D := by
  have hlim := (hR f).comp dyadic_tendsto
  exact (isClosed_ae_bound _ _).mem_of_tendsto hlim
    (Eventually.of_forall fun i => cube_viscous_bound hg k M lam (Cellprob.cellDyadicViscosity i) f D hD hf)

/-- The Dirichlet weak solution can be used as a competitor in the unique
unit approximation. -/
theorem cube_unit_bound (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ)
    (M : ℕ+) (ν : PosReal) (f : ScalarL2 (triadicCube d M : Set (Vec d)))
    (w : H1Function (triadicCube d M : Set (Vec d)))
    (huniq : ∀ z, UnitSolution (anchoredStream hg k) (triadicCube d M) f ν z →
      z.toScalarL2 = w.toScalarL2 ∧ z.gradToHilbertVectorL2 = w.gradToHilbertVectorL2)
    (D : ℝ) (hD : 0 ≤ D) (hf : ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), |f x| ≤ D) :
    ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), |w.toFun x| ≤ D := by
  obtain ⟨z, _, hweak⟩ := Resolvent.killedResolvent_exists_weak_lift hg k 0
    ((3 : ℝ) ^ M.val) ν.2 zero_le_one f
  have hb := Resolvent.killedWeak_abs_le (Resolvent.killed_openCube_domain 0 ((3 : ℝ) ^ M.val))
    ν.2 one_pos (Eventually.of_forall (anchoredStream_skew hg k)) z hweak hD hf
  change H10Function (triadicCube d M : Set (Vec d)) at z
  have hsol : UnitSolution (anchoredStream hg k) (triadicCube d M) f ν z.toH1Function := by
    refine ⟨fun _ => ⟨z, rfl⟩, ?_⟩
    intro φ
    let test := H10Function.ofContDiff (triadicCube d M).isOpen φ.contDiff φ.hasCompactSupport φ.tsupport_subset
    have ht := hweak.2 test
    simp only [one_mul] at ht
    change (∫ x in (triadicCube d M : Set (Vec d)), vecDot
      (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x) (z.toH1Function.grad x))
      (fun i => fderiv ℝ (⇑φ) x (basisVec i))) =
        ∫ x in (triadicCube d M : Set (Vec d)), (f x - z.toH1Function.toFun x) * φ x at ht
    rw [ht, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [z.toH1Function.coeFn_toScalarL2] with x hx
    rw [hx]; ring
  have he := (huniq _ hsol).1
  have hbs : ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), |z.toH1Function.toScalarL2 x| ≤ D := by
    filter_upwards [z.toH1Function.coeFn_toScalarL2, hb] with x hx hy
    have hy' : |z.toH1Function.toFun x| ≤ D := by simpa only [inv_one, one_mul] using hy
    rwa [hx]
  rw [he] at hbs
  filter_upwards [w.coeFn_toScalarL2, hbs] with x hx hy
  simpa only [hx] using hy

omit [NeZero d] in
/-- Every weak whole-space unit solution, expressed with its value and gradient
classes, has the essential maximum bound. -/
theorem whole_unit_bound (hI : dissInvarianceIiStmt) (hR : dissResolventStmt)
    (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ) (ν : PosReal)
    (f : WholeL2 d) (w : H1Function (Set.univ : Set (Vec d)))
    (hw : UnitSolution (anchoredStream hg k) ⊤ f ν w)
    (D : ℝ) (hD : 0 ≤ D) (hf : ∀ᵐ x ∂volume.restrict (Set.univ : Set (Vec d)), |f x| ≤ D) :
    ∀ᵐ x ∂volume.restrict (Set.univ : Set (Vec d)), |w.toFun x| ≤ D := by
  let p := (w.toScalarL2, Energyform.wholeGradientIso w.gradToHilbertVectorL2)
  have hgrad := (Energyform.wholeWeakGradient_iff_graph
    (w.toScalarL2, w.gradToHilbertVectorL2)).2 (h1_pair_mem_h1GraphClosedSubmodule w)
  have hae : (fun x => WithLp.ofLp (p.2 x)) =ᵐ[volume] w.grad := by
    have hw' := w.coeFn_gradToHilbertVectorL2
    change _ =ᵐ[volume.restrict (Set.univ : Set (Vec d))] _ at hw'
    rw [Measure.restrict_univ] at hw'
    exact ((Energyform.wholeGradientIso_ae w.gradToHilbertVectorL2).trans hw').mono
      (fun _ hx => congrArg WithLp.ofLp hx)
  have hweak : isWholeSpaceWeakResolvent hg k ν 1 f p := by
    refine ⟨hgrad, ?_⟩
    intro φ
    have h : (∫ x, (w.toScalarL2 x - f x) * φ x) =
        -(∫ x, vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x) (w.grad x))
          (fun i => fderiv ℝ (⇑φ) x (basisVec i))) := by
      simpa only [Opens.coe_top, setIntegral_univ] using hw.2 φ
    have hm (g : WholeL2 d) : MemLp (⇑g) 2 volume := by
      simpa only [Measure.restrict_univ] using (Lp.memLp g)
    have hphi := φ.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) φ.hasCompactSupport
    have hflux := integral_congr_ae (hae.mono fun x hx =>
      congrArg (fun grad => vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x) grad)
        (fun i => fderiv ℝ (⇑φ) x (basisVec i))) hx)
    have hleft := integral_sub ((hm w.toScalarL2).integrable_mul hphi) ((hm f).integrable_mul hphi)
    change (∫ x, w.toScalarL2 x * φ x - f x * φ x) =
      (∫ x, w.toScalarL2 x * φ x) - ∫ x, f x * φ x at hleft
    simp only [sub_mul, hleft] at h
    change 1 * (∫ x, w.toScalarL2 x * φ x) + (∫ x, vecDot
      (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x) (WithLp.ofLp (p.2 x)))
      (fun i => fderiv ℝ (⇑φ) x (basisVec i))) = _
    rw [one_mul, hflux]
    linarith only [h]
  obtain ⟨S, hS, _⟩ := (hI.2 d hd γ hg).1 k ν
  have hLap := (hR.2.1 d hd γ hg k ν 1 one_pos f p hweak S hS).2
  let one : PositiveShift := ⟨1, one_pos⟩
  have he : w.toScalarL2 = S.resolvent one f := by
    rw [S.resolvent_apply]
    exact hLap
  have hb := whole_resolvent_bound S hS one f D hD hf
  rw [← he] at hb
  filter_upwards [w.coeFn_toScalarL2, hb] with x hx hy
  simpa only [one, inv_one, one_mul, hx] using hy

end SpontaneousStochasticity.Deductions.BoundedResolvent
