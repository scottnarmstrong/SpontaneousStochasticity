module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.BalanceRhs
public import Mathlib.MeasureTheory.Function.L2Space
import SpontaneousStochasticity.Yaglom.SmoothBalance.Radial
import SpontaneousStochasticity.Yaglom.Surface.Basic
import SpontaneousStochasticity.Yaglom.Surface.Flux

/-! Continuity of the source pairing and the three terms of the balance in the H¹ data. -/

public section

namespace SpontaneousStochasticity.Yaglom

open Filter MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ}

private theorem balance_continuous_integral {X A : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {F : X → A → ℝ} {M : X → ℝ} (hM : Continuous M)
    (hbound : ∀ x a, ‖F x a‖ ≤ M x) (hm : ∀ x, AEStronglyMeasurable (F x) μ)
    (hcont : ∀ a, Continuous (fun x => F x a)) :
    Continuous (fun x => ∫ a, F x a ∂μ) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply continuousAt_of_dominated (bound := fun _ => M x + 1)
  · exact .of_forall hm
  · filter_upwards [hM.continuousAt.eventually_lt (continuousAt_const (x := x))
      (lt_add_one (M x))] with z hz
    exact .of_forall fun a => (hbound z a).trans hz.le
  · exact integrable_const _
  · exact .of_forall fun a => (hcont a).continuousAt

private theorem balance_direction_finite (d : ℕ) : IsFiniteMeasure (directionMeasure d) := by
  by_cases hd : 1 ≤ d
  · let := directionMeasure_isProbabilityMeasure hd
    infer_instance
  · obtain rfl : d = 0 := by omega
    let : IsEmpty (UnitSphere 0) := ⟨fun e => by
      have he : e.1 = 0 := by
        apply WithLp.ofLp_injective
        funext i
        exact Fin.elim0 i
      have hn := balance_unitSphere_norm e
      rw [he, norm_zero] at hn
      exact zero_ne_one hn⟩
    infer_instance

private theorem balance_radial_joint (r : PosReal) :
    Continuous (fun p : H1Pair d × UnitSphere d => radialDensity p.1 r p.2) := by
  simp only [fun (p : H1Pair d × UnitSphere d) => (balance_radial_pairing p.1 r p.2).2]
  let X := H1Pair d × UnitSphere d
  let V := Lp (EVec d) 2 (volume.restrict (Set.univ : Set (Homogenization.Vec d)))
  have he : Continuous (fun p : X => p.2.1) :=
    (continuous_subtype_val : Continuous (Subtype.val : UnitSphere d → EVec d)).comp continuous_snd
  have hy : Continuous (fun p : X => r.1 • p.2.1) := he.const_smul r.1
  have hu : Continuous (fun p : X => p.1.1) :=
    (continuous_fst : Continuous (Prod.fst : H1Pair d → WholeL2 d)).comp continuous_fst
  have hgrad : Continuous (fun p : X => balanceGrad p.1.2) :=
    (balance_grad_continuous (d := d)).comp
      ((continuous_snd : Continuous (Prod.snd : H1Pair d → _)).comp continuous_fst)
  have ht : Continuous (fun p : X => balanceTranslate (r.1 • p.2.1) (balanceGrad p.1.2)) :=
    Continuous.comp (f := fun p : X => (r.1 • p.2.1, balanceGrad p.1.2))
      (balance_translate_continuous (d := d) (F := EVec d)) (hy.prodMk hgrad)
  have hI : Continuous (fun p : X => balanceIncrement p.1.1 (r.1 • p.2.1)) :=
    Continuous.comp (f := fun p : X => (r.1 • p.2.1, p.1.1))
      (balance_increment_continuous (d := d) (F := ℝ)) (hy.prodMk hu)
  have hD : Continuous (fun p : X =>
      balanceDirection p.2.1 (balanceTranslate (r.1 • p.2.1) (balanceGrad p.1.2))) :=
    Continuous.comp (f := fun p : X =>
      ((p.2.1, balanceTranslate (r.1 • p.2.1) (balanceGrad p.1.2)) : EVec d × V))
      (balance_direction_continuous (d := d)) (he.prodMk ht)
  exact continuous_const.mul (hI.inner hD)

private theorem balance_continuous_radial (r : PosReal) :
    Continuous (fun w : H1Pair d => sphereMean (radialDensity w r)) := by
  let := balance_direction_finite d
  have hM : Continuous (fun w : H1Pair d => 4 * ‖w.1‖ * ‖w.2‖) := by fun_prop
  exact balance_continuous_integral hM (fun w e => balance_radialDensity_norm_le w r e)
    (fun w => (Continuous.comp (f := fun e : UnitSphere d => (w, e))
      (balance_radial_joint r) (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun e => Continuous.comp (f := fun w : H1Pair d => (w, e))
      (balance_radial_joint r) (continuous_id.prodMk continuous_const))

theorem balance_source_pairing (u f : WholeL2 d) (lam : PosReal) (y : EVec d) :
    Integrable (fun x => increment (⇑u) y x * increment (⇑(f - lam.1 • u)) y x) :=
  (balance_inner_ae (balance_increment_ae u y)
    (balance_increment_ae (f - lam.1 • u) y)).1

private theorem balance_source_eq_inner (u f : WholeL2 d) (lam : PosReal) (y : EVec d) :
    sourceDensity u f lam y =
      inner ℝ (balanceIncrement u y) (balanceIncrement (f - lam.1 • u) y) :=
  (balance_inner_ae (balance_increment_ae u y)
    (balance_increment_ae (f - lam.1 • u) y)).2.symm

theorem balance_source_continuous (f : WholeL2 d) (lam : PosReal) :
    Continuous (fun p : WholeL2 d × EVec d => sourceDensity p.1 f lam p.2) := by
  simp only [balance_source_eq_inner]
  let X := WholeL2 d × EVec d
  have hI : Continuous (fun p : X => balanceIncrement p.1 p.2) :=
    Continuous.comp (f := fun p : X => (p.2, p.1))
      (balance_increment_continuous (d := d) (F := ℝ)) (continuous_snd.prodMk continuous_fst)
  have hv : Continuous (fun p : X => f - lam.1 • p.1) :=
    continuous_const.sub ((continuous_fst : Continuous (Prod.fst : X → WholeL2 d)).const_smul lam.1)
  have hJ : Continuous (fun p : X => balanceIncrement (f - lam.1 • p.1) p.2) :=
    Continuous.comp (f := fun p : X => (p.2, f - lam.1 • p.1))
      (balance_increment_continuous (d := d) (F := ℝ)) (continuous_snd.prodMk hv)
  exact hI.inner hJ

private theorem balance_continuous_source (f : WholeL2 d) (lam r : PosReal) :
    Continuous (fun u : WholeL2 d => ballMean r (sourceDensity u f lam)) := by
  let μ : Measure (EVec d) := volume.restrict (Metric.ball 0 r.1)
  let : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hbound (u : WholeL2 d) (y : EVec d) :
      ‖sourceDensity u f lam y‖ ≤ (2 * ‖u‖) * (2 * ‖f - lam.1 • u‖) := by
    rw [balance_source_eq_inner]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (balance_increment_norm_le _ _)
      (balance_increment_norm_le _ _) (norm_nonneg _) (by positivity))
  have hv : Continuous (fun u : WholeL2 d => f - lam.1 • u) :=
    continuous_const.sub ((continuous_id : Continuous (id : WholeL2 d → WholeL2 d)).const_smul lam.1)
  have hM : Continuous (fun u : WholeL2 d => (2 * ‖u‖) * (2 * ‖f - lam.1 • u‖)) :=
    (continuous_const.mul continuous_norm).mul (continuous_const.mul hv.norm)
  have hi : Continuous (fun u : WholeL2 d => ∫ y, sourceDensity u f lam y ∂μ) :=
    balance_continuous_integral hM hbound
      (fun u => (Continuous.comp (f := fun y : EVec d => (u, y))
        (balance_source_continuous f lam) (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun y => Continuous.comp (f := fun u : WholeL2 d => (u, y))
        (balance_source_continuous f lam) (continuous_id.prodMk continuous_const))
  exact continuous_const.mul hi

/-- All three normalized balance terms are continuous in the scalar and gradient classes. -/
theorem balanceRhs_continuous {d : ℕ} (nu lam : PosReal) (f : WholeL2 d) (r : PosReal) :
    Continuous (fun w : H1Pair d => balanceRhs nu lam f w r) :=
  ((continuous_const.mul (balance_continuous_radial r)).sub
    (continuous_const.mul (continuous_const.mul (continuous_snd.norm.pow 2)))).add
    (continuous_const.mul ((balance_continuous_source f lam r).comp continuous_fst))

end SpontaneousStochasticity.Yaglom
