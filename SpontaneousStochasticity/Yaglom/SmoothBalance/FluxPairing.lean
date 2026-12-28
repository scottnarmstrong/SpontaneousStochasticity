module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.StreamVelocity
public import SpontaneousStochasticity.Yaglom.SmoothBalance.Pairing
import SpontaneousStochasticity.Yaglom.SmoothScalar.Variational
import SpontaneousStochasticity.Yaglom.SmoothScalar.Velocity
import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import SpontaneousStochasticity.Statements.Defs.Yaglom.IsSmoothResolvent
import SpontaneousStochasticity.Statements.Defs.Yaglom.StreamVelocity
import SpontaneousStochasticity.Yaglom.Translation.Fourier
import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Yaglom.Translation.L2
import SpontaneousStochasticity.Yaglom.Translation.Derivative
import SpontaneousStochasticity.Yaglom.Translation.Density
import Homogenization.CoarseGraining.ThetaEllipticity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import SpontaneousStochasticity.Energyform.WeakOperators
import Homogenization.Sobolev.H1.BasicLemmas
import SpontaneousStochasticity.Yaglom.SmoothScalar.Multiplier
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Continuity of the flux and the advection pairing as functions of the separation and H¹ data. -/

public section

namespace SpontaneousStochasticity.Yaglom

open Filter Homogenization MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

theorem balance_increment_congr {f g : Vec d → ℝ} (h : f =ᵐ[volume] g) (y : EVec d) :
    increment f y =ᵐ[volume] increment g y := by
  have hm := measurePreserving_add_right (volume : Measure (Vec d)) (WithLp.ofLp y)
  filter_upwards [h, hm.quasiMeasurePreserving.ae_eq_comp h] with x hx hxy
  change f (x + WithLp.ofLp y) - f x = g (x + WithLp.ofLp y) - g x
  rw [show f (x + WithLp.ofLp y) = g (x + WithLp.ofLp y) from hxy, hx]

private theorem balance_velocity_norm_bound (h : SmoothStream d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖(WithLp.toLp 2 (streamVelocity h x) : EVec d)‖ ≤ C := by
  obtain ⟨hs, hc, _⟩ := streamVelocity_smooth_compact_divergence_free h
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  obtain ⟨C, hC⟩ := (e.continuous.comp hs.continuous).bounded_above_of_compact_support
    (hc.comp_left (map_zero e))
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

private theorem balance_velocity_component_bound (h : SmoothStream d) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖streamVelocity h x i‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := balance_velocity_norm_bound h
  exact ⟨C, hC, fun x => (PiLp.norm_apply_le (WithLp.toLp 2 (streamVelocity h x)) i).trans (hb x)⟩

private def balance_velocity_mul (h : SmoothStream d) (i : Fin d) :
    WholeL2 d →L[ℝ] WholeL2 d := by
  let f := fun x : Vec d => streamVelocity h x i
  have hf : Continuous f :=
    (continuous_apply i).comp (streamVelocity_smooth_compact_divergence_free h).1.continuous
  let A (x : Vec d) : ℝ →ₗ[ℝ] ℝ := f x • LinearMap.id
  let C := (balance_velocity_component_bound h i).choose
  have hC := (balance_velocity_component_bound h i).choose_spec
  exact smoothScalar_multiplier A hC.1
    (fun u => hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (fun x z => by
      change ‖f x * z‖ ≤ C * ‖z‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC.2 x) (norm_nonneg _))

private theorem balance_velocity_mul_ae (h : SmoothStream d) (i : Fin d) (u : WholeL2 d) :
    (⇑(balance_velocity_mul h i u)) =ᵐ[volume] fun x => streamVelocity h x i * u x := by
  unfold balance_velocity_mul
  change _ =ᵐ[volume] fun x => (streamVelocity h x i • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (u x)
  simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
    smoothScalar_multiplier_ae _ _ _ _ u

/-- Advection by the prescribed compact smooth stream as an operator on gradient classes. -/
def balanceAdvection (h : SmoothStream d) :
    Lp (EVec d) 2 (volume.restrict (Set.univ : Set (Vec d))) →L[ℝ] WholeL2 d := by
  let v (x : Vec d) : EVec d := WithLp.toLp 2 (streamVelocity h x)
  let A (x : Vec d) : EVec d →ₗ[ℝ] ℝ := (innerSL ℝ (v x)).toLinearMap
  have hv : Continuous v :=
    (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous.comp
      (streamVelocity_smooth_compact_divergence_free h).1.continuous
  let C := (balance_velocity_norm_bound h).choose
  have hC := (balance_velocity_norm_bound h).choose_spec
  exact smoothScalar_multiplier A hC.1
    (fun u => (hv.aestronglyMeasurable.inner (Lp.aestronglyMeasurable u) : _))
    (fun x z => (norm_inner_le_norm (𝕜 := ℝ) (v x) z).trans
      (mul_le_mul_of_nonneg_right (hC.2 x) (norm_nonneg _)))

theorem balance_advection_ae (h : SmoothStream d) (w : H1Pair d) :
    (⇑(balanceAdvection h (balanceGrad w.2))) =ᵐ[volume]
      fun x => vecDot (streamVelocity h x) (WithLp.ofLp (w.2 x)) := by
  have he : (⇑(balanceAdvection h (balanceGrad w.2))) =ᵐ[volume]
      fun x => inner ℝ (WithLp.toLp 2 (streamVelocity h x) : EVec d) (balanceGrad w.2 x) := by
    unfold balanceAdvection
    change _ =ᵐ[volume] fun x =>
      (innerSL ℝ (WithLp.toLp 2 (streamVelocity h x) : EVec d)).toLinearMap (balanceGrad w.2 x)
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      smoothScalar_multiplier_ae _ _ _ _ (balanceGrad w.2)
  filter_upwards [he, balance_grad_ae w.2] with x hx hg
  rw [hx, hg, smoothScalar_inner_eq_vecDot]

theorem balance_flux_integrable (h : SmoothStream d) (u : WholeL2 d) (y : EVec d) :
    Integrable (fun x => (increment (⇑u) y x)^2 •
      (WithLp.toLp 2 (increment (streamVelocity h) y x) : EVec d)) := by
  obtain ⟨C, _, hC⟩ := balance_velocity_norm_bound h
  have he : (fun x : Vec d => (WithLp.toLp 2 (increment (streamVelocity h) y x) : EVec d)) =
      fun x => (WithLp.toLp 2 (streamVelocity h (x + WithLp.ofLp y)) : EVec d) -
          WithLp.toLp 2 (streamVelocity h x) := rfl
  have hv : Continuous (fun x : Vec d => (WithLp.toLp 2 (streamVelocity h x) : EVec d)) :=
    (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous.comp
      (streamVelocity_smooth_compact_divergence_free h).1.continuous
  have hi : Integrable (fun x => (increment (⇑u) y x)^2) := by
    have h := (balance_inner_ae (balance_increment_ae u y) (balance_increment_ae u y)).1
    simpa only [pow_two] using h
  simp only [congrFun he]
  refine hi.smul_bdd (C + C) ((hv.comp (continuous_id.add continuous_const)).sub hv).aestronglyMeasurable ?_
  exact .of_forall fun x => (norm_sub_le _ _).trans (add_le_add (hC _) (hC _))

private def shifted_mul (h : SmoothStream d) (i : Fin d) (y : EVec d) (u : WholeL2 d) :
    WholeL2 d :=
  balanceTranslate y (balance_velocity_mul h i (balanceTranslate (-y) u)) -
    balance_velocity_mul h i u

private theorem shifted_mul_ae (h : SmoothStream d) (i : Fin d) (y : EVec d) (u : WholeL2 d) :
    (⇑(shifted_mul h i y u)) =ᵐ[volume] fun x => increment (streamVelocity h) y x i * u x := by
  have hm := measurePreserving_add_right (volume : Measure (Vec d)) (WithLp.ofLp y)
  have he : (⇑(shifted_mul h i y u)) =ᵐ[volume]
      fun x => balanceTranslate y (balance_velocity_mul h i (balanceTranslate (-y) u)) x -
        balance_velocity_mul h i u x := by
    simpa only [shifted_mul, Measure.restrict_univ, Filter.EventuallyEq, Pi.sub_apply] using
      Lp.coeFn_sub (balanceTranslate y (balance_velocity_mul h i (balanceTranslate (-y) u)))
        (balance_velocity_mul h i u)
  have hn := hm.quasiMeasurePreserving.ae_eq_comp (balance_translate_ae u (-y))
  have hs := hm.quasiMeasurePreserving.ae_eq_comp (balance_velocity_mul_ae h i (balanceTranslate (-y) u))
  filter_upwards [he, balance_translate_ae (balance_velocity_mul h i (balanceTranslate (-y) u)) y,
    hs, hn, balance_velocity_mul_ae h i u] with x hx ht hs hn hu
  rw [hx, ht, show balance_velocity_mul h i (balanceTranslate (-y) u) (x + WithLp.ofLp y) =
    streamVelocity h (x + WithLp.ofLp y) i * balanceTranslate (-y) u (x + WithLp.ofLp y) from hs,
    show balanceTranslate (-y) u (x + WithLp.ofLp y) =
      u (x + WithLp.ofLp y + WithLp.ofLp (-y)) from hn, hu]
  change streamVelocity h (x + WithLp.ofLp y) i * u (x + WithLp.ofLp y + (-WithLp.ofLp y)) -
      streamVelocity h x i * u x = _
  rw [add_neg_cancel_right, increment, Pi.sub_apply, sub_mul]

private theorem balance_flux_component (h : SmoothStream d) (u : WholeL2 d) (y : EVec d)
    (i : Fin d) :
    (∫ x, (increment (⇑u) y x)^2 •
      (WithLp.toLp 2 (increment (streamVelocity h) y x) : EVec d)) i =
      inner ℝ (balanceIncrement u y) (shifted_mul h i y (balanceIncrement u y)) := by
  let P : EVec d →L[ℝ] ℝ := PiLp.proj 2 _ i
  change P (∫ x, (increment (⇑u) y x)^2 •
    (WithLp.toLp 2 (increment (streamVelocity h) y x) : EVec d)) = _
  rw [← P.integral_comp_comm (balance_flux_integrable h u y)]
  have he := (shifted_mul_ae h i y (balanceIncrement u y)).trans
    ((balance_increment_ae u y).mono fun x hx => congrArg (increment (streamVelocity h) y x i * ·) hx)
  rw [(balance_inner_ae (balance_increment_ae u y) he).2, scalarProduct]
  congr 1
  funext x
  rw [map_smul]
  change (increment (⇑u) y x)^2 * increment (streamVelocity h) y x i =
    increment (⇑u) y x * (increment (streamVelocity h) y x i * increment (⇑u) y x)
  ring

private theorem continuous_shifted_mul (h : SmoothStream d) (i : Fin d) :
    Continuous (fun p : EVec d × WholeL2 d => shifted_mul h i p.1 p.2) := by
  have hneg : Continuous (fun p : EVec d × WholeL2 d => balanceTranslate (-p.1) p.2) :=
    (balance_translate_continuous (d := d) (F := ℝ)).comp (continuous_fst.neg.prodMk continuous_snd)
  have hm : Continuous (fun p : EVec d × WholeL2 d =>
      balance_velocity_mul h i (balanceTranslate (-p.1) p.2)) :=
    (balance_velocity_mul h i).continuous.comp hneg
  exact ((balance_translate_continuous (d := d) (F := ℝ)).comp
    (continuous_fst.prodMk hm)).sub ((balance_velocity_mul h i).continuous.comp continuous_snd)

theorem balance_flux_continuous (h : SmoothStream d) :
    Continuous (fun p : EVec d × WholeL2 d => ∫ x, (increment (⇑p.2) p.1 x)^2 •
      (WithLp.toLp 2 (increment (streamVelocity h) p.1 x) : EVec d)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  refine Continuous.comp (f := fun p : EVec d × WholeL2 d =>
    e (∫ x, (increment (⇑p.2) p.1 x)^2 •
      (WithLp.toLp 2 (increment (streamVelocity h) p.1 x) : EVec d)))
    e.symm.continuous ?_
  apply continuous_pi
  intro i
  change Continuous (fun p : EVec d × WholeL2 d =>
    (∫ x, (increment (⇑p.2) p.1 x)^2 •
      (WithLp.toLp 2 (increment (streamVelocity h) p.1 x) : EVec d)) i)
  simp only [balance_flux_component]
  have hi := balance_increment_continuous (d := d) (F := ℝ)
  have hm : Continuous (fun p : EVec d × WholeL2 d =>
      shifted_mul h i p.1 (balanceIncrement p.2 p.1)) :=
    Continuous.comp (f := fun p : EVec d × WholeL2 d => (p.1, balanceIncrement p.2 p.1))
      (continuous_shifted_mul h i) (continuous_fst.prodMk hi)
  exact hi.inner hm

end

end SpontaneousStochasticity.Yaglom
