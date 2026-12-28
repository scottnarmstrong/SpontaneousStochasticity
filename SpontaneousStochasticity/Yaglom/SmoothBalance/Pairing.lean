module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.H1Pair
public import SpontaneousStochasticity.Statements.Defs.Yaglom.Increment
public import SpontaneousStochasticity.Statements.Defs.Yaglom.ScalarProduct
public import Mathlib.MeasureTheory.Function.L2Space
import SpontaneousStochasticity.Yaglom.Translation.Fourier
import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Yaglom.Translation.L2
import SpontaneousStochasticity.Yaglom.Translation.Derivative
import SpontaneousStochasticity.Yaglom.Translation.Density
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Measure

/-! L² representations of the scalar and vector increments used in the balance. -/

public section

namespace SpontaneousStochasticity.Yaglom

open Homogenization MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

theorem balance_translate_mp (y : EVec d) :
    MeasurePreserving (fun x : Vec d => x + WithLp.ofLp y)
      (volume.restrict (Set.univ : Set (Vec d))) (volume.restrict Set.univ) := by
  simpa only [Measure.restrict_univ] using
    measurePreserving_add_right (volume : Measure (Vec d)) (WithLp.ofLp y)

/-- Translation by a separation, as a linear isometry on whole-space L². -/
@[expose] def balanceTranslate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y : EVec d) : Lp F 2 (volume.restrict (Set.univ : Set (Vec d))) →ₗᵢ[ℝ]
      Lp F 2 (volume.restrict (Set.univ : Set (Vec d))) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (balance_translate_mp y)

theorem balance_translate_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Lp F 2 (volume.restrict (Set.univ : Set (Vec d)))) (y : EVec d) :
    (⇑(balanceTranslate y u)) =ᵐ[volume] fun x => u (x + WithLp.ofLp y) := by
  change (⇑(Lp.compMeasurePreserving _ (balance_translate_mp y) u)) =ᵐ[volume] _
  simpa only [Measure.restrict_univ, Filter.EventuallyEq, Function.comp_apply] using
    Lp.coeFn_compMeasurePreserving u (balance_translate_mp y)

theorem balance_translate_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun p : EVec d × Lp F 2 (volume.restrict (Set.univ : Set (Vec d))) =>
      balanceTranslate p.1 p.2) := by
  let g (y : EVec d) : C(Vec d, Vec d) := ⟨fun x => x + WithLp.ofLp y, by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : EVec d × Vec d => p.2 + WithLp.ofLp p.1)
    exact continuous_snd.add ((PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp continuous_fst)
  exact (continuous_snd : Continuous (Prod.snd :
    EVec d × Lp F 2 (volume.restrict (Set.univ : Set (Vec d))) → _)).compMeasurePreservingLp
    (hg.comp continuous_fst)
    (fun p => balance_translate_mp p.1) ENNReal.ofNat_ne_top

/-- The increment of a whole-space L² class. -/
@[expose] def balanceIncrement {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Lp F 2 (volume.restrict (Set.univ : Set (Vec d)))) (y : EVec d) :
    Lp F 2 (volume.restrict (Set.univ : Set (Vec d))) :=
  balanceTranslate y u - u

theorem balance_increment_ae (u : WholeL2 d) (y : EVec d) :
    (⇑(balanceIncrement u y)) =ᵐ[volume] increment (⇑u) y := by
  have h : (⇑(balanceIncrement u y)) =ᵐ[volume] fun x => balanceTranslate y u x - u x := by
    simpa only [balanceIncrement, Measure.restrict_univ, Filter.EventuallyEq, Pi.sub_apply] using
      Lp.coeFn_sub (balanceTranslate y u) u
  filter_upwards [h, balance_translate_ae u y] with x hx hy
  rw [hx, hy, increment]

theorem balance_increment_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun p : EVec d × Lp F 2 (volume.restrict (Set.univ : Set (Vec d))) =>
      balanceIncrement p.2 p.1) :=
  balance_translate_continuous.sub continuous_snd

theorem balance_increment_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Lp F 2 (volume.restrict (Set.univ : Set (Vec d)))) (y : EVec d) :
    ‖balanceIncrement u y‖ ≤ 2 * ‖u‖ := by
  calc
    ‖balanceIncrement u y‖ ≤ ‖balanceTranslate y u‖ + ‖u‖ := norm_sub_le _ _
    _ = _ := by rw [LinearIsometry.norm_map, two_mul]

theorem balance_inner_ae {u v : WholeL2 d} {a b : Vec d → ℝ}
    (hu : (⇑u) =ᵐ[volume] a) (hv : (⇑v) =ᵐ[volume] b) :
    Integrable (fun x => a x * b x) ∧ inner ℝ u v = scalarProduct a b := by
  have he : (fun x => inner ℝ (u x) (v x)) =ᵐ[volume] fun x => a x * b x := by
    filter_upwards [hu, hv] with x hx hy
    rw [hx, hy]
    exact real_inner_comm _ _ |>.trans (by rw [RCLike.inner_apply, conj_trivial])
  refine ⟨?_, ?_⟩
  · have hi := L2.integrable_inner (𝕜 := ℝ) u v
    have hi' : Integrable (fun x => inner ℝ (u x) (v x)) volume :=
      integrableOn_univ.mp hi
    exact hi'.congr he
  · rw [L2.inner_def, setIntegral_univ, scalarProduct]
    exact integral_congr_ae he

theorem balance_wholeVolume_id :
    MeasurePreserving (id : Vec d → Vec d) (volume.restrict Set.univ) volume := by
  exact ⟨measurable_id, by rw [Measure.map_id, Measure.restrict_univ]⟩

/-- The identity on gradient classes from Lebesgue measure to its whole-space restriction. -/
@[expose] def balanceGrad (v : Lp (EVec d) 2 (volume : Measure (Vec d))) :
    Lp (EVec d) 2 (volume.restrict (Set.univ : Set (Vec d))) :=
  Lp.compMeasurePreserving id balance_wholeVolume_id v

theorem balance_grad_ae (v : Lp (EVec d) 2 (volume : Measure (Vec d))) :
    (⇑(balanceGrad v)) =ᵐ[volume] ⇑v := by
  simpa only [balanceGrad, Measure.restrict_univ, Filter.EventuallyEq, Function.comp_id] using
    Lp.coeFn_compMeasurePreserving v balance_wholeVolume_id

theorem balance_grad_norm (v : Lp (EVec d) 2 (volume : Measure (Vec d))) :
    ‖balanceGrad v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving v balance_wholeVolume_id

theorem balance_grad_continuous :
    Continuous (balanceGrad (d := d)) :=
  (Lp.isometry_compMeasurePreserving (E := EVec d) (p := 2) balance_wholeVolume_id).continuous

end

end SpontaneousStochasticity.Yaglom
