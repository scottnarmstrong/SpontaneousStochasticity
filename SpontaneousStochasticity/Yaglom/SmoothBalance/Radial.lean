module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.StructureFunction
public import SpontaneousStochasticity.Statements.Defs.Yaglom.RadialDensity
public import SpontaneousStochasticity.Yaglom.SmoothBalance.Pairing
public import Homogenization.Sobolev.WeakDerivatives
import SpontaneousStochasticity.Yaglom.Surface.Basic
import SpontaneousStochasticity.Yaglom.Surface.Flux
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
import SpontaneousStochasticity.Yaglom.SmoothScalar.Multiplier
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Differentiation of the averaged squared increment and the uniform radial bound. -/

public section

namespace SpontaneousStochasticity.Yaglom

open Filter Homogenization MeasureTheory
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- The directional component of an L² vector field, with its Euclidean normalization. -/
@[expose] def balanceDirection (z : EVec d)
    (v : Lp (EVec d) 2 (volume.restrict (Set.univ : Set (Vec d)))) : WholeL2 d :=
  (innerSL ℝ z).compLpL 2 _ v

theorem balance_direction_continuous :
    Continuous (fun p : EVec d × Lp (EVec d) 2 (volume.restrict (Set.univ : Set (Vec d))) =>
      balanceDirection p.1 p.2) :=
  (((innerSL ℝ : EVec d →L[ℝ] EVec d →L[ℝ] ℝ).compLpL₂ 2 _).continuous.comp
    continuous_fst).clm_apply continuous_snd

private theorem balance_direction_norm_le (z : EVec d)
    (v : Lp (EVec d) 2 (volume.restrict (Set.univ : Set (Vec d)))) :
    ‖balanceDirection z v‖ ≤ ‖z‖ * ‖v‖ := by
  calc
    _ ≤ ‖(innerSL ℝ z).compLpL 2 (volume.restrict (Set.univ : Set (Vec d)))‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.norm_compLpL_le _).trans_eq (innerSL_apply_norm ℝ z)) (norm_nonneg _)

theorem balance_direction_ae (z : EVec d)
    (v : Lp (EVec d) 2 (volume.restrict (Set.univ : Set (Vec d)))) :
    (⇑(balanceDirection z v)) =ᵐ[volume] fun x => inner ℝ z (v x) := by
  simpa only [balanceDirection, Measure.restrict_univ, Filter.EventuallyEq, innerSL_apply_apply] using
    (innerSL ℝ z).coeFn_compLpL v

private theorem balance_shifted_direction_ae (z y : EVec d) (w : H1Pair d) :
    (⇑(balanceDirection z (balanceTranslate y (balanceGrad w.2)))) =ᵐ[volume]
      fun x => vecDot (WithLp.ofLp z) (WithLp.ofLp (w.2 (x + WithLp.ofLp y))) := by
  have hm := (measurePreserving_add_right (volume : Measure (Vec d)) (WithLp.ofLp y))
  filter_upwards [balance_direction_ae z (balanceTranslate y (balanceGrad w.2)),
    balance_translate_ae (balanceGrad w.2) y,
    hm.quasiMeasurePreserving.ae_eq_comp (balance_grad_ae w.2)] with x h₁ h₂ h₃
  rw [h₁, h₂, show balanceGrad w.2 (x + WithLp.ofLp y) = w.2 (x + WithLp.ofLp y) from h₃,
    smoothScalar_inner_eq_vecDot]

theorem balance_radial_pairing (w : H1Pair d) (r : PosReal) (e : UnitSphere d) :
    Integrable (fun x => increment (⇑w.1) (r.1 • e.1) x *
      vecDot (WithLp.ofLp e.1) (WithLp.ofLp (w.2 (x + WithLp.ofLp (r.1 • e.1))))) ∧
    radialDensity w r e = 2 * inner ℝ (balanceIncrement w.1 (r.1 • e.1))
      (balanceDirection e.1 (balanceTranslate (r.1 • e.1) (balanceGrad w.2))) := by
  obtain ⟨hi, he⟩ := balance_inner_ae (balance_increment_ae w.1 (r.1 • e.1))
    (balance_shifted_direction_ae e.1 (r.1 • e.1) w)
  exact ⟨hi, congrArg (2 * ·) he.symm⟩

private theorem balance_structure_pairing (u : WholeL2 d) (y : EVec d) :
    Integrable (fun x => (increment (⇑u) y x)^2) ∧
      (∫ x, (increment (⇑u) y x)^2) = ‖balanceIncrement u y‖^2 := by
  have h := balance_inner_ae (balance_increment_ae u y) (balance_increment_ae u y)
  rw [real_inner_self_eq_norm_sq, scalarProduct] at h
  exact ⟨by simpa only [pow_two] using h.1, by simpa only [pow_two] using h.2.symm⟩

theorem balance_unitSphere_norm (e : UnitSphere d) : ‖e.1‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using e.2

private theorem balance_radial_norm_le (w : H1Pair d) (t : ℝ) (e : UnitSphere d) :
    ‖2 * inner ℝ (balanceIncrement w.1 (t • e.1))
      (balanceDirection e.1 (balanceTranslate (t • e.1) (balanceGrad w.2)))‖ ≤
      4 * ‖w.1‖ * ‖w.2‖ := by
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ ≤ 2 * (‖balanceIncrement w.1 (t • e.1)‖ *
        ‖balanceDirection e.1 (balanceTranslate (t • e.1) (balanceGrad w.2))‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
    _ ≤ 2 * ((2 * ‖w.1‖) * ‖w.2‖) := by
      gcongr
      · exact balance_increment_norm_le _ _
      · simpa only [balance_unitSphere_norm, LinearIsometry.norm_map, balance_grad_norm, one_mul]
          using balance_direction_norm_le e.1 (balanceTranslate (t • e.1) (balanceGrad w.2))
    _ = _ := by ring

theorem balance_radialDensity_norm_le (w : H1Pair d) (r : PosReal) (e : UnitSphere d) :
    ‖radialDensity w r e‖ ≤ 4 * ‖w.1‖ * ‖w.2‖ := by
  rw [(balance_radial_pairing w r e).2]
  exact balance_radial_norm_le w r.1 e

private def Q (w : H1Pair d) (t : ℝ) (e : UnitSphere d) :=
  ‖balanceIncrement w.1 (t • e.1)‖^2

private def B (w : H1Pair d) (t : ℝ) (e : UnitSphere d) :=
  2 * inner ℝ (balanceIncrement w.1 (t • e.1))
    (balanceDirection e.1 (balanceTranslate (t • e.1) (balanceGrad w.2)))

private theorem continuous_radius_direction (t : ℝ) :
    Continuous (fun e : UnitSphere d => t • e.1) :=
  (continuous_subtype_val : Continuous (Subtype.val : UnitSphere d → EVec d)).const_smul t

private theorem continuous_sphere_increment (u : WholeL2 d) (t : ℝ) :
    Continuous (fun e : UnitSphere d => balanceIncrement u (t • e.1)) := by
  have hc : Continuous (fun y : EVec d => balanceIncrement u y) :=
    (translateL2_continuous_norm u).1.sub continuous_const
  exact hc.comp (continuous_radius_direction t)

private theorem continuous_Q (w : H1Pair d) (t : ℝ) : Continuous (Q w t) :=
  (continuous_sphere_increment w.1 t).norm.pow 2

private theorem continuous_B (w : H1Pair d) (t : ℝ) : Continuous (B w t) := by
  have hy : Continuous (fun e : UnitSphere d => balanceTranslate (t • e.1) (balanceGrad w.2)) :=
    (continuous_translateWholeLp (balanceGrad w.2)).comp (continuous_radius_direction t)
  have he : Continuous (Subtype.val : UnitSphere d → EVec d) := continuous_subtype_val
  have hdir : Continuous (fun e : UnitSphere d =>
      balanceDirection e.1 (balanceTranslate (t • e.1) (balanceGrad w.2))) :=
    Continuous.comp
      (f := fun e : UnitSphere d => (e.1, balanceTranslate (t • e.1) (balanceGrad w.2)))
      (balance_direction_continuous (d := d)) (he.prodMk hy)
  exact continuous_const.mul ((continuous_sphere_increment w.1 t).inner hdir)

private theorem integrable_Q (hd : 1 ≤ d) (w : H1Pair d) (t : ℝ) :
    Integrable (Q w t) (directionMeasure d) := by
  let := directionMeasure_isProbabilityMeasure hd
  let : CompactSpace (UnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (continuous_Q w t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem balance_translate_hasFDerivAt (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x))) :
    ∃ D : EVec d → EVec d →L[ℝ] WholeL2 d,
      (∀ y, HasFDerivAt (fun z : EVec d => balanceTranslate z w.1) (D y) y) ∧
      ∀ y z, D y z = balanceDirection z (balanceTranslate y (balanceGrad w.2)) := by
  obtain ⟨D, _, hD, hDae, _⟩ := translateL2_hasFDerivAt w hw
  refine ⟨D, hD, fun y z => ?_⟩
  apply Lp.ext
  have he : (⇑(D y z)) =ᵐ[volume] fun x =>
      vecDot (WithLp.ofLp z) (WithLp.ofLp (w.2 (x + WithLp.ofLp y))) := by
    filter_upwards [hDae y z] with x hx
    exact hx.trans (smoothScalar_inner_eq_vecDot z _)
  have h := Filter.EventuallyEq.trans he (balance_shifted_direction_ae z y w).symm
  simpa only [Measure.restrict_univ, Filter.EventuallyEq] using h

private theorem hasDerivAt_Q (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x)))
    (t : ℝ) (e : UnitSphere d) : HasDerivAt (Q w · e) (B w t e) t := by
  obtain ⟨D, hD, hDir⟩ := balance_translate_hasFDerivAt w hw
  have hl : HasDerivAt (fun s : ℝ => s • e.1) e.1 t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const e.1
  have ht := (hD (t • e.1)).comp_hasDerivAt t hl
  have hinc : HasDerivAt (fun s => balanceIncrement w.1 (s • e.1))
      (D (t • e.1) e.1) t := ht.sub_const w.1
  simpa only [Q, B, hDir] using hinc.norm_sq

/-- The derivative of the squared increment along a single ray. -/
theorem balance_directional_structure_hasDerivAt (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x)))
    (r : PosReal) (e : UnitSphere d) :
    HasDerivAt (fun t : ℝ => ‖balanceIncrement w.1 (t • e.1)‖^2) (radialDensity w r e) r.1 := by
  rw [(balance_radial_pairing w r e).2]
  exact hasDerivAt_Q w hw r.1 e

private theorem hasDerivAt_average_Q (hd : 1 ≤ d) (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x))) (t : ℝ) :
    Integrable (B w t) (directionMeasure d) ∧
    HasDerivAt (fun s => ∫ e, Q w s e ∂directionMeasure d)
      (∫ e, B w t e ∂directionMeasure d) t := by
  let := directionMeasure_isProbabilityMeasure hd
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := directionMeasure d) (s := Set.univ) (x₀ := t) (F := Q w) (F' := B w)
    (bound := fun _ => 4 * ‖w.1‖ * ‖w.2‖) Filter.univ_mem
    (.of_forall fun s => (continuous_Q w s).aestronglyMeasurable) (integrable_Q hd w t)
    (continuous_B w t).aestronglyMeasurable
    (.of_forall fun e s _ => balance_radial_norm_le w s e)
    (integrable_const _) (.of_forall fun e s _ => hasDerivAt_Q w hw s e)

/-- The averaged squared increment is differentiable and its derivative is bounded by the
product of the scalar and gradient norms. -/
theorem structureFunction_hasDerivAt {d : ℕ} (hd : 1 ≤ d) (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x))) (r : PosReal) :
    (∀ e : UnitSphere d, Integrable (fun x => (increment (⇑w.1) (r.1 • e.1) x)^2) ∧
      Integrable (fun x => increment (⇑w.1) (r.1 • e.1) x *
        vecDot (WithLp.ofLp e.1) (WithLp.ofLp (w.2 (x + WithLp.ofLp (r.1 • e.1)))))) ∧
    Integrable (fun e : UnitSphere d => ∫ x, (increment (⇑w.1) (r.1 • e.1) x)^2)
      (directionMeasure d) ∧
    Integrable (radialDensity w r) (directionMeasure d) ∧
    HasDerivAt (structureFunction w.1) (sphereMean (radialDensity w r)) r.1 ∧
    |sphereMean (radialDensity w r)| ≤ 4 * ‖w.1‖ * ‖w.2‖ := by
  let := directionMeasure_isProbabilityMeasure hd
  obtain ⟨hbInt, hbDeriv⟩ := hasDerivAt_average_Q hd w hw r.1
  have hQ (t : ℝ) (e : UnitSphere d) :
      (∫ x, (increment (⇑w.1) (t • e.1) x)^2) = Q w t e :=
    (balance_structure_pairing _ _).2
  have hB (e : UnitSphere d) : radialDensity w r e = B w r.1 e :=
    (balance_radial_pairing w r e).2
  refine ⟨fun e => ⟨(balance_structure_pairing _ _).1, (balance_radial_pairing w r e).1⟩,
    ?_, ?_, ?_, ?_⟩
  · simpa only [hQ] using integrable_Q hd w r.1
  · exact (funext hB).symm ▸ hbInt
  · have hs : structureFunction w.1 = fun t => ∫ e, Q w t e ∂directionMeasure d := by
      funext t
      exact integral_congr_ae (.of_forall (hQ t))
    rw [hs, sphereMean, funext hB]
    exact hbDeriv
  · rw [sphereMean, funext hB, ← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const
        (μ := directionMeasure d) (f := B w r.1) (.of_forall (balance_radial_norm_le w r.1)))

end

end SpontaneousStochasticity.Yaglom
