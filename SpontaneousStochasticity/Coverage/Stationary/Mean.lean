module

public import SpontaneousStochasticity.Coverage.Stationary.Occupation
import SpontaneousStochasticity.Energyform.WeakOperators
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # The discounted occupation mean represents the limit resolvent -/

public section

namespace SpontaneousStochasticity.Coverage

open Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory ProbabilityTheory Set
open Interfaces.Invariance
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ}

noncomputable section

/-- Fiberwise moments obtained from square integrability under the joint start
and path law. -/
theorem stationary_fiber_moments {L : Vec d → PathLaw d} (hL : Measurable L)
    {O : ContinuousPath (Vec d) → ℝ} (hO : Measurable O)
    (hi : Integrable (fun z : Vec d × ContinuousPath (Vec d) => O z.2 ^ 2)
      ((volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL)) :
    let m := fun x => ∫ w, O w ∂(L x).toMeasure
    let q := fun x => ∫ w, O w ^ 2 ∂(L x).toMeasure
    (∀ᵐ x ∂volume, MemLp O 2 (L x).toMeasure) ∧ Integrable q volume ∧
      MemLp m 2 (volume : Measure (Vec d)) := by
  intro m q
  have h := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi
  have hm : Measurable m :=
    (hO.stronglyMeasurable.integral_kernel (κ := Markov.selectedPathKernel L hL)).measurable
  have hmem : ∀ᵐ x ∂volume, MemLp O 2 (L x).toMeasure :=
    h.1.mono fun x hx => (memLp_two_iff_integrable_sq hO.aestronglyMeasurable).mpr hx
  have hq : Integrable q volume := by
    refine h.2.congr (ae_of_all _ fun x => ?_)
    exact integral_congr_ae (ae_of_all _ fun w => Real.norm_of_nonneg (sq_nonneg (O w)))
  refine ⟨hmem, hq, (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_⟩
  apply hq.mono' (hm.pow_const 2).aestronglyMeasurable
  filter_upwards [hmem] with x hx
  have hle := ProbabilityTheory.variance_nonneg O (L x).toMeasure
  rw [ProbabilityTheory.variance_eq_sub hx] at hle
  rw [Real.norm_of_nonneg (sq_nonneg (m x))]
  exact sub_nonneg.mp hle

private theorem stationary_inner_integral {g v : ScalarL2 (Set.univ : Set (Vec d))} :
    ⟪g, v⟫ = ∫ x, g x * v x := by
  rw [scalarInner_eq_integral, Measure.restrict_univ]

theorem stationary_test_at_time {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L)
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : isWholeSpacePathSemigroup L S)
    (f g : ScalarL2 (Set.univ : Set (Vec d))) (t : ℝ≥0) :
    let μ := (volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL
    (∫ z, g z.1 * f (z.2 t) ∂μ) = ⟪g, S t f⟫ := by
  intro μ
  have hgvol : MemLp (⇑g) 2 (volume : Measure (Vec d)) := by
    simpa only [Measure.restrict_univ] using Lp.memLp g
  have hfvol : MemLp (⇑f) 2 (volume : Measure (Vec d)) := by
    simpa only [Measure.restrict_univ] using Lp.memLp f
  have hp : MeasurePreserving (Prod.fst : Vec d × ContinuousPath (Vec d) → Vec d) μ volume :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have he := stationary_eval_preserving hL hInv t
  have hi : Integrable (fun z => g z.1 * f (z.2 t)) μ :=
    (hgvol.comp_measurePreserving hp).integrable_mul (hfvol.comp_measurePreserving he)
  rw [Measure.integral_compProd hi, stationary_inner_integral]
  apply integral_congr_ae
  filter_upwards [((hS f).2 f (Lp.stronglyMeasurable f).measurable EventuallyEq.rfl t)] with x hx
  rw [hx.2, ← integral_const_mul]
  rfl

private theorem stationary_test_occupation {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (lam : PositiveShift)
    (f g : ScalarL2 (Set.univ : Set (Vec d))) {O : ContinuousPath (Vec d) → ℝ}
    (hO : O = Viscous.occupationIntegral Set.univ lam (⇑f))
    (hi : Integrable (fun z : Vec d × ContinuousPath (Vec d) => O z.2 ^ 2)
      ((volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL)) :
    let μ := (volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL
    (∫ x, g x * (∫ w, O w ∂(L x).toMeasure)) =
      ∫ t, ∫ z, g z.1 * f (z.2 t.toNNReal) ∂μ ∂stationaryTimeMeasure lam := by
  intro μ
  let τ := stationaryTimeMeasure lam
  have hgvol : MemLp (⇑g) 2 (volume : Measure (Vec d)) := by
    simpa only [Measure.restrict_univ] using Lp.memLp g
  have hp : MeasurePreserving (Prod.fst : Vec d × ContinuousPath (Vec d) → Vec d) μ volume :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hg := hgvol.comp_measurePreserving hp
  have hm := stationary_measurable_occupation lam (Lp.stronglyMeasurable f).measurable
  have hmem : MemLp (fun z => O z.2) 2 μ :=
    (memLp_two_iff_integrable_sq
      ((hO.symm ▸ hm).comp measurable_snd).aestronglyMeasurable).mpr hi
  have hPair : Integrable (fun z => g z.1 * O z.2) μ := hg.integrable_mul hmem
  have hSq := stationary_occupation_prod_sq hL hInv lam f
  let H (z : Vec d × ContinuousPath (Vec d)) (t : ℝ) := g z.1 * f (z.2 t.toNNReal)
  have he : Measurable (fun p : (Vec d × ContinuousPath (Vec d)) × ℝ =>
      f (p.1.2 p.2.toNNReal)) :=
    (Lp.stronglyMeasurable f).measurable.comp
      (stationary_measurable_eval.comp (measurable_fst.snd.prodMk measurable_snd))
  have hg' : MemLp (fun p : (Vec d × ContinuousPath (Vec d)) × ℝ => g p.1.1) 2 (μ.prod τ) :=
    (memLp_two_iff_integrable_sq ((Lp.stronglyMeasurable g).measurable.comp
      measurable_fst.fst).aestronglyMeasurable).mpr (hg.integrable_sq.comp_fst τ)
  have hf' : MemLp (fun p : (Vec d × ContinuousPath (Vec d)) × ℝ => f (p.1.2 p.2.toNNReal))
      2 (μ.prod τ) := (memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr hSq
  have hH : Integrable (Function.uncurry H) (μ.prod τ) := hg'.integrable_mul hf'
  calc
    _ = ∫ z, g z.1 * O z.2 ∂μ := by
      rw [Measure.integral_compProd hPair]
      simp only [integral_const_mul, Markov.selectedPathKernel_apply]
    _ = ∫ z, ∫ t, H z t ∂τ ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        dsimp only [H]
        rw [integral_const_mul, hO, stationaryOccupation_eq]
    _ = _ := integral_integral_swap hH

/-- Pairing with a fixed scalar commutes with the Bochner Laplace transform. -/
theorem stationary_laplace_pairing
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (lam : PositiveShift) (f g : ScalarL2 (Set.univ : Set (Vec d))) :
    (∫ t, ⟪g, S t.toNNReal f⟫ ∂stationaryTimeMeasure lam) = ⟪g, S.resolvent lam f⟫ := by
  let C := InnerProductSpace.toDual ℝ _ g
  rw [stationaryTime_integral, S.resolvent_apply]
  change (∫ t in Ioi (0 : ℝ), Real.exp (-(lam : ℝ) * t) * C (S t.toNNReal f)) =
    C (∫ t in Ioi (0 : ℝ), S.laplaceIntegrand lam f t)
  rw [← C.integral_comp_comm (S.integrableOn_laplaceIntegrand lam.2 f)]
  simp only [StronglyContinuousContractionSemigroup.laplaceIntegrand_apply, map_smul, smul_eq_mul]

/-- The statewise mean of the occupation is the Bochner Laplace transform. -/
theorem stationary_resolvent_eq_mean {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L)
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : isWholeSpacePathSemigroup L S) (lam : PositiveShift)
    (f : ScalarL2 (Set.univ : Set (Vec d))) :
    ⇑(S.resolvent lam f) =ᵐ[volume]
      (fun x => ∫ w, Viscous.occupationIntegral Set.univ lam (⇑f) w ∂(L x).toMeasure) := by
  let O := Viscous.occupationIntegral Set.univ lam (⇑f)
  let m := fun x => ∫ w, O w ∂(L x).toMeasure
  have hO : Measurable O := stationary_measurable_occupation lam (Lp.stronglyMeasurable f).measurable
  have hi := (stationary_occupation_bound hL hInv lam f).2.1
  have hmVol := (stationary_fiber_moments hL hO hi).2.2
  have hm : MemLp m 2 (volume.restrict (Set.univ : Set (Vec d))) := hmVol.restrict _
  let M := hm.toLp m
  have hM : (⇑M) =ᵐ[volume] m := by
    simpa only [Measure.restrict_univ] using hm.coeFn_toLp
  have hp (g : ScalarL2 (Set.univ : Set (Vec d))) : ⟪g, M⟫ = ⟪g, S.resolvent lam f⟫ := by
    calc
      _ = ∫ x, g x * m x :=
        stationary_inner_integral.trans (integral_congr_ae (hM.mono fun x hx => congrArg (g x * ·) hx))
      _ = ∫ t, ⟪g, S t.toNNReal f⟫ ∂stationaryTimeMeasure lam := by
        rw [stationary_test_occupation hL hInv lam f g rfl hi]
        apply integral_congr_ae
        exact ae_of_all _ fun t => stationary_test_at_time hL hInv S hS f g t.toNNReal
      _ = _ := stationary_laplace_pairing S lam f g
  have hEq : M = S.resolvent lam f := ext_inner_left ℝ hp
  exact hEq ▸ hM

end

end SpontaneousStochasticity.Coverage
