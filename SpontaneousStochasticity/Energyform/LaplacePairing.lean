module

public import SpontaneousStochasticity.Energyform.WeakOperators
public import SpontaneousStochasticity.Energyform.PathExhaustion
public import MarkovProcess.Semigroup.Resolvent
import SpontaneousStochasticity.Invariance.Exhaustion
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Prod

/-! # The whole-space path Laplace transform tested in L² -/

public section

namespace SpontaneousStochasticity.Energyform

open Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory
open Invariance Set TopologicalSpace
open scoped BoundedContinuousFunction Distributions ENNReal NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The compact smooth test classes are dense in real whole-space L². -/
theorem denseRange_energyform_testL2 :
    DenseRange (energyform_testL2 (d := d)) := by
  have hd := Lp.dense_hasCompactSupport_contDiff (F := ℝ)
    (μ := volume.restrict (Set.univ : Set (Vec d))) (p := 2) (by norm_num)
  apply hd.mono
  rintro v ⟨g, hvg, hgc, hgs⟩
  let φ : 𝓓((⊤ : Opens (Vec d)), ℝ) := ⟨g, hgs, hgc, subset_univ _⟩
  have hφ : (⇑(energyform_testL2 φ)) =ᵐ[volume.restrict Set.univ] g := by
    rw [energyform_testL2]
    exact MemLp.coeFn_toLp _
  exact ⟨φ, Lp.ext (hφ.trans hvg.symm)⟩

/-- Pairing the Bochner Laplace transform against a compact smooth test gives
the spatial integral against the pointwise path Laplace formula. -/
theorem energyform_resolvent_path_pairing (L : Vec d → PathLaw d) (hL : Measurable L)
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : Interfaces.Invariance.isWholeSpacePathSemigroup L S)
    (lam : PositiveShift) (f : Vec d →ᵇ ℝ) (F : ScalarL2 (Set.univ : Set (Vec d)))
    (hF : (⇑f) =ᵐ[volume] ⇑F) (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    inner ℝ (S.resolvent lam F) (energyform_testL2 φ) =
      ∫ x, φ x * energyform_pathLaplace L ⊤ lam f x := by
  let σ : Measure ℝ := volume.restrict (Ioi 0)
  let W (t : ℝ) := Real.exp (-(lam : ℝ) * t)
  let T (t : ℝ) (x : Vec d) :=
    pathTransition L ⊤ t.toNNReal f x (integrable_dissipation_path_transition L ⊤ t.toNNReal f x)
  let A (p : Vec d × ℝ) := φ p.1 * (W p.2 * T p.2 p.1)
  have hT : Measurable (fun p : Vec d × ℝ => T p.2 p.1) :=
    (measurable_dissipation_path_transition L hL ⊤ f).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hW : Continuous W := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hWint : Integrable W σ := exp_neg_integrableOn_Ioi 0 lam.property
  have hφint : Integrable (⇑φ) volume := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hAi : Integrable A ((volume : Measure (Vec d)).prod σ) := by
    refine ((hφint.norm.mul_const ‖f‖).mul_prod hWint).mono'
      ((φ.continuous.measurable.comp measurable_fst).mul
        ((hW.measurable.comp measurable_snd).mul hT)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    change ‖φ p.1 * (W p.2 * T p.2 p.1)‖ ≤ (‖φ p.1‖ * ‖f‖) * W p.2
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_right_comm,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_dissipation_path_transition_le L ⊤ _ f _)
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  let C := InnerProductSpace.toDual ℝ _ (energyform_testL2 φ)
  have hBochner : inner ℝ (S.resolvent lam F) (energyform_testL2 φ) =
      ∫ t, W t * (∫ x, (S t.toNNReal F) x * φ x) ∂σ := by
    rw [← real_inner_comm (S.resolvent lam F) (energyform_testL2 φ)]
    change C (S.resolvent lam F) = _
    rw [S.resolvent_apply, ← C.integral_comp_comm (S.integrableOn_laplaceIntegrand lam.property F)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    rw [S.laplaceIntegrand_apply, map_smul, smul_eq_mul]
    change W t * inner ℝ (energyform_testL2 φ) (S t.toNNReal F) = _
    rw [← real_inner_comm (energyform_testL2 φ) (S t.toNNReal F), energyform_testL2_pairing]
  calc
    _ = ∫ t, ∫ x, A (x, t) ∂volume ∂σ := by
      rw [hBochner]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun t => ?_
      dsimp only
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(hS F).2 f f.continuous.measurable hF t.toNNReal] with x hx
      simp only [A, T, diss_path_transition_top, hx.2]
      ring
    _ = ∫ x, ∫ t, A (x, t) ∂σ := (integral_integral_swap hAi).symm
    _ = _ := by
      simp_rw [A, integral_const_mul, energyform_pathLaplace, W, T, σ]

end SpontaneousStochasticity.Energyform
