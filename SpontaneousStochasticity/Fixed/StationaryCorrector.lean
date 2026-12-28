module

public import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import SpontaneousStochasticity.Grad.GlobalPotential
import SpontaneousStochasticity.Grad.Realization
import SpontaneousStochasticity.Resolvent.Killed.MeasurableClass
import SpontaneousStochasticity.Resolvent.Killed.MeasurableVariational
import Homogenization.Sobolev.Foundations.CubeCoerciveH1
import Homogenization.Sobolev.Foundations.H1Graph.CoerciveHilbert

/-! # The measurable mean-zero stationary corrector on each cube -/

public section

namespace SpontaneousStochasticity.Fixed

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Grad Interfaces.Fixed
open scoped ENNReal

private theorem fixed_origin_cube_eq {d : ℕ} (n : ℤ) :
    openCube (0 : Vec d) ((3 : ℝ) ^ n) = openCubeSet (originCube d n) := by
  rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, translateSet_zero]

private theorem fixed_origin_cube_subset_exhaustion {d : ℕ} (n : ℤ) :
    ∃ M : ℕ+, openCube (0 : Vec d) ((3 : ℝ) ^ n) ⊆ triadicCube d M := by
  let M : ℕ+ := ⟨n.toNat + 1, Nat.zero_lt_succ _⟩
  have hn : n ≤ ((M : ℕ) : ℤ) := by dsimp [M]; omega
  refine ⟨M, ?_⟩
  change openCube (0 : Vec d) ((3 : ℝ) ^ n) ⊆ openCube 0 ((3 : ℝ) ^ (M : ℕ))
  rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
  apply Metric.ball_subset_ball
  rw [← zpow_natCast]
  exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn) (by norm_num)

private theorem fixed_h1_on_cube {d : ℕ} (f : Vec d → ℝ) (g : Vec d → Vec d)
    (h : ∀ M : ℕ+, MemScalarL2 (triadicCube d M) f ∧ GradMemL2On (triadicCube d M) g ∧
      HasWeakGradientOn (triadicCube d M) f g) (n : ℤ) :
    ∃ u : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ n)), u.toFun = f ∧ u.grad = g := by
  obtain ⟨M, hQ⟩ := fixed_origin_cube_subset_exhaustion (d := d) n
  obtain ⟨hm, hg, hw⟩ := h M
  refine ⟨⟨f, g, memL2On_mono hQ hm, gradMemL2On_mono hQ hg, ?_⟩, rfl, rfl⟩
  exact hw.restrict (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)).isOpen hQ

private theorem fixed_corrector_on_cube {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {F : ShellGradientL2 P} {ω : ShellSequence d} {φ : Vec d → ℝ}
    (hφ : isFixedCutoffCorrector F ω φ) (n : ℤ) :
    ∃ u : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ n)),
      u.toFun = φ ∧ u.grad = fun x => (shellRealization F ω x).toVec :=
  fixed_h1_on_cube φ _ hφ n

private noncomputable def fixed_corrector_coercive {d : ℕ} (n : ℤ) :
    H1CoerciveEstimate (openCube (0 : Vec d) ((3 : ℝ) ^ n)) :=
  (fixed_origin_cube_eq (d := d) n).symm ▸ scaledOriginCubeMeanZeroH1CoerciveEstimate d n

private theorem fixed_oscillation_eq_of_gradient {d : ℕ} {Q : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn Q)] (u : H1Function Q) :
    Classical.normalizedCubeOscillation Q u.toFun =
      ‖u.toMeanZero.toScalarL2‖ / Real.sqrt ((volume Q).toReal) := by
  unfold Classical.normalizedCubeOscillation
  have he : (fun x => u.toFun x - volumeAverage Q u.toFun) = u.toMeanZero.toH1Function.toFun := by
    funext x
    rw [show u.toMeanZero.toH1Function.toFun x = u.toMeanZero x from rfl, H1Function.toMeanZero_apply]
    rfl
  rw [he, normalizedL2On_eq_toReal_eLpNorm_div u.toMeanZero.toH1Function.memL2, Lp.norm_def]
  congr 2
  exact eLpNorm_congr_ae u.toMeanZero.toH1Function.coeFn_toScalarL2.symm

/-- Two realizations of one stationary gradient give the same centered
corrector oscillation. The value is independent of the additive constant. -/
theorem fixed_stationary_oscillation_congr {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {F : ShellGradientL2 P} {ω : ShellSequence d} {φ ψ : Vec d → ℝ}
    (hφ : isFixedCutoffCorrector F ω φ) (hψ : isFixedCutoffCorrector F ω ψ) (n : ℤ) :
    Classical.normalizedCubeOscillation (openCube 0 ((3 : ℝ) ^ n)) φ =
      Classical.normalizedCubeOscillation (openCube 0 ((3 : ℝ) ^ n)) ψ := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  let : IsFiniteMeasure (volumeMeasureOn Q) :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)).isFiniteMeasure_restrict_volume
  let hC : H1CoerciveEstimate Q := fixed_corrector_coercive n
  obtain ⟨u, rfl, hu⟩ := fixed_corrector_on_cube hφ n
  obtain ⟨v, rfl, hv⟩ := fixed_corrector_on_cube hψ n
  have hG : u.toMeanZero.gradToHilbertVectorL2 = v.toMeanZero.gradToHilbertVectorL2 := by
    apply Lp.ext
    filter_upwards [u.toMeanZero.toH1Function.coeFn_gradToHilbertVectorL2,
      v.toMeanZero.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
    change u.toMeanZero.toH1Function.gradToHilbertVectorL2 x =
      v.toMeanZero.toH1Function.gradToHilbertVectorL2 x
    rw [hx, hy]
    change HilbertVec.ofVec (u.toMeanZero.toH1Function.grad x) =
      HilbertVec.ofVec (v.toMeanZero.toH1Function.grad x)
    rw [H1Function.toMeanZero_grad, H1Function.toMeanZero_grad, hu, hv]
  let z := u.toMeanZero.toH1CoerciveHilbertSpace
  let w := v.toMeanZero.toH1CoerciveHilbertSpace
  have hz : z = w := by
    have hh := H1CoerciveHilbert.norm_le_max_constant_one_mul_norm_gradient hC (z - w)
    change ‖z - w‖ ≤ _ * ‖H1CoerciveHilbert.gradientCLM (z - w)‖ at hh
    rw [map_sub] at hh
    simp only [H1CoerciveHilbert.gradientCLM_apply, z, w,
      H1MeanZeroFunction.H1CoerciveHilbert_gradient_toH1CoerciveHilbertSpace, hG,
      sub_self, norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  have he := congrArg H1CoerciveHilbert.value hz
  change u.toMeanZero.toScalarL2 = v.toMeanZero.toScalarL2 at he
  rw [fixed_oscillation_eq_of_gradient, fixed_oscillation_eq_of_gradient, he]

/-- Recover the normalized corrector from its weak gradient on any
physical cube, with no choice of additive constant. -/
theorem fixed_stationary_oscillation_aestronglyMeasurable {d : ℕ}
    {P : ProbabilityMeasure (ShellSequence d)}
    (F : ShellGradientL2 P) (n : ℤ) (φ : ShellSequence d → Vec d → ℝ)
    (hφ : ∀ᵐ ω ∂P.toMeasure, isFixedCutoffCorrector F ω (φ ω)) :
    AEStronglyMeasurable (fun ω => Classical.normalizedCubeOscillation
      (openCube 0 ((3 : ℝ) ^ n)) (φ ω)) P.toMeasure := by
  classical
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  let : IsFiniteMeasure (volumeMeasureOn Q) :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)).isFiniteMeasure_restrict_volume
  let hC : H1CoerciveEstimate Q := fixed_corrector_coercive n
  let Z := H1CoerciveHilbertSpace (U := Q)
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let g (ω : ShellSequence d) (x : Vec d) := (shellRealization F ω x).toVec
  have hg : Measurable (Function.uncurry g) :=
    (HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp
      (measurable_shellRealization (Lp.stronglyMeasurable F).measurable)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hφ)
  let S := Nᶜ
  have hS : MeasurableSet S := hNm.compl
  have hgood (ω : S) : isFixedCutoffCorrector F ω.1 (φ ω.1) :=
    not_not.mp fun hb => ω.2 (hN hb)
  have hM (ω : S) : MemVectorL2 Q (g ω.1) := by
    obtain ⟨u, _, hu⟩ := fixed_corrector_on_cube (hgood ω) n
    change MemVectorL2 _ (fun x => (shellRealization F ω.1 x).toVec)
    rw [← hu]
    exact u.grad_memVectorL2
  let U (ω : S) : Z := H1CoerciveHilbert.gradientProblemSolution (hM ω) hC
  let B := H1CoerciveHilbert.gradientBilin (U := Q)
  have hm : Measurable U := by
    let R (ω : S) (z v : Z) := B z v - H1CoerciveHilbert.forcingFunctionalCLM (hM ω) v
    apply Resolvent.killed_measurable_variational (R := R)
    · intro z v
      let w := (H1CoerciveHilbert.toH1MeanZeroFunction v).toH1Function
      have hw : w.gradToHilbertVectorL2 = H1CoerciveHilbert.gradient v :=
        H1CoerciveHilbert.toH1MeanZeroFunction_gradToHilbertVectorL2 v
      have hv := w.grad_memVectorL2.aestronglyMeasurable
      have he (ω : S) : H1CoerciveHilbert.forcingFunctionalCLM (hM ω) v =
          ∫ x in Q, vecDot (g ω.1 x) (hv.mk w.grad x) := by
        rw [H1CoerciveHilbert.forcingFunctionalCLM_apply, ← hw,
          show w.gradToHilbertVectorL2 = toHilbertVectorL2OfVecField w.grad_memVectorL2 from rfl,
          inner_toHilbertVectorL2OfVecField_eq_integral]
        apply integral_congr_ae
        filter_upwards [hv.ae_eq_mk] with x hx
        rw [hx]
      simp_rw [R, he]
      apply measurable_const.sub
      have hg' := hg.comp ((measurable_subtype_coe.comp (measurable_fst : Measurable (Prod.fst : S × Vec d → S))).prodMk measurable_snd)
      have hd : Measurable (fun p : S × Vec d => vecDot (g p.1.1 p.2) (hv.mk w.grad p.2)) := by
        simp only [vecDot]
        exact Finset.measurable_sum _ fun i _ =>
          ((measurable_pi_apply i).comp hg').mul
            ((measurable_pi_apply i).comp (hv.stronglyMeasurable_mk.measurable.comp measurable_snd))
      exact (hd.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Q)).measurable
    · intro ω
      refine ⟨B, H1CoerciveHilbert.isCoercive_gradientBilin hC, fun z v => ?_⟩
      rw [map_sub, sub_apply]
      exact congrArg (B z v - ·)
        (H1CoerciveHilbert.gradientBilin_gradientProblemSolution_apply (hM ω) hC v).symm
  let H (z : Z) := ‖H1CoerciveHilbert.valueCLM z‖ / Real.sqrt ((volume Q).toReal)
  have hH : Measurable H := H1CoerciveHilbert.valueCLM.continuous.norm.measurable.div_const _
  obtain ⟨f, hf, he⟩ := (MeasurableEmbedding.subtype_coe hS).exists_measurable_extend
    (hH.comp hm) (fun _ => ⟨0⟩)
  refine hf.stronglyMeasurable.aestronglyMeasurable.congr ?_
  have hSae : ∀ᵐ ω ∂P.toMeasure, ω ∈ S := measure_eq_zero_iff_ae_notMem.mp hN0
  filter_upwards [hSae] with ω hω
  let s : S := ⟨ω, hω⟩
  obtain ⟨w, hw, hgrad⟩ := fixed_corrector_on_cube (hgood s) n
  let z := w.toMeanZero.toH1CoerciveHilbertSpace
  have hG : H1CoerciveHilbert.gradient z = toHilbertVectorL2OfVecField (hM s) := by
    rw [H1MeanZeroFunction.H1CoerciveHilbert_gradient_toH1CoerciveHilbertSpace]
    apply Lp.ext
    filter_upwards [w.toMeanZero.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_toHilbertVectorL2OfVecField (hM s)] with x hx hy
    change w.toMeanZero.toH1Function.gradToHilbertVectorL2 x =
      toHilbertVectorL2OfVecField (hM s) x
    rw [hx, hy]
    change HilbertVec.ofVec (w.toMeanZero.toH1Function.grad x) = HilbertVec.ofVec (g s.1 x)
    rw [H1Function.toMeanZero_grad, hgrad]
  have hz : U s = z := by
    let hc := H1CoerciveHilbert.isCoercive_gradientBilin hC
    apply hc.continuousLinearEquivOfBilin.injective
    apply ext_inner_right (𝕜 := ℝ)
    intro v
    rw [hc.continuousLinearEquivOfBilin_apply, hc.continuousLinearEquivOfBilin_apply]
    change B (U s) v = B z v
    rw [H1CoerciveHilbert.gradientBilin_gradientProblemSolution_apply,
      H1CoerciveHilbert.forcingFunctionalCLM_apply, H1CoerciveHilbert.gradientBilin_apply, hG]
  change f s.1 = _
  rw [show f s.1 = H (U s) from congrFun he s, hz, ← hw, fixed_oscillation_eq_of_gradient]
  rfl

/-- Any stationary gradient has a weak corrector potential on the common
full event of its local Sobolev realizations. -/
theorem fixedCutoffCorrectorExistsStmt_holds : fixedCutoffCorrectorExistsStmt := by
  intro d γ cstar P hP κ ν m r G _ e F hF
  exact ae_global_potential_of_mem_shellPotentialSpace hP hF.1

end SpontaneousStochasticity.Fixed
