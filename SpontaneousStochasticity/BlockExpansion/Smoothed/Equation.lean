module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
import SpontaneousStochasticity.BlockExpansion.Smoothed.Mollified
import SpontaneousStochasticity.BlockExpansion.Smoothed.Projection
import SpontaneousStochasticity.BlockExpansion.Smoothed.Top
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Blocksetup.BlockHarmonic
import SpontaneousStochasticity.Perturb.SmoothLoad
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Assumptions.ShellField.Basic

/-! # The difference equation on the lower medium -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Smoothed

open MeasureTheory Homogenization Grad Interfaces.Common
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Interfaces.Blocksetup Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

theorem cube_mono {j k : ℤ} (h : j ≤ k) : cube (0 : Vec d) j ⊆ cube 0 k := by
  simp only [cube, Classical.openCube_eq_supBall _ (by positivity : 0 < (3 : ℝ) ^ j),
    Classical.openCube_eq_supBall _ (by positivity : 0 < (3 : ℝ) ^ k)]
  exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) h) (by norm_num))

theorem pinned_solution (stat : stationaryGradientsStmt) {hP : ShellLaw d γ cstar P}
    {ν : Set.Ioi (0 : ℝ)} {r : ℤ} {adj : Bool} {e : Vec d} {v : ShellSequence d → Vec d → ℝ}
    (h : Pinned hP ν r adj e v) :
    ∀ᵐ ω ∂P.toMeasure, ∀ j : ℤ, ∃ u : H1Function (cube (0 : Vec d) j),
      u.toFun = v ω ∧ u.grad = gradient hP ν r adj e ω ∧
        IsDivFormWeakSolutionOn (coeff ν r adj ω) _ u 0 := by
  have hF := ((stat d γ cstar P hP r ν adj).2 e).1
  filter_upwards [h.2.2, Blocksetup.blocksetup_ae_harmonic_potential hP (signed_field hP r adj)
    ν e _ hF] with ω ho hw
  intro j
  let N : ℕ+ := ⟨j.toNat + 1, Nat.succ_pos _⟩
  have hsub : cube (0 : Vec d) j ⊆ (triadicCube d N : Set (Vec d)) := by
    change _ ⊆ openCube 0 ((3 : ℝ) ^ (j.toNat + 1))
    rw [← zpow_natCast]
    exact cube_mono (by omega)
  obtain ⟨u,hu,hg,_⟩ := ho.2.2 N
  have hl := Measure.restrict_mono hsub (le_refl (volume : Measure (Vec d)))
  have hQ := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ j)
  obtain ⟨w,hv,hd⟩ := exact_representative (u.restrict hQ.isOpen hsub)
    (hu.filter_mono (ae_mono hl)) (hg.filter_mono (ae_mono hl))
  exact ⟨w,hv,hd,(hw 0 j).2 w (Filter.Eventually.of_forall (congrFun hd))⟩

private theorem entries {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    {A : CoeffField d} (ha : Continuous A) (i j : Fin d) : MemLpOn U ∞ (fun x => A x i j) :=
  Perturb.perturb_memLp_top_of_continuousOn_closure hU.isOpen.measurableSet
    hU.isBoundedDomain.isBounded.isCompact_closure
    (continuous_apply j |>.comp ((continuous_apply i).comp ha)).continuousOn

private theorem transfer {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    {A H : CoeffField d} (ha : Continuous A) (hH : ContDiff ℝ 2 H)
    (hsk : ∀ x, (H x).transpose = -H x) (c : ℝ) (u : H1Function U)
    (hu : IsDivFormWeakSolutionOn (fun x => A x + c • H x) U u 0) :
    IsDivFormWeakSolutionOn A U u (fun x => (c * u x) • blockColumnDivergence H x) := by
  have h₁ : ContDiff ℝ 1 H := hH.of_le (by norm_num)
  have hs (x : Vec d) (_ : x ∈ Set.univ) : matTranspose (c • H x) = -(c • H x) := by
    change (c • H x).transpose = _
    rw [Matrix.transpose_smul, hsk, smul_neg]
  have hw := Perturb.perturb_recenter_smooth_load isOpen_univ hU.isOpen
    hU.isBoundedDomain.isBounded.isCompact_closure (Set.subset_univ _)
    (h := fun x => c • H x) (h₁.const_smul c).contDiffOn hs (entries hU ha)
    MemLp.zero' hu (Filter.EventuallyEq.refl _ _) 0
  have hd (x : Vec d) : matFieldDiv (fun y => c • H y) x = c • blockColumnDivergence H x := by
    funext j
    change (∑ i, fderiv ℝ (c • (fun y => H y i j)) x (basisVec i)) =
      c * ∑ i, fderiv ℝ (fun y => H y i j) x (basisVec i)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (contDiff_pi.mp (contDiff_pi.mp h₁ i) j).differentiable (by simp) x
    rw [fderiv_const_smul h]
    rfl
  simpa only [Pi.zero_apply, zero_add, sub_zero, hd, smul_smul, mul_comm _ c] using hw

private theorem difference {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    {A : CoeffField d} (ha : Continuous A) {u v : H1Function U} {F : Vec d → Vec d}
    (hv : IsDivFormWeakSolutionOn A U v F) (hu : IsDivFormWeakSolutionOn A U u 0) :
    IsDivFormWeakSolutionOn A U (v - u) F := by
  have hmem (w : H1Function U) : MemVectorL2 U (fun x => matVecMul (A x) (w.grad x)) := by
    apply MemLp.of_eval
    intro i
    exact memLp_finsetSum Finset.univ fun j _ => (entries hU ha i j).fun_mul (w.gradMemL2 j)
  intro φ
  have hi (w : H1Function U) :=
    integrableOn_vecDot_of_memVectorL2 (hmem w) φ.toH1Function.grad_memVectorL2
  have he (x : Vec d) (y : Vec d) :
      vecDot (matVecMul (A x) ((v-u).grad x)) y =
      vecDot (matVecMul (A x) (v.grad x)) y - vecDot (matVecMul (A x) (u.grad x)) y := by
    simp only [H1Function.sub_grad, vecDot, matVecMul, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib, sub_mul]
  simp_rw [he]
  rw [integral_sub (hi v) (hi u), hv φ, hu φ]
  simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero, sub_zero]

variable {hP : ShellLaw d γ cstar P} (b : Expansion hP)

theorem s_pos : 0 < b.s := (effectiveDiffusivity P hP b.m b.ν).2

theorem increment_smooth (ω : ShellSequence d) : ContDiff ℝ 2 (b.H ω) := by
  unfold Expansion.H increment Blocks.normalizedUpperBlock
  apply ContDiff.const_smul
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [finiteShellIncrement_apply_entry]
  exact ContDiff.sum fun k _ => contDiff_pi.mp (contDiff_pi.mp ((ω k).contDiff_two) i) j

theorem increment_skew (ω : ShellSequence d) (x : Vec d) : (b.H ω x).transpose = -b.H ω x := by
  unfold Expansion.H increment Blocks.normalizedUpperBlock
  rw [Matrix.transpose_smul, finiteShellIncrement_skew, smul_neg]

theorem split_coeff (hγ : 0 < γ) :
    ∀ᵐ ω ∂P.toMeasure, coeff b.ν (b.m + b.h) b.adj ω =
      fun x => b.a ω x + (orientation b.adj * b.s) • b.H ω x := by
  have hreg : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).mpr (Model.omegaReg_measure_eq_one P hP)
  filter_upwards [hreg] with ω hω
  funext x
  have hm : b.m ≤ b.m + b.h := by have := b.lower; omega
  have hs : Blocks.retainedShellSum (b.m+b.h) ∅ ∅ ω x =
      Blocks.retainedShellSum b.m ∅ ∅ ω x + b.s • b.H ω x := by
    let j : OmegaReg d γ := ⟨ω,hω⟩
    rw [Blocks.retainedShellSum_eq_abk_cutoff hγ j, Blocks.retainedShellSum_eq_abk_cutoff hγ j]
    unfold Expansion.H increment Blocks.normalizedUpperBlock
    rw [add_zero, smul_smul,
      mul_inv_cancel₀ (s_pos b).ne', one_smul]
    exact (congrArg (fun a : RegCoeffField d => a x)
      (cutoff_add_finiteShellIncrement (Gauge.cutoffSampleOfOmegaReg hγ j) hm)).symm
  cases h : b.adj <;> simp [Expansion.a, coeff, signedSkew, h, orientation, hs, add_assoc]
  exact add_comm _ _

/-- Proposition 5.1, Step 1. Subtract the pinned solutions after moving
the entire signed skew increment to the right hand side. -/
theorem equations (stat : stationaryGradientsStmt) (hγ : 0 < γ) :
    ∀ᵐ ω ∂P.toMeasure, ∀ j : ℤ,
      (∃ v : H1Function (cube (0 : Vec d) j), v.toFun = b.v ω ∧ v.grad = b.dv ω) ∧
      ∃ w : H1Function (cube (0 : Vec d) j), w.toFun = b.w ω ∧ w.grad = b.dw ω ∧
        IsDivFormWeakSolutionOn (b.a ω) _ w (b.load b.v ω) := by
  filter_upwards [pinned_solution stat b.old, pinned_solution stat b.top, split_coeff b hγ]
    with ω hu hv he
  intro j
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := hu j
  obtain ⟨v, hv₁, hv₂, hv₃⟩ := hv j
  rw [he] at hv₃
  have hQ := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ j)
  have ha := coeff_cont hP b.ν b.m b.adj ω
  have ht := transfer hQ ha (increment_smooth b ω) (increment_skew b ω)
    (orientation b.adj * b.s) v hv₃
  rw [hv₁] at ht
  refine ⟨⟨v, hv₁, hv₂⟩, v - u, ?_, ?_, difference hQ ha ht hu₃⟩
  · rw [H1Function.sub_toFun, hv₁, hu₁]
    rfl
  · rw [H1Function.sub_grad, hv₂, hu₂]
    rfl

end SpontaneousStochasticity.BlockExpansion.Smoothed
