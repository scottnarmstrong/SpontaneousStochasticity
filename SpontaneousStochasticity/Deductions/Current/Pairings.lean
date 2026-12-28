module

public import SpontaneousStochasticity.Interfaces.Current

public import SpontaneousStochasticity.Deductions.Current.Duality
import SpontaneousStochasticity.Current.TestPairing
import SpontaneousStochasticity.Current.Mollification
import SpontaneousStochasticity.Current.StreamTest
import SpontaneousStochasticity.Current.TrialForm
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Weak convergence of the gradient against the transposed stream -/

public section

namespace SpontaneousStochasticity.Deductions.Current

open SpontaneousStochasticity.Current Algsuperdiff.Section4.Provider.Homogenization
open Algsuperdiff.Section4.Support Homogenization CurrentResults Interfaces.Current
open Yaglom Filter MeasureTheory Resolvent TopologicalSpace
open scoped Distributions ENNReal Topology

variable {d : ℕ} {U : Set (Vec d)} {Q : Opens (Vec d)} {γ : ℝ}

/-- Weak convergence against all loads yields a uniform norm bound. -/
theorem current_weak_norm_bounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : ℕ → H) (v : H)
    (hu : ∀ F, Tendsto (fun n => inner ℝ F (u n)) atTop (𝓝 (inner ℝ F v))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖u n‖ ≤ B := by
  let L (n : ℕ) := innerSL ℝ (u n)
  have hpoint (f : H) : BddAbove (Set.range fun n => ‖L n f‖) := by
    have h : Tendsto (fun n => ‖L n f‖) atTop (𝓝 ‖inner ℝ f v‖) := by
      exact ((hu f).norm).congr fun n => congrArg norm (real_inner_comm (u n) f)
    exact h.bddAbove_range
  obtain ⟨B, hB⟩ := banach_steinhaus (g := L) (fun f => by
    obtain ⟨C, hC⟩ := hpoint f
    exact ⟨C, fun n => hC (Set.mem_range_self n)⟩)
  refine ⟨max B 0, le_max_right .., fun n => ?_⟩
  have hn := hB n
  change ‖innerSL ℝ (u n)‖ ≤ B at hn
  simpa only [innerSL_apply_norm] using hn.trans (le_max_left ..)

theorem weak_trials {hg : 0 < γ ∧ γ ≤ 1/32} {j : OmegaReg d γ}
    {u w : ScalarL2 (Q : Set (Vec d))} {ν t}
    (h : IsBoundedEnergyTrialSequence hg j u w ν t) : WeakTrialLimit t u w := by
  intro f
  have he (v : ScalarL2 (Q : Set (Vec d))) :
      inner ℝ f v = ∫ x in (Q : Set (Vec d)), v x * f x := by
    rw [real_inner_comm, L2.inner_def]
    simp only [Real.inner_apply]
  simp only [he]
  refine ⟨(h.2.2 f).1.congr fun n => integral_congr_ae ?_, (h.2.2 f).2⟩
  filter_upwards [(t n).1.toH1Function.coeFn_toScalarL2] with x hx
  rw [← hx]
  rfl

theorem current_pair_weak_derivative {d : ℕ} {U : Set (Vec d)} (hU : MeasurableSet U)
    (v : H10Function U) (i : Fin d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    (∫ x in U, v.toH1Function.grad x i * f x) =
      -(∫ x in U, v.toH1Function.toFun x * fderiv ℝ f x (basisVec i)) := by
  have h := v.hasWeakGradientOn_univ_zeroExtension hU i f hf hs (Set.subset_univ _)
  rw [Measure.restrict_univ] at h
  have hv : (fun x => v.zeroExtension x * fderiv ℝ f x (basisVec i)) =
      U.indicator (fun x => v.toH1Function.toFun x * fderiv ℝ f x (basisVec i)) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  have hg : (fun x => v.zeroExtensionGrad x i * f x) =
      U.indicator (fun x => v.toH1Function.grad x i * f x) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [hv, hg, integral_indicator hU, integral_indicator hU] at h
  rw [h, neg_neg]

/-- For smooth compactly supported vector tests, integration by parts in each
coordinate gives convergence of gradient pairings under scalar weak convergence. -/
theorem smooth_limit (hU : MeasurableSet U)
    {G : Vec d → Vec d}
    (hG : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => G x i) ∧
      HasCompactSupport (fun x => G x i))
    {v : ℕ → H10Function U} {u : ScalarL2 U}
    (hv : ∀ f : ScalarL2 U, Tendsto (fun n => ∫ x in U, (v n).toH1Function.toFun x * f x) atTop
      (𝓝 (∫ x in U, u x * f x))) :
    Tendsto (fun n => ∫ x in U, vecDot ((v n).toH1Function.grad x) (G x)) atTop
      (𝓝 (-(∫ x in U, u x * ∑ i : Fin d, fderiv ℝ (fun y => G y i) x (basisVec i)))) := by
  let g (i : Fin d) (x : Vec d) := fderiv ℝ (fun y => G y i) x (basisVec i)
  have hg (i : Fin d) : MemLp (g i) 2 (volume.restrict U) :=
    (((hG i).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hG i).2.fderiv_apply (𝕜 := ℝ) (basisVec i))
  have hGi (i : Fin d) : MemLp (fun x => G x i) 2 (volume.restrict U) :=
    (hG i).1.continuous.memLp_of_hasCompactSupport (hG i).2
  have htest (n : ℕ) :
      (∫ x in U, vecDot ((v n).toH1Function.grad x) (G x)) =
        -(∫ x in U, (v n).toH1Function.toFun x * ∑ i, g i x) := by
    rw [show (fun x => vecDot ((v n).toH1Function.grad x) (G x)) =
      (fun x => ∑ i : Fin d, (v n).toH1Function.grad x i * G x i) from rfl,
      integral_finsetSum Finset.univ
        (f := fun i x => (v n).toH1Function.grad x i * G x i)
        (fun i _ => ((v n).toH1Function.gradMemL2 i).integrable_mul (hGi i))]
    have hpart (i : Fin d) : (∫ x in U, (v n).toH1Function.grad x i * G x i) =
        -(∫ x in U, (v n).toH1Function.toFun x * g i x) :=
      current_pair_weak_derivative hU (v n) i (hG i).1 (hG i).2
    simp_rw [hpart]
    rw [Finset.sum_neg_distrib]
    congr 1
    rw [← integral_finsetSum Finset.univ
      (f := fun i x => (v n).toH1Function.toFun x * g i x)
      (fun i _ => (v n).toH1Function.memL2.integrable_mul (hg i))]
    exact integral_congr_ae (Eventually.of_forall fun x => (Finset.mul_sum _ _ _).symm)
  simp_rw [htest]
  have hgSum : MemLp (fun x => ∑ i, g i x) 2 (volume.restrict U) := by
    convert memLp_finsetSum' Finset.univ (fun i _ => hg i) using 1
    funext x
    exact (Finset.sum_apply x Finset.univ g).symm
  let f := fun x => ∑ i, g i x
  have he (v : Vec d → ℝ) : (∫ x in U, v x * hgSum.toLp f x) = ∫ x in U, v x * f x :=
    integral_congr_ae (hgSum.coeFn_toLp.mono fun _ hx => congrArg (v _ * ·) hx)
  simpa only [he] using (hv (hgSum.toLp f)).neg

/-- The residual of a uniformly bounded-energy sequence vanishes at zero viscosity. -/
theorem current_trial_residual_tendsto_zero {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : ℕ → {r : ℝ // 0 < r}) (hnu : Tendsto (fun n => (nu n).1) atTop (𝓝 0))
    (trial : ℕ → DirichletTrial Q) {B : ℝ≥0∞} (hB : B < ⊤)
    (henergy : ∀ n, currentEnergy hg j (nu n) (trial n).1.toH1Function (trial n).2 ≤ B) :
    Tendsto (fun n => eLpNorm (currentResidual hg j (trial n).1.toH1Function (trial n).2)
      2 (volume.restrict (Q : Set (Vec d)))) atTop (𝓝 0) := by
  let r n := eLpNorm (currentResidual hg j (trial n).1.toH1Function (trial n).2)
    2 (volume.restrict (Q : Set (Vec d)))
  have hsq (n : ℕ) : r n ^ 2 ≤ ENNReal.ofReal (nu n).1 * B :=
    (current_trial_residual_sq_le hg j (nu n) _ _).trans (mul_le_mul_right (henergy n) _)
  have hc : Tendsto (fun n => ENNReal.ofReal (nu n).1 * B) atTop (𝓝 0) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnu
    rw [ENNReal.ofReal_zero] at hh
    simpa only [Function.comp_def, zero_mul] using ENNReal.Tendsto.mul_const hh (Or.inr hB.ne)
  have hs : Tendsto (fun n => r n ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) hsq
  have hh := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hs
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hh
  refine hh.congr fun n => ?_
  simp only [Function.comp_def, ← ENNReal.rpow_natCast_mul]
  norm_num [r]

/-- Proposition 2.15(i). The weak gradient pairing gives the current limit.
Smooth approximations identify its intrinsic formula for every normalized bump. -/
theorem pairing_limit (hg : 0 < γ ∧ γ ≤ 1/32) (sample : OmegaReg d γ)
    (u w : ScalarL2 (Q : Set (Vec d))) (ν : ℕ → PosReal) (trial : ℕ → DirichletTrial Q)
    (ht : IsBoundedEnergyTrialSequence hg sample u w ν trial)
    (hQ : Bornology.IsBounded (Q : Set (Vec d)))
    {q beta C R : ℝ} (hq : 0 < q) (hqb : q < beta) (hbg : beta < γ)
    (hs : ∀ᶠ n in atTop, HasSobolevNormLE (1 - q) (extendedPotential (trial n)) R)
    (hbound : ∀ᶠ n in atTop, ∀ (G : Vec d → Vec d) (A : ℝ), 0 ≤ A → Continuous G →
      (∀ x, ‖G x‖ ≤ A) → HolderSeminormBoundOn Set.univ beta A G →
      |∫ x in (Q : Set (Vec d)), vecDot ((trial n).1.toH1Function.grad x) (G x)| ≤ C * A) :
      ∀ (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ)), ∃ value : ℝ,
        (∀ (bump : ℝ → ContDiffBump (0 : Vec d)), (∀ eps > 0, (bump eps).rOut = eps) →
          let W := fun x : Vec d => fun k : Fin d => anchoredStream hg sample x i k * psi x
          let Wsmooth := fun (eps : ℝ) (x : Vec d) (k : Fin d) =>
            ∫ y, (bump eps).normed volume y * W (x - y) k
          Tendsto (fun eps => -(∫ x in (Q : Set (Vec d)),
            u x * ∑ k : Fin d, fderiv ℝ (fun y => Wsmooth eps y k) x (basisVec k)))
            (𝓝[>] (0 : ℝ)) (𝓝 value)) ∧
        Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.1 x i * psi x)
          atTop (𝓝 value) := by
  intro i psi
  have hres := current_trial_residual_tendsto_zero hg sample ν ht.1 trial ht.2.1
    (fun n => le_iSup (fun m => currentEnergy hg sample (ν m) (trial m).1.toH1Function (trial m).2) n)
  let alpha := (beta + γ) / 2
  have hba : beta < alpha := by unfold alpha; linarith
  let W := fun x : Vec d => fun k : Fin d => anchoredStream hg sample x i k * psi x
  obtain ⟨hW, hcompact, K, hK, hWbeta⟩ :=
    current_streamTest_holder hg (beta := alpha) (hq.trans (hqb.trans hba))
      (by dsimp only [alpha]; linarith only [hbg]) sample i psi
  let Wsmooth (b : ContDiffBump (0 : Vec d)) :=
    convolutionVec (b.normed volume) W
  let limit (b : ContDiffBump (0 : Vec d)) := -(∫ x in (Q : Set (Vec d)),
    u x * ∑ k : Fin d, fderiv ℝ (fun y => Wsmooth b y k) x (basisVec k))
  obtain ⟨value, hvalue⟩ := weak_gradient_pairing hQ hq (hqb.trans hba)
    (by dsimp only [alpha]; linarith only [hbg, hg.2]) hW hcompact hK hWbeta
    (fun f => (weak_trials ht f).1) hs
  have hb := (hq.trans hqb).le
  -- Identify the weak pairing with the intrinsic mollifier formula.
  let err eps := C * (K * eps ^ alpha + 2 * K * eps ^ (alpha - beta))
  have hpow (z : ℝ) (hz : 0 < z) : Tendsto (fun eps : ℝ => eps ^ z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 z (Or.inr hz.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow hz.ne'] using h
  have herr : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [err, mul_zero, add_zero] using
      (((hpow alpha (lt_of_le_of_lt hb hba)).const_mul K).add
        ((hpow (alpha - beta) (sub_pos.mpr hba)).const_mul (2 * K))).const_mul C
  let P (G : Vec d → Vec d) (n : ℕ) :=
    ∫ x in (Q : Set (Vec d)), vecDot ((trial n).1.toH1Function.grad x) (G x)
  have happrox (b : ContDiffBump (0 : Vec d)) {eps : ℝ} (heps : 0 < eps)
      (hR : b.rOut = eps) :
      Tendsto (P (Wsmooth b)) atTop (𝓝 (limit b)) ∧
        ∀ᶠ n in atTop, dist (P W n) (P (Wsmooth b) n) ≤ err eps := by
    have hsm (k : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x => Wsmooth b x k) ∧
        HasCompactSupport (fun x => Wsmooth b x k) :=
      current_convolutionVec_component_smooth hW hcompact b k
    refine ⟨smooth_limit (v := fun n => (trial n).1) Q.isOpen.measurableSet hsm (fun f => (ht.2.2 f).1), ?_⟩
    obtain ⟨hsup, hosc⟩ := current_convolutionVec_holder_error hW hK hb hba hWbeta b
    let D := Wsmooth b - W
    have hcont : Continuous D := (continuous_pi fun k => (hsm k).1.continuous).sub hW
    have heq (n : ℕ) : dist (P W n) (P (Wsmooth b) n) =
        |∫ x in (Q : Set (Vec d)), vecDot ((trial n).1.toH1Function.grad x) (D x)| := by
      rw [dist_comm, Real.dist_eq]
      congr 1
      exact current_gradient_pairing_sub (trial n).1.toH1Function _ _
        (fun k => (hsm k).1.continuous.memLp_of_hasCompactSupport (hsm k).2)
        (fun k => ((continuous_apply k).comp hW).memLp_of_hasCompactSupport
          (HasCompactSupport.comp_left (g := fun z : Vec d => z k) hcompact rfl))
    filter_upwards [hbound] with n hn
    rw [heq]
    apply hn D _ (by positivity) hcont
    · intro x
      have hh := hsup x
      rw [hR] at hh
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    · intro x hx y hy
      have hh := hosc x hx y hy
      rw [hR] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (Real.rpow_nonneg (norm_nonneg _) _))
  refine ⟨value, ?_, ?_⟩
  · intro bump hbump
    have hc : Tendsto (fun eps => limit (bump eps)) (𝓝[>] (0 : ℝ)) (𝓝 value) := by
      refine Metric.tendsto_nhds.mpr fun tol htol => ?_
      filter_upwards [eventually_mem_nhdsWithin, herr.eventually (gt_mem_nhds htol)] with eps heps htol'
      obtain ⟨hs, he⟩ := happrox (bump eps) heps (hbump eps heps)
      rw [dist_comm]
      exact (le_of_tendsto (hvalue.dist hs) he).trans_lt htol'
    simpa only [limit, Wsmooth, current_convolutionVec_apply, W, Function.comp_def] using hc
  · have hzero := current_residual_pairing_tendsto_zero hg sample trial hres i psi
    have ht := hvalue.add hzero
    rw [add_zero] at ht
    refine ht.congr fun n => ?_
    change P W n + (_ - P W n) = _
    ring

end SpontaneousStochasticity.Deductions.Current
