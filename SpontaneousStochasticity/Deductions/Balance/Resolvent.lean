module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsWholeSpaceWeakResolvent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsSmoothResolvent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.Approximates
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
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Homogenization.Sobolev.H1.BasicLemmas
import SpontaneousStochasticity.Yaglom.SmoothScalar.Multiplier
public import SpontaneousStochasticity.Interfaces.Energyform
import SpontaneousStochasticity.Energyform.WeakCompactness
import SpontaneousStochasticity.Energyform.WeakOperators
import SpontaneousStochasticity.Viscous.Data.Series
import Homogenization.CoarseGraining.ThetaEllipticity

/-! Compact tests determine the weak subsequential limits. The energy identity then gives strong convergence. -/

public section

namespace SpontaneousStochasticity.Deductions.Balance

open Yaglom

open Energyform Filter Homogenization MeasureTheory Set TopologicalSpace
open scoped Matrix Distributions ENNReal Topology Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ}

private abbrev GradL2 (d : ℕ) := Lp (EVec d) 2 (volume : Measure (Vec d))
private abbrev Test (d : ℕ) := 𝓓((⊤ : Opens (Vec d)), ℝ)

private def compactGradient (A : Vec d → Mat d) (φ : Test d) (x : Vec d) : EVec d :=
  WithLp.toLp 2 (matVecMul (matTranspose (A x)) (fun i => fderiv ℝ (⇑φ) x (basisVec i)))

private theorem compactGradient_mem {A : Vec d → Mat d} (hA : Continuous A) (φ : Test d) :
    MemLp (compactGradient A φ) 2 volume := by
  apply Continuous.memLp_of_hasCompactSupport
  · apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    unfold matVecMul matTranspose
    exact continuous_finsetSum _ fun k _ =>
      (((continuous_apply i).comp ((continuous_apply k).comp hA))).mul
        ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  · apply HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport
    intro x hx
    by_contra ht
    apply hx
    simp only [compactGradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) ht, zero_apply,
      ← Pi.zero_def, matVecMul_zero, WithLp.toLp_zero]

private def testGradient {A : Vec d → Mat d} (hA : Continuous A) (φ : Test d) : GradL2 d :=
  (compactGradient_mem hA φ).toLp _

private theorem testGradient_pair {A : Vec d → Mat d} (hA : Continuous A) (φ : Test d)
    (v : GradL2 d) :
    inner ℝ v (testGradient hA φ) =
      ∫ x, vecDot (matVecMul (A x) (WithLp.ofLp (v x)))
        (fun i => fderiv ℝ (⇑φ) x (basisVec i)) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(compactGradient_mem hA φ).coeFn_toLp] with x hx
  rw [show testGradient hA φ x = compactGradient A φ x from hx,
    smoothScalar_inner_eq_vecDot, compactGradient, WithLp.ofLp_toLp,
    vecDot_matVecMul_transpose]

private theorem testGradient_diff_bound {A B : Vec d → Mat d} (hA : Continuous A)
    (hB : Continuous B) (φ : Test d) {ε : ℝ}
    (hab : ∀ x ∈ tsupport (⇑φ), ‖A x - B x‖ ≤ ε) :
    ‖testGradient hA φ - testGradient hB φ‖ ≤
      ((d : ℝ) * ε) * ‖testGradient (continuous_const (y := (1 : Mat d))) φ‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(compactGradient_mem hA φ).coeFn_toLp, (compactGradient_mem hB φ).coeFn_toLp,
    (compactGradient_mem (continuous_const (y := (1 : Mat d))) φ).coeFn_toLp,
    Lp.coeFn_sub (testGradient hA φ) (testGradient hB φ)] with x hAx hBx hIx hsub
  change testGradient hA φ x = _ at hAx
  change testGradient hB φ x = _ at hBx
  change testGradient (continuous_const (y := (1 : Mat d))) φ x = _ at hIx
  rw [hsub, Pi.sub_apply, hAx, hBx, hIx]
  let z : EVec d := WithLp.toLp 2 (fun i => fderiv ℝ (⇑φ) x (basisVec i))
  have hI : compactGradient (fun _ => (1 : Mat d)) φ x = z := by
    unfold compactGradient
    rw [show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one]
    rw [matVecMul_one]
  have hdiff : compactGradient A φ x - compactGradient B φ x =
      WithLp.toLp 2 (matVecMul (matTranspose (A x - B x)) (WithLp.ofLp z)) := by
    apply WithLp.ofLp_injective
    change matVecMul (matTranspose (A x)) (WithLp.ofLp z) -
      matVecMul (matTranspose (B x)) (WithLp.ofLp z) = _
    rw [← sub_matVecMul]
    rfl
  rw [hI, hdiff]
  by_cases hx : x ∈ tsupport (⇑φ)
  · calc
      _ ≤ (d : ℝ) * ‖matTranspose (A x - B x)‖ * ‖z‖ := smoothScalar_matVec_norm_le _ _
      _ ≤ _ := by
        change (d : ℝ) * ‖(A x - B x)ᵀ‖ * ‖z‖ ≤ _
        rw [Matrix.norm_transpose]
        gcongr
        exact hab x hx
  · have hz : z = 0 := by
      simp only [z, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx, zero_apply, ← Pi.zero_def, WithLp.toLp_zero]
    simp only [hz, WithLp.ofLp_zero, matVecMul_zero, WithLp.toLp_zero, norm_zero, mul_zero, le_refl]

private theorem testGradient_tendsto (nu : PosReal) {k : Vec d → Mat d} (hk : Continuous k)
    (h : ℕ → SmoothStream d) (hh : Approximates h k) (φ : Test d) :
    Tendsto (fun n => testGradient (continuous_const.sub (h n).2.1.continuous :
      Continuous (fun x => nu.1 • (1 : Mat d) - (h n).1 x)) φ) atTop
      (𝓝 (testGradient (continuous_const.sub hk :
        Continuous (fun x => nu.1 • (1 : Mat d) - k x)) φ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := (d : ℝ) * ‖testGradient (continuous_const (y := (1 : Mat d))) φ‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hU := (tendstoLocallyUniformly_iff_forall_isCompact.mp hh) _ φ.hasCompactSupport
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU δ hδ] with n hn
  rw [dist_eq_norm]
  calc
    _ ≤ ((d : ℝ) * δ) * ‖testGradient (continuous_const (y := (1 : Mat d))) φ‖ := by
      apply testGradient_diff_bound _ _ _
      intro x hx
      rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_left, ← dist_eq_norm]
      exact (hn x hx).le
    _ = δ * C := by dsimp [C]; ring
    _ < ε := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < C + 1)]
      nlinarith only [hε]

private theorem energy_pair_bounds (nu lam : PosReal) (f : WholeL2 d) (w : H1Pair d)
    (hE : lam.1 * ‖w.1‖^2 + nu.1 * ‖w.2‖^2 = inner ℝ f w.1)
    (hb : ‖w.1‖ ≤ ‖f‖ / lam.1) :
    ‖w.2‖ ≤ Real.sqrt (‖f‖ * (‖f‖ / lam.1) / nu.1) := by
  apply (Real.le_sqrt (norm_nonneg _) (div_nonneg (mul_nonneg (norm_nonneg _)
    (div_nonneg (norm_nonneg _) lam.2.le)) nu.2.le)).2
  apply (le_div_iff₀ nu.2).2
  calc
    _ = nu.1 * ‖w.2‖^2 := mul_comm _ _
    _ ≤ inner ℝ f w.1 := by rw [← hE]; exact le_add_of_nonneg_left (mul_nonneg lam.2.le (sq_nonneg _))
    _ ≤ ‖f‖ * ‖w.1‖ := real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (norm_nonneg _)

private abbrev GraphCarrier (d : ℕ) :=
  ScalarL2 (Set.univ : Set (Vec d)) × HilbertVectorL2 (Set.univ : Set (Vec d))

private def graphRep (v : H1Pair d) : GraphCarrier d := (v.1, wholeGradientIso.symm v.2)

private def pairRep (v : GraphCarrier d) : H1Pair d := (v.1, wholeGradientIso v.2)

private theorem pairRep_graphRep (v : H1Pair d) : pairRep (graphRep v) = v := by
  simp only [pairRep, graphRep, LinearIsometryEquiv.apply_symm_apply, Prod.mk.eta]

private def pairRepCLM : GraphCarrier d →L[ℝ] H1Pair d :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (wholeGradientIso.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _))

private theorem norm_tendsto_of_weighted_energy (nu lam : PosReal) (u : ℕ → H1Pair d) (v : H1Pair d)
    (hweak : ∀ L : H1Pair d →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L v)))
    (hE : Tendsto (fun n => lam.1 * ‖(u n).1‖^2 + nu.1 * ‖(u n).2‖^2) atTop
      (𝓝 (lam.1 * ‖v.1‖^2 + nu.1 * ‖v.2‖^2))) :
    Tendsto u atTop (𝓝 v) := by
  have hinner₁ : Tendsto (fun n => inner ℝ v.1 (u n).1) atTop (𝓝 (‖v.1‖^2)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact hweak ((innerSL ℝ v.1).comp (ContinuousLinearMap.fst ℝ _ _))
  have hinner₂ : Tendsto (fun n => inner ℝ v.2 (u n).2) atTop (𝓝 (‖v.2‖^2)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact hweak ((innerSL ℝ v.2).comp (ContinuousLinearMap.snd ℝ _ _))
  let E (n : ℕ) := lam.1 * ‖(u n).1 - v.1‖^2 + nu.1 * ‖(u n).2 - v.2‖^2
  have hEt : Tendsto E atTop (𝓝 0) := by
    have h := (hE.sub ((hinner₁.const_mul (2 * lam.1)).add (hinner₂.const_mul (2 * nu.1)))).add
      (tendsto_const_nhds (x := lam.1 * ‖v.1‖^2 + nu.1 * ‖v.2‖^2))
    convert h using 1
    · funext n
      simp only [E, norm_sub_sq_real, real_inner_comm (u n).1 v.1, real_inner_comm (u n).2 v.2]
      ring
    · congr 1
      ring
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hmin : 0 < min lam.1 nu.1 := lt_min lam.2 nu.2
  filter_upwards [hEt.eventually (gt_mem_nhds (mul_pos hmin (sq_pos_of_pos hε)))] with n hn
  rw [dist_eq_norm, Prod.sub_def, Prod.norm_def, max_lt_iff]
  have h₁ : lam.1 * ‖(u n).1 - v.1‖^2 < lam.1 * ε^2 :=
    ((show lam.1 * ‖(u n).1 - v.1‖^2 ≤ E n from
      le_add_of_nonneg_right (mul_nonneg nu.2.le (sq_nonneg _))).trans_lt hn).trans_le
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have h₂ : nu.1 * ‖(u n).2 - v.2‖^2 < nu.1 * ε^2 :=
    ((show nu.1 * ‖(u n).2 - v.2‖^2 ≤ E n from
      le_add_of_nonneg_left (mul_nonneg lam.2.le (sq_nonneg _))).trans_lt hn).trans_le
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left h₁ lam.2.le),
    lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left h₂ nu.2.le)⟩

/-- Fixed-viscosity approximation converges in both the value and gradient L² classes. -/
theorem smoothResolvent_tendsto_of_approximates (res : Interfaces.Energyform.dissResolventStmt) {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (nu lam : PosReal)
    (f : WholeL2 d) (w : H1Pair d) (hw : IsWholeSpaceWeakResolvent hg j nu lam.1 f w)
    (h : ℕ → SmoothStream d) (hh : Approximates h (fun x => -anchoredStream hg j x)) :
    ∃ wSeq : ℕ → H1Pair d, (∀ n, IsSmoothResolvent (h n) nu lam f (wSeq n)) ∧
      Tendsto wSeq atTop (𝓝 w) := by
  let u (n : ℕ) := (existsUnique_isSmoothResolvent (h n) nu lam f).choose
  have hu (n : ℕ) := (existsUnique_isSmoothResolvent (h n) nu lam f).choose_spec.1
  have henergy (n : ℕ) := isSmoothResolvent_energy (h n) nu lam f (u n) (hu n)
  have he (n : ℕ) : lam.1 * ‖(u n).1‖^2 + nu.1 * ‖(u n).2‖^2 = inner ℝ f (u n).1 :=
    (henergy n).2.1.trans (smoothScalar_scalar_inner f (u n).1).symm
  have hb (n : ℕ) := energy_pair_bounds nu lam f (u n) (he n) (henergy n).2.2
  have hgraph (n : ℕ) : graphRep (u n) ∈ h1GraphClosedSubmodule (U := Set.univ) := by
    apply (wholeWeakGradient_iff_graph (graphRep (u n))).mp
    change HasWeakGradientOn univ (⇑(pairRep (graphRep (u n))).1)
      (fun x => WithLp.ofLp ((pairRep (graphRep (u n))).2 x))
    rw [pairRep_graphRep]
    exact (hu n).1
  let g (n : ℕ) := toH1FunctionOfMemH1Graph (graphRep (u n)) (hgraph n)
  have hg₁ (n : ℕ) : (g n).toScalarL2 = (u n).1 :=
    toH1FunctionOfMemH1Graph_toScalarL2 _ _
  have hg₂ (n : ℕ) : (g n).gradToHilbertVectorL2 = wholeGradientIso.symm (u n).2 := by
    exact toH1FunctionOfMemH1Graph_gradToHilbertVectorL2 _ _
  refine ⟨u, hu, tendsto_of_subseq_tendsto fun ρ hρ => ?_⟩
  obtain ⟨v, σ, hσ, ht⟩ := exists_energyform_h1_weakSubsequence (g ∘ ρ) (‖f‖ / lam.1)
    (Real.sqrt (‖f‖ * (‖f‖ / lam.1) / nu.1))
    (fun n => by rw [Function.comp_apply, hg₁]; exact (henergy (ρ n)).2.2)
    (fun n => by rw [Function.comp_apply, hg₂, LinearIsometryEquiv.norm_map]; exact hb (ρ n))
  let s := ρ ∘ σ
  have hs : Tendsto s atTop atTop := hρ.comp hσ.tendsto_atTop
  let V := pairRep (v.toScalarL2, v.gradToHilbertVectorL2)
  have hweak (L : H1Pair d →L[ℝ] ℝ) :
      Tendsto (fun n => L (u (s n))) atTop (𝓝 (L V)) := by
    have hm (n : ℕ) : (((g ∘ ρ) (σ n)).toScalarL2, ((g ∘ ρ) (σ n)).gradToHilbertVectorL2) =
        graphRep (u (s n)) := Prod.ext (hg₁ _) (hg₂ _)
    have hrep (z : GraphCarrier d) : pairRepCLM z = pairRep z := rfl
    simpa only [hm, ContinuousLinearMap.comp_apply, hrep, pairRep_graphRep] using ht (L.comp pairRepCLM)
  have hV : IsWholeSpaceWeakResolvent hg j nu lam.1 f V := by
    refine ⟨(wholeWeakGradient_iff_graph _).mpr (h1_pair_mem_h1GraphClosedSubmodule v), fun φ => ?_⟩
    let k (x : Vec d) := -anchoredStream hg j x
    have hk : Continuous k := (Viscous.anchoredStream_continuous hg j).neg
    let B n := testGradient (continuous_const.sub (h n).2.1.continuous :
      Continuous (fun x => nu.1 • (1 : Mat d) - (h n).1 x)) φ
    let G := testGradient (continuous_const.sub hk :
      Continuous (fun x => nu.1 • (1 : Mat d) - k x)) φ
    have hBG : Tendsto B atTop (𝓝 G) := testGradient_tendsto nu hk h hh φ
    have hB0 : Tendsto (fun n => ‖B (s n) - G‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, Function.comp_def] using ((hBG.comp hs).sub (tendsto_const_nhds (x := G))).norm
    have herror : Tendsto (fun n => inner ℝ (u (s n)).2 (B (s n) - G)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => ?_)
        (by simpa only [mul_zero] using hB0.const_mul (Real.sqrt (‖f‖ * (‖f‖ / lam.1) / nu.1)))
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb (s n)) (norm_nonneg _))
    have hsc := hweak ((innerSL ℝ (energyform_testL2 φ)).comp (ContinuousLinearMap.fst ℝ _ _))
    have hgc := hweak ((innerSL ℝ G).comp (ContinuousLinearMap.snd ℝ _ _))
    change Tendsto (fun n => inner ℝ (energyform_testL2 φ) (u (s n)).1) atTop
      (𝓝 (inner ℝ (energyform_testL2 φ) V.1)) at hsc
    change Tendsto (fun n => inner ℝ G (u (s n)).2) atTop (𝓝 (inner ℝ G V.2)) at hgc
    have hscEq (z : WholeL2 d) : inner ℝ (energyform_testL2 φ) z = ∫ x, z x * φ x :=
      (real_inner_comm _ _).trans (energyform_testL2_pairing φ z)
    simp only [hscEq] at hsc
    have hgcEq (z : GradL2 d) : inner ℝ G z = inner ℝ z G := real_inner_comm _ _
    simp only [hgcEq] at hgc
    have ht' := (hsc.const_mul lam.1).add (hgc.add herror)
    have hsum (n : ℕ) : G + (B (s n) - G) = B (s n) := by abel
    simp only [← inner_add_right, hsum, add_zero] at ht'
    have hval (n : ℕ) : lam.1 * (∫ x, (u (s n)).1 x * φ x) +
        inner ℝ (u (s n)).2 (B (s n)) = ∫ x, f x * φ x := by
      rw [testGradient_pair]
      exact (hu (s n)).2 φ
    have hG := testGradient_pair (continuous_const.sub hk :
      Continuous (fun x => nu.1 • (1 : Mat d) - k x)) φ V.2
    change inner ℝ V.2 G = _ at hG
    rw [hG] at ht'
    simp only [Pi.sub_apply, k, sub_neg_eq_add] at ht'
    exact tendsto_nhds_unique ht' (tendsto_const_nhds.congr fun n => (hval n).symm)
  obtain ⟨w₀, hw₀, huniq⟩ := res.1 d hd gamma hg j nu lam.1 lam.2 f
  have hVw : V = w := (huniq V hV).trans (huniq w hw).symm
  have hEw := res.2.2 d hd gamma hg j nu lam.1 lam.2 f w hw
  rw [← smoothScalar_scalar_inner] at hEw
  refine ⟨σ, ?_⟩
  rw [← hVw]
  refine norm_tendsto_of_weighted_energy nu lam (fun n => u (s n)) V hweak ?_
  have hF := hweak ((innerSL ℝ f).comp (ContinuousLinearMap.fst ℝ _ _))
  change Tendsto (fun n => inner ℝ f (u (s n)).1) atTop (𝓝 (inner ℝ f V.1)) at hF
  simpa only [← he, hVw, ← hEw] using hF

end

end SpontaneousStochasticity.Deductions.Balance
