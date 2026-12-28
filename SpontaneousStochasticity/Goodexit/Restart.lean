module

public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
public import Algsuperdiff.Process.Trajectory.HitExitChaining
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Weighted restarts for an arbitrary strong Markov path family

The restricted restart identity in the path-family interface can be
integrated against a past-measurable weight, including the discount at a
stopping time.

Ported from scottnarmstrong/Superdiffusion@880be9a90376a8fcf233b71d2716d55be46e9b5f:
Algsuperdiff/Process/Trajectory/HitExitChaining.lean
Ported from scottnarmstrong/Superdiffusion@880be9a90376a8fcf233b71d2716d55be46e9b5f:
Algsuperdiff/Process/Trajectory/ExitTimeChaining.lean
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {d : ℕ} {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}

private theorem lintegral_strongMarkov_restart
    (hM : IsStrongMarkovPathFamily L K) (x : Vec d)
    (τ : ContinuousPath (Vec d) → ℝ≥0∞)
    (hτ : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := Vec d)) τ)
    (F W : ContinuousPath (Vec d) → ℝ≥0∞)
    (hF : Measurable F) (hW : Measurable[hτ.measurableSpace] W) :
    let S : Set (ContinuousPath (Vec d)) := {w | τ w < ⊤}
    (∫⁻ w, W w * S.indicator (fun w => F (ContinuousPath.shift ((τ w).untopD 0) w)) w
      ∂(L x).toMeasure) =
      ∫⁻ w, W w * S.indicator (fun w => ∫⁻ v, F v ∂(L (w ((τ w).untopD 0))).toMeasure) w
        ∂(L x).toMeasure := by
  intro S
  let Q : Kernel (Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun y => (L y).toMeasure, measurable_subtype_coe.comp hM.1⟩
  let Qτ := Q.comap (fun w : ContinuousPath (Vec d) => w ((τ w).untopD 0))
    (ContinuousPath.measurable_eval_untopD_stoppingTime τ hτ)
  have he (w : ContinuousPath (Vec d)) : Qτ w = (L (w ((τ w).untopD 0))).toMeasure := rfl
  simp only [← he]
  exact StoppingTime.lintegral_mul_indicator_of_restrict_map (L x).toMeasure Qτ _
    (ContinuousPath.measurable_shift_untopD_stoppingTime τ hτ) hτ.measurableSpace_le S
    (StoppingTime.measurableSet_stoppingTime_lt_top hτ)
    (fun A hA => by
      rw [Measure.comp_eq_comp_const_apply, Kernel.comp_apply, Kernel.const_apply]
      rw [show ⇑Qτ = fun w => (L (w ((τ w).untopD 0))).toMeasure from funext he]
      exact hM.2.2.2.2 x τ hτ A hA) F hF W hW

open Algsuperdiff.Process.ContinuousPath in
/-- Uniform one-step Laplace bounds multiply along successive applications
of a canonical stopping rule to the restarted paths. -/
theorem exit_lintegral_iteratedStoppingWeight_le
    (hM : IsStrongMarkovPathFamily L K)
    (τ : ContinuousPath (Vec d) → ℝ≥0∞)
    (hτ : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := Vec d)) τ)
    (lam : ℝ) (q : ℝ≥0∞) (hq : q ≠ ⊤)
    (hstep : ∀ x, ∫⁻ w, discountedStoppingWeight lam τ w ∂(L x).toMeasure ≤ q)
    (n : ℕ) (x : Vec d) :
    ∫⁻ w, iteratedStoppingWeight lam τ n w ∂(L x).toMeasure ≤ q ^ n := by
  induction n generalizing x with
  | zero => simp [iteratedStoppingWeight]
  | succ n ih =>
      let S : Set (ContinuousPath (Vec d)) := {w | τ w < ⊤}
      let W := discountedStoppingWeight lam τ
      let F := iteratedStoppingWeight lam τ n
      have hleft :
          (∫⁻ w, iteratedStoppingWeight lam τ (n + 1) w ∂(L x).toMeasure) =
            ∫⁻ w, W w * S.indicator
              (fun w => F (ContinuousPath.shift ((τ w).untopD 0) w)) w ∂(L x).toMeasure := by
        refine lintegral_congr fun w => ?_
        change W w * F (ContinuousPath.shift ((τ w).untopD 0) w) = _
        by_cases hw : w ∈ S
        · rw [indicator_of_mem hw]
        · rw [indicator_of_notMem hw, show W w = 0 from indicator_of_notMem hw _,
            zero_mul, zero_mul]
      rw [hleft, lintegral_strongMarkov_restart hM x τ hτ F W
        (measurable_iteratedStoppingWeight τ hτ lam n)
        (measurable_discountedStoppingWeight_stopped τ hτ lam)]
      calc
        _ ≤ ∫⁻ w, q ^ n * W w ∂(L x).toMeasure := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ S
          · rw [indicator_of_mem hw, mul_comm (q ^ n)]
            exact mul_le_mul_right (ih (w ((τ w).untopD 0))) _
          · rw [indicator_of_notMem hw, mul_zero]
            exact zero_le
        _ = q ^ n * ∫⁻ w, W w ∂(L x).toMeasure :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top hq)
        _ ≤ q ^ n * q := mul_le_mul_right (hstep x) _
        _ = q ^ (n + 1) := (pow_succ q n).symm

open Algsuperdiff.Process.ContinuousPath in
/-- Each composite hit-then-exit cycle has a Laplace bound when that bound
holds for the selected outer domain from every point of its hit set. -/
theorem exit_lintegral_discountedStoppingWeight_hitExitTime_le
    (hM : IsStrongMarkovPathFamily L K)
    (V V' : ℕ → Set (Vec d)) (hVmeasurable : ∀ i, MeasurableSet (V i))
    (hDclosed : IsClosed (⋃ i, V i)) (hV'open : ∀ i, IsOpen (V' i))
    (lam : ℝ) (hlam : 0 ≤ lam) (rho : ℝ≥0∞)
    (hone : ∀ i, ∀ z ∈ V i,
      ∫⁻ eta, discountedStoppingWeight lam
          (ContinuousPath.exitTime (V' i)) eta
        ∂(L z).toMeasure ≤ rho)
    (y : Vec d) :
    ∫⁻ omega, discountedStoppingWeight lam
        (hitExitTime V V') omega
      ∂(L y).toMeasure ≤ rho := by
  let μ := (L y).toMeasure
  let D : Set (Vec d) := ⋃ i, V i
  let T : ContinuousPath (Vec d) → ℝ≥0∞ := hitTime D
  let idx : ContinuousPath (Vec d) → ℕ := fun omega ↦
    familyIndex V (omega ((T omega).untopD 0))
  let S : Set (ContinuousPath (Vec d)) := {omega | T omega < ⊤}
  let Y : ContinuousPath (Vec d) → ContinuousPath (Vec d) := fun omega ↦
    ContinuousPath.shift ((T omega).untopD 0) omega
  let G : ℕ → ContinuousPath (Vec d) → ℝ≥0∞ := fun i ↦
    discountedStoppingWeight lam (ContinuousPath.exitTime (V' i))
  let W : ℕ → ContinuousPath (Vec d) → ℝ≥0∞ := fun i ↦
    {omega | idx omega = i}.indicator (fun _ ↦ 1)
  have hT : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := Vec d)) T := by
    simpa only [T, hitTime] using!
      ContinuousPath.isStoppingTime_exitTime Dᶜ hDclosed.isOpen_compl
  have hS : MeasurableSet[hT.measurableSpace] S :=
    StoppingTime.measurableSet_stoppingTime_lt_top hT
  have hY : Measurable Y :=
    ContinuousPath.measurable_shift_untopD_stoppingTime T hT
  have hIdx : Measurable[hT.measurableSpace] idx :=
    (measurable_familyIndex V hVmeasurable).comp
      (ContinuousPath.measurable_eval_untopD_stoppingTime_stopped T hT)
  have hG : ∀ i, Measurable (G i) := by
    intro i
    exact measurable_discountedStoppingWeight
      (ContinuousPath.exitTime (V' i))
      (ContinuousPath.isStoppingTime_exitTime (V' i) (hV'open i)) lam
  have hW : ∀ i, Measurable[hT.measurableSpace] (W i) := by
    intro i
    exact measurable_const.indicator (hIdx (measurableSet_singleton i))
  have hWGlobal : ∀ i, Measurable (W i) := fun i ↦
    (hW i).mono hT.measurableSpace_le le_rfl
  have hRestart (i : ℕ) :
      (∫⁻ w, W i w * S.indicator (fun w => G i (Y w)) w ∂μ) =
        ∫⁻ w, W i w * S.indicator
          (fun w => ∫⁻ v, G i v ∂(L (w ((T w).untopD 0))).toMeasure) w ∂μ :=
    lintegral_strongMarkov_restart hM y T hT (G i) (W i) (hG i) (hW i)
  have hPiece : ∀ i,
      (∫⁻ omega, W i omega * S.indicator (fun omega ↦ G i (Y omega)) omega ∂μ) ≤
        ∫⁻ omega, W i omega * S.indicator (fun _ ↦ rho) omega ∂μ := by
    intro i
    rw [hRestart i]
    refine lintegral_mono fun omega ↦ ?_
    by_cases hs : omega ∈ S
    swap
    · simp only [Set.indicator_of_notMem hs, mul_zero, le_refl]
    simp only [Set.indicator_of_mem hs]
    by_cases hi : idx omega = i
    swap
    · have hiNotMem : omega ∉ {eta | idx eta = i} := by
        simpa only [Set.mem_ofPred_eq] using hi
      dsimp only [W]
      rw [Set.indicator_of_notMem hiNotMem, zero_mul]
      exact zero_le
    have hiMem : omega ∈ {eta | idx eta = i} := hi
    dsimp only [W]
    rw [Set.indicator_of_mem hiMem, one_mul]
    have hstateD : omega ((T omega).untopD 0) ∈ D :=
      coordinate_hitTime_mem D hDclosed omega (ne_of_lt hs)
    have hstateV : omega ((T omega).untopD 0) ∈ V i := by
      have hselected := familyIndex_mem_of_mem_iUnion V hstateD
      simpa only [idx, hi] using hselected
    simpa only [one_mul] using
      hone i (omega ((T omega).untopD 0)) hstateV
  have hSummandMeas : ∀ i, AEMeasurable
      (fun omega ↦ W i omega * S.indicator (fun omega ↦ G i (Y omega)) omega) μ := by
    intro i
    exact ((hWGlobal i).mul ((hG i).comp hY |>.indicator
      (hT.measurableSpace_le S hS))).aemeasurable
  have hMainPoint : ∀ omega,
      discountedStoppingWeight lam
          (hitExitTime V V') omega ≤
        ∑' i, W i omega * S.indicator (fun omega ↦ G i (Y omega)) omega := by
    intro omega
    have hsum : (∑' i, W i omega * S.indicator (fun omega ↦ G i (Y omega)) omega) =
        S.indicator (fun omega ↦ G (idx omega) (Y omega)) omega := by
      by_cases hs : omega ∈ S
      · simp only [Set.indicator_of_mem hs]
        rw [tsum_eq_single (idx omega)]
        · have hmem : omega ∈ {eta | idx eta = idx omega} := rfl
          dsimp only [W]
          rw [Set.indicator_of_mem hmem, one_mul]
        · intro i hi
          have hnot : omega ∉ {eta | idx eta = i} := by
            simpa only [Set.mem_ofPred_eq] using Ne.symm hi
          dsimp only [W]
          rw [Set.indicator_of_notMem hnot, zero_mul]
      · simp only [Set.indicator_of_notMem hs, mul_zero, tsum_zero]
    rw [hsum]
    by_cases hTfinite : omega ∈ S
    swap
    · rw [Set.indicator_of_notMem hTfinite]
      have hnot : ¬T omega < ⊤ := by
        simpa only [S, Set.mem_ofPred_eq] using hTfinite
      have hTtop : T omega = ⊤ := top_unique (not_lt.mp hnot)
      have hsumTop : hitExitTime V V' omega = ⊤ := by
        change T omega +
          ContinuousPath.exitTime (V' (idx omega)) (Y omega) = ⊤
        rw [hTtop, top_add]
      rw [discountedStoppingWeight]
      have hnotMem : omega ∉
          {eta | hitExitTime V V' eta < ⊤} := by
        simp only [Set.mem_ofPred_eq, hsumTop, lt_self_iff_false, not_false_eq_true]
      rw [Set.indicator_of_notMem hnotMem]
    rw [Set.indicator_of_mem hTfinite]
    let R : ℝ≥0∞ := ContinuousPath.exitTime (V' (idx omega)) (Y omega)
    by_cases hRfinite : R = ⊤
    · have hsumTop : hitExitTime V V' omega = ⊤ := by
        change T omega + R = ⊤
        rw [hRfinite, add_top]
      rw [discountedStoppingWeight]
      have hnotMem : omega ∉
          {eta | hitExitTime V V' eta < ⊤} := by
        simp only [Set.mem_ofPred_eq, hsumTop, lt_self_iff_false, not_false_eq_true]
      rw [Set.indicator_of_notMem hnotMem]
      exact zero_le
    · have hTne : T omega ≠ ⊤ := ne_of_lt hTfinite
      have hsumFinite : T omega + R ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hTne, hRfinite⟩
      have hsigma : hitExitTime V V' omega = T omega + R := rfl
      have hmemSigma : omega ∈ {eta | hitExitTime V V' eta < ⊤} := by
        simpa only [hsigma, lt_top_iff_ne_top]
      have hmemR : Y omega ∈
          {eta | ContinuousPath.exitTime (V' (idx omega)) eta < ⊤} := by
        simpa only [R, lt_top_iff_ne_top]
      rw [discountedStoppingWeight, Set.indicator_of_mem hmemSigma]
      change ENNReal.ofReal
          (Real.exp (-lam * (hitExitTime V V' omega).toReal)) ≤
            G (idx omega) (Y omega)
      dsimp only [G]
      rw [discountedStoppingWeight, Set.indicator_of_mem hmemR, hsigma]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hreal : R.toReal ≤ (T omega + R).toReal :=
        ENNReal.toReal_mono hsumFinite (le_add_left le_rfl)
      exact mul_le_mul_of_nonpos_left hreal (neg_nonpos.mpr hlam)
  calc
    (∫⁻ omega, discountedStoppingWeight lam
        (hitExitTime V V') omega ∂μ) ≤
        ∫⁻ omega, ∑' i, W i omega * S.indicator (fun omega ↦ G i (Y omega)) omega ∂μ :=
      lintegral_mono hMainPoint
    _ = ∑' i, ∫⁻ omega, W i omega * S.indicator
        (fun omega ↦ G i (Y omega)) omega ∂μ := lintegral_tsum hSummandMeas
    _ ≤ ∑' i, ∫⁻ omega, W i omega * S.indicator (fun _ ↦ rho) omega ∂μ :=
      ENNReal.tsum_le_tsum hPiece
    _ = ∫⁻ omega, ∑' i, W i omega * S.indicator (fun _ ↦ rho) omega ∂μ := by
      rw [lintegral_tsum]
      intro i
      exact ((hWGlobal i).mul (measurable_const.indicator
        (hT.measurableSpace_le S hS))).aemeasurable
    _ = ∫⁻ omega, S.indicator (fun _ ↦ rho) omega ∂μ := by
      apply lintegral_congr
      intro omega
      by_cases hs : omega ∈ S
      · simp only [Set.indicator_of_mem hs]
        rw [tsum_eq_single (idx omega)]
        · have hmem : omega ∈ {eta | idx eta = idx omega} := rfl
          dsimp only [W]
          rw [Set.indicator_of_mem hmem, one_mul]
        · intro i hi
          have hnot : omega ∉ {eta | idx eta = i} := by
            simpa only [Set.mem_ofPred_eq] using Ne.symm hi
          dsimp only [W]
          rw [Set.indicator_of_notMem hnot, zero_mul]
      · simp only [Set.indicator_of_notMem hs, mul_zero, tsum_zero]
    _ ≤ rho * μ S := lintegral_indicator_const_le S rho
    _ ≤ rho * 1 := by
      exact mul_le_mul_right ((measure_mono (Set.subset_univ S)).trans_eq measure_univ) rho
    _ = rho := mul_one rho

open Algsuperdiff.Process.ContinuousPath in
/-- Reduce the terminal exit transform to the accumulated hit-then-exit
cycles, using the given pathwise comparison for all finite terminal exits. -/
theorem exit_lintegral_hitExit_chain
    (hM : IsStrongMarkovPathFamily L K)
    (V V' : ℕ → Set (Vec d)) (hV : ∀ i, MeasurableSet (V i))
    (hclosed : IsClosed (⋃ i, V i)) (hopen : ∀ i, IsOpen (V' i))
    (U : Set (Vec d)) (lam : ℝ) (hlam : 0 ≤ lam) (q : ℝ≥0∞) (hq : q ≠ ⊤)
    (hone : ∀ i, ∀ z ∈ V i, ∫⁻ w, discountedStoppingWeight lam (ContinuousPath.exitTime (V' i)) w
      ∂(L z).toMeasure ≤ q)
    (N : ℕ) (x : Vec d)
    (hcover : ∀ᵐ w ∂(L x).toMeasure, ContinuousPath.exitTime U w < ⊤ →
      iteratedStoppingTime (hitExitTime V V') N w ≤ ContinuousPath.exitTime U w) :
    ∫⁻ w, discountedStoppingWeight lam (ContinuousPath.exitTime U) w ∂(L x).toMeasure ≤ q ^ N := by
  let sigma := hitExitTime V V'
  calc
    (∫⁻ omega, ({omega | ContinuousPath.exitTime U omega < ⊤} : Set _).indicator
        (fun omega ↦ ENNReal.ofReal
          (Real.exp (-lam * (ContinuousPath.exitTime U omega).toReal))) omega
        ∂(L x).toMeasure) ≤
        ∫⁻ omega, iteratedStoppingWeight lam sigma N omega
          ∂(L x).toMeasure := by
      refine lintegral_mono_ae ?_
      filter_upwards [hcover] with omega hcov
      by_cases hexit : ContinuousPath.exitTime U omega < ⊤
      · have hmem : omega ∈ {omega | ContinuousPath.exitTime U omega < ⊤} := hexit
        rw [Set.indicator_of_mem hmem,
          iteratedStoppingWeight_eq_discountedStoppingWeight]
        have hchain : iteratedStoppingTime sigma N omega < ⊤ :=
          lt_of_le_of_lt (hcov hexit) hexit
        have hchainMem :
            omega ∈ {omega | iteratedStoppingTime sigma N omega < ⊤} := hchain
        rw [discountedStoppingWeight, Set.indicator_of_mem hchainMem]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hreal :
            (iteratedStoppingTime sigma N omega).toReal ≤
              (ContinuousPath.exitTime U omega).toReal :=
          ENNReal.toReal_mono (ne_of_lt hexit) (hcov hexit)
        exact mul_le_mul_of_nonpos_left hreal (neg_nonpos.mpr hlam)
      · have hmem : omega ∉ {omega | ContinuousPath.exitTime U omega < ⊤} := hexit
        rw [Set.indicator_of_notMem hmem]
        exact zero_le
    _ ≤ q ^ N := exit_lintegral_iteratedStoppingWeight_le hM sigma
      (isStoppingTime_hitExitTime V V' hV hclosed hopen) lam q hq
      (exit_lintegral_discountedStoppingWeight_hitExitTime_le hM V V' hV hclosed hopen lam hlam q hone)
      N x

end SpontaneousStochasticity.Goodexit
