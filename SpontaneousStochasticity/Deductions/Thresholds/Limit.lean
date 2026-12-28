module

public import SpontaneousStochasticity.Deductions.Thresholds.Common
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Exitlimit.Centered
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Centered thresholds and displacement in the inviscid limit -/

public section

namespace SpontaneousStochasticity.Deductions.Thresholds

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support Algsuperdiff.Section4.Support
open Homogenization MarkovProcess MeasureTheory Set PathResults Gauss Viscous
open scoped ENNReal NNReal

noncomputable section

open Interfaces.Event Interfaces.Exitlimit Filter
open scoped Topology

/-- Lemma 9.4 at the centered restriction of the translated threshold. -/
@[expose] def limitBounds {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hg : 0 < γ ∧ γ ≤ 1/32) (hP : ShellLaw d γ cstar P) (p : ExitParameters) (c : ℝ) : Prop :=
  let S := threshold hP p
  ∀ (viscous : OmegaReg d γ → Ioi (0 : ℝ) → Vec d → PathLaw d),
        (∀ j ν, IsViscousPathFamily hg j ν (viscous j ν)) →
        ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d γ)
          (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L),
          let S₀ := fun (m : ℤ) (l : ℕ+) => S (Cellprob.cellDyadicViscosity l.val) m 0
          (∀ m l, S₀ m l = Interfaces.Event.centeredDyadicExitThreshold
            P hP p.delta p.reg p.injection p.tolerance m l) ∧
          P.toMeasure {j | j ∈ A ∧ ∀ m l, S₀ m l j < ⊤} = 1 ∧
          (∀ hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L),
            let avg := annealedPathLaw P hL.2.1 hL.2.2.1 L hMeas
            ∀ (m : ℤ) (t : ℝ≥0), 0 < t →
              let scaledTime := Real.toNNReal (Real.rpow 3 ((2 - γ) * (m : ℝ)) * t)
              avg.toMeasure.map (fun w => w scaledTime) =
                avg.toMeasure.map (fun w => ((3 : ℝ) ^ m) • w t)) ∧
          ∀ (j : A) (m : ℤ) (t : ℝ≥0), 0 < t →
              let b := Interfaces.Exitlimit.inviscidExitExponent cstar γ m t
              Interfaces.Event.limitThresholdLiminf S₀ m j.1 < ENNReal.ofReal b →
              ∀ x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ (m - 1)), ∀ (negative : Bool),
                let j' : A := if negative then ⟨ShellField.negateSequence j.1, (hL.1 j.1).2 j.2⟩ else j
                (L j' x).toMeasure
                  {w | ∃ s : ℝ≥0, s ≤ t ∧ Real.sqrt d * (3 : ℝ) ^ m < euclideanNorm (w s - x)} ≤
                    ENNReal.ofReal (Real.exp (-c * b))

private theorem dyadic_tendsto_zero :
    Tendsto (fun l : ℕ+ => (Cellprob.cellDyadicViscosity l.val).1) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp
      tendsto_PNat_val_atTop_atTop)

private theorem isOpen_centered_displacement {d : ℕ} (x : Vec d) (r : ℝ) (t : ℝ≥0) :
    IsOpen {w : ContinuousPath (Vec d) | ∃ s : ℝ≥0, s ≤ t ∧ r < euclideanNorm (w s - x)} := by
  have hn : Continuous (euclideanNorm : Vec d → ℝ) := by
    rw [show (euclideanNorm : Vec d → ℝ) =
      fun v => ‖(HilbertVec.continuousLinearEquivVec d).symm v‖ from
        funext euclideanNorm_eq_norm_ofVec]
    exact (HilbertVec.continuousLinearEquivVec d).symm.continuous.norm
  rw [show {w : ContinuousPath (Vec d) | ∃ s : ℝ≥0, s ≤ t ∧ r < euclideanNorm (w s - x)} =
      ⋃ s : Iic t, {w | r < euclideanNorm (w s.val - x)} by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨s, hs, hw⟩ => ⟨⟨s, hs⟩, hw⟩, fun ⟨s, hw⟩ => ⟨s, s.2, hw⟩⟩]
  exact isOpen_iUnion fun s =>
    isOpen_lt continuous_const (hn.comp ((ContinuousPath.continuous_eval s.val).sub continuous_const))

private theorem tendsto_centered_viscous_laws {d : ℕ} {gamma : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)}
    {viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d}
    {A : Set (ShellSequence d)} {hAreg : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P viscous A hAreg L) (j : A) (x : Vec d) :
    Tendsto (fun l : ℕ+ => viscous ⟨j.1, hAreg j.2⟩ (Cellprob.cellDyadicViscosity l.val) x)
      atTop (𝓝 (L j x)) := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  have hDist : Tendsto (fun l : ℕ+ => LevyProkhorov.ofMeasure
      (viscous ⟨j.1, hAreg j.2⟩ (Cellprob.cellDyadicViscosity l.val) x))
      atTop (𝓝 (LevyProkhorov.ofMeasure (L j x))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := hL.2.2.2 j {x} isCompact_singleton ε hε
    filter_upwards [dyadic_tendsto_zero.eventually_lt_const hδ] with l hl
    exact h (Cellprob.cellDyadicViscosity l.val) hl x (mem_singleton x)
  exact LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hDist

/-- Lemma 9.4. The finite centered event supplies both signed estimates
at each dyadic viscosity, including the subsequence selected by the lower limit. -/
theorem limit {d : ℕ} {hd : 2 ≤ d} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    {hg : 0 < γ ∧ γ ≤ 1/32} {hP : ShellLaw d γ cstar P} {p : ExitParameters} {c C : ℝ}
    (hv : viscousBounds hd hg hP p c C) (hLive : viscousLawsStmt)
    (hScale : ∀ (viscous : OmegaReg d γ → Ioi (0 : ℝ) → Vec d → PathLaw d),
        (∀ j ν, IsViscousPathFamily hg j ν (viscous j ν)) →
        ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d γ)
          (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L),
          ∀ hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L),
            let avg := annealedPathLaw P hL.2.1 hL.2.2.1 L hMeas
            ∀ (m : ℤ) (t : ℝ≥0), 0 < t →
              let scaledTime := Real.toNNReal (Real.rpow 3 ((2 - γ) * (m : ℝ)) * t)
              avg.toMeasure.map (fun w => w scaledTime) =
                avg.toMeasure.map (fun w => ((3 : ℝ) ^ m) • w t)) :
    limitBounds hg hP p c := by
  intro viscous hvisc A hAreg L hL S
  let D := fun (m : ℤ) (l : ℕ+) => OmegaReg d γ
  have hD (m : ℤ) (l : ℕ+) : isCenteredExitEvent hd hg cstar c P m l (S m l) (D m l) := by
    let ν := Cellprob.cellDyadicViscosity l.val
    obtain ⟨_, _, _, _, _, _, hp⟩ := hv ν m 0
    refine ⟨Model.omegaReg_measurableSet γ, Model.omegaReg_measure_eq_one P hP,
      Subset.rfl, ?_⟩
    intro j neg sample signed t ht b hbound
    exact hp sample (hbound.trans_lt ENNReal.ofReal_lt_top) neg _
      (((hLive.2 d hd γ hg ν).2 signed).1) t ht hbound
  refine ⟨?_, ?_, hScale viscous hvisc A hAreg L hL, ?_⟩
  · intro m l
    funext j
    have hz : ShellField.translateSequence 0 j = j := funext fun _ => ShellField.translate_zero _
    unfold S threshold exitDepth Goodexit.translatedExitDepth centeredDyadicExitThreshold
    rw [hz]
  · have hf (m : ℤ) (l : ℕ+) : ∀ᵐ j ∂P.toMeasure, S m l j < ⊤ := by
      have hm := (hv (Cellprob.cellDyadicViscosity l.val) m 0).1
      filter_upwards [(mem_ae_iff_prob_eq_one ((Model.omegaReg_measurableSet γ).inter
        (measurableSet_lt hm measurable_const))).2
        (hv (Cellprob.cellDyadicViscosity l.val) m 0).2.2.1] with j hj
      exact hj.2
    apply (mem_ae_iff_prob_eq_one (hL.2.1.inter
      (show MeasurableSet {j | ∀ m l, S m l j < ⊤} by
        simp only [ofPred_forall]
        exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun l =>
          measurableSet_lt (hv _ m 0).1 measurable_const))).1
    exact inter_mem ((mem_ae_iff_prob_eq_one hL.2.1).2 hL.2.2.1)
      (ae_all_iff.mpr fun m => ae_all_iff.mpr (hf m))
  intro j m t ht b hb x hx negative j'
  have hj : j.1 ∈ ⋂ n : ℤ, ⋂ l : ℕ+, D n l := by
    refine mem_iInter.mpr fun n => mem_iInter.mpr fun l => hAreg j.2
  have hf := Exitlimit.frequently_centered_dyadic_exit hd hg hD hj (hAreg j.2) m ht hb
  obtain ⟨ls, hls, hl⟩ := exists_seq_forall_of_frequently hf
  let G : Set (ContinuousPath (Vec d)) :=
    {w | ∃ s : ℝ≥0, s ≤ t ∧ Real.sqrt d * (3 : ℝ) ^ m < euclideanNorm (w s - x)}
  let Q : ℕ → PathLaw d :=
    fun n => viscous ⟨j'.1, hAreg j'.2⟩ (Cellprob.cellDyadicViscosity (ls n).val) x
  have hQ : Tendsto Q atTop (𝓝 (L j' x)) :=
    (tendsto_centered_viscous_laws hL j' x).comp hls
  have hbound (n : ℕ) : (Q n).toMeasure G ≤ ENNReal.ofReal (Real.exp (-c * b)) := by
    have he := Viscous.isViscousPathFamily_unique hd (hvisc ⟨j'.1, hAreg j'.2⟩ _)
      (((hLive.2 d hd _ hg (Cellprob.cellDyadicViscosity (ls n).val)).2 ⟨j'.1, hAreg j'.2⟩).1)
    change (viscous ⟨j'.1, hAreg j'.2⟩ (Cellprob.cellDyadicViscosity (ls n).val) x).toMeasure G ≤ _
    rw [he]
    cases negative
    · exact ((hl n).2.2 false x hx).2
    · exact ((hl n).2.2 true x hx).2
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ
    (isOpen_centered_displacement x _ t)).trans ?_
  simpa only [liminf_const] using
    (liminf_le_liminf (Eventually.of_forall hbound) :
      liminf (fun n => (Q n).toMeasure G) atTop ≤
        liminf (fun _ : ℕ => ENNReal.ofReal (Real.exp (-c * b))) atTop)
