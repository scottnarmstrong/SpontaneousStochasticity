module

public import SpontaneousStochasticity.Interfaces.Coverage.Dilation
import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.TailsTheorem.Carrier
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # A single deterministic subsequence for all positive times and both signs -/

public section

namespace SpontaneousStochasticity.Coverage

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess.Semigroup MeasureTheory Set
open scoped ENNReal NNReal Topology

private theorem dilation_select_indices {a : ℕ → ℕ → ℝ}
    (h : ∀ n, Tendsto (a n) atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ n, a n (m n) ≤ ((1 : ℝ) / 2) ^ n := by
  have hb (n : ℕ) : 0 < ((1 : ℝ) / 2) ^ n := pow_pos (by norm_num) _
  have hN (n : ℕ) : ∃ N, ∀ k ≥ N, a n k < ((1 : ℝ) / 2) ^ n :=
    eventually_atTop.1 ((tendsto_order.1 (h n)).2 _ (hb n))
  choose N hN using hN
  let m : ℕ → ℕ := Nat.rec (N 0) (fun n k => max (k + 1) (N (n + 1)))
  have hstep (n : ℕ) : m (n + 1) = max (m n + 1) (N (n + 1)) := rfl
  have hbound (n : ℕ) : N n ≤ m n := by
    cases n with
    | zero => exact le_rfl
    | succ n => rw [hstep]; exact le_max_right _ _
  refine ⟨m, strictMono_nat_of_lt_succ fun n => ?_, fun n => (hN n _ (hbound n)).le⟩
  rw [hstep]
  exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)

private theorem dilation_summable_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {loss : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (loss n))
    (hInt : ∀ n, Integrable (loss n) μ) (hnn : ∀ n j, 0 ≤ loss n j)
    (hsmall : ∀ n, (∫ j, loss n j ∂μ) ≤ ((1 : ℝ) / 2) ^ n) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ j ∂μ, j ∈ G) ∧
      ∀ j ∈ G, Tendsto (fun n => loss n j) atTop (𝓝 0) := by
  let X (n : ℕ) (j : Ω) := ENNReal.ofReal (loss n j)
  have hX (n : ℕ) : Measurable (X n) := (hm n).ennreal_ofReal
  let G := {j | ∑' n, X n j < ∞}
  have hG : MeasurableSet G := measurableSet_lt (Measurable.tsum hX) measurable_const
  have hsum : (∫⁻ j, ∑' n, X n j ∂μ) < ∞ := by
    rw [lintegral_tsum (fun n => (hX n).aemeasurable)]
    calc
      (∑' n, ∫⁻ j, X n j ∂μ) ≤ ∑' n, ENNReal.ofReal (((1 : ℝ) / 2) ^ n) := by
        apply ENNReal.tsum_le_tsum
        intro n
        change (∫⁻ j, ENNReal.ofReal (loss n j) ∂μ) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal (hInt n) (ae_of_all _ (hnn n))]
        exact ENNReal.ofReal_le_ofReal (hsmall n)
      _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => pow_nonneg (by norm_num) _)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
        exact ENNReal.ofReal_lt_top
  refine ⟨G, hG, ae_lt_top (Measurable.tsum hX) hsum.ne, ?_⟩
  intro j hj
  have hj' : ∑' n, X n j < ∞ := hj
  have h := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hj'.ne
  have he (n : ℕ) : (X n j).toReal = loss n j := ENNReal.toReal_ofReal (hnn n j)
  simpa only [Function.comp_def, he, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

private theorem dilation_loss_time_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : StronglyContinuousContractionSemigroup E) (g : E) {s t : ℝ≥0} (hst : s ≤ t) :
    1 - ‖S s g‖ ^ 2 ≤ 1 - ‖S t g‖ ^ 2 := by
  have hn : ‖S t g‖ ≤ ‖S s g‖ := by
    calc
      ‖S t g‖ = ‖S (t - s) (S s g)‖ := by rw [← S.add_apply, tsub_add_cancel_of_le hst]
      _ ≤ ‖S s g‖ := S.norm_apply_le _ _
  exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) _

/-- At time n + 1, keep a dyadically small mean loss. Tonelli gives
almost-sure vanishing on the subsequence, and contraction extends it
to every fixed finite time on the same event. -/
theorem dilation_subsequence {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) {A : Set (ShellSequence d)}
    (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
    (S : A → StronglyContinuousContractionSemigroup
      (Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))))
    (F : ℕ → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (hFn : ∀ m, ‖F m‖ = 1)
    (hmeas : ∀ (t : ℝ≥0) (m : ℕ), Measurable (fun j => ‖S j t (F m)‖ ^ 2))
    (hInt : ∀ (t : ℝ≥0) (m : ℕ), Integrable (fun j => 1 - ‖S j t (F m)‖ ^ 2)
      (P.toMeasure.comap (Subtype.val : A → ShellSequence d)))
    (hmean : ∀ (t : ℝ≥0), 0 < t →
      Tendsto (fun m => ∫ j, 1 - ‖S j t (F m)‖ ^ 2 ∂P.toMeasure.comap Subtype.val) atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      ∃ B : Set (ShellSequence d), B ⊆ A ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ flow : A, (flow.1 = j ∨ flow.1 = ShellField.negateSequence j) →
          ∀ (t : ℝ≥0), 0 < t → Tendsto (fun n => ‖S flow t (F (m n))‖) atTop (𝓝 1) := by
  let μ := P.toMeasure.comap (Subtype.val : A → ShellSequence d)
  let time (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1
  have htime (n : ℕ) : 0 < time n := by
    unfold time
    positivity
  have hn (t : ℝ≥0) (m : ℕ) (j : A) : ‖S j t (F m)‖ ≤ 1 :=
    ((S j).norm_apply_le t (F m)).trans_eq (hFn m)
  obtain ⟨m, hm, hsmall⟩ := dilation_select_indices fun n => hmean (time n) (htime n)
  obtain ⟨G, hG, hGae, hGlim⟩ := dilation_summable_event
    (μ := μ) (loss := fun n j => 1 - ‖S j (time n) (F (m n))‖ ^ 2)
    (fun n => measurable_const.sub (hmeas (time n) (m n)))
    (fun n => hInt (time n) (m n))
    (fun n j => sub_nonneg.mpr (by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hn (time n) (m n) j) 2))
    hsmall
  let C := (Subtype.val : A → ShellSequence d) '' G
  have hC : MeasurableSet C := (MeasurableEmbedding.subtype_coe hA).measurableSet_image' hG
  have hCae : ∀ᵐ j ∂P.toMeasure, j ∈ C := by
    rw [← TailsTheorem.tails_full_subtype_map P hA hfull]
    exact (ae_map_iff measurable_subtype_coe.aemeasurable hC).2
      (hGae.mono fun j hj => ⟨j, hj, rfl⟩)
  let B := C ∩ ShellField.negateSequence ⁻¹' C
  have hB : MeasurableSet B := hC.inter (hC.preimage (Shell.measurePreserving_negate hP).measurable)
  have hBae : ∀ᵐ j ∂P.toMeasure, j ∈ B :=
    hCae.and ((Shell.measurePreserving_negate hP).quasiMeasurePreserving.ae hCae)
  refine ⟨m, hm, B, fun _ hj => ?_, hB, (mem_ae_iff_prob_eq_one hB).mp hBae, ?_⟩
  · obtain ⟨j, _, rfl⟩ := hj.1
    exact j.2
  intro j hj flow hflow t _
  have hfC : flow.1 ∈ C := hflow.elim (fun h => h.symm ▸ hj.1) (fun h => h.symm ▸ hj.2)
  obtain ⟨k, hk, he⟩ := hfC
  have hfG : flow ∈ G := (Subtype.ext he : k = flow) ▸ hk
  have hlim := hGlim flow hfG
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hevent : ∀ᶠ n in atTop, t ≤ time n := by
    filter_upwards [eventually_ge_atTop N] with n hn'
    exact hN.trans ((Nat.cast_le.mpr hn').trans (le_add_of_nonneg_right zero_le_one))
  have hdiff : Tendsto (fun n => 1 - ‖S flow t (F (m n))‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun n => sub_nonneg.mpr (hn t (m n) flow)
    · filter_upwards [hevent] with n htn
      have hb := dilation_loss_time_mono (S flow) (F (m n)) htn
      have hu := hn t (m n) flow
      have hnon := norm_nonneg (S flow t (F (m n)))
      have hp := mul_nonneg hnon (sub_nonneg.mpr hu)
      exact (show 1 - ‖S flow t (F (m n))‖ ≤ 1 - ‖S flow t (F (m n))‖ ^ 2 by
        nlinarith only [hp]).trans hb
  simpa only [sub_sub_cancel, sub_zero] using hdiff.const_sub (1 : ℝ)

end SpontaneousStochasticity.Coverage
