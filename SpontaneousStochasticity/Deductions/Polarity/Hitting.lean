module

public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
public import SpontaneousStochasticity.Interfaces.Markov
import SpontaneousStochasticity.PathModulus.BallInvariance
import SpontaneousStochasticity.PathModulus.PolarityTransfer
import SpontaneousStochasticity.PathModulus.HolderFromLog
import SpontaneousStochasticity.Viscous.Data.Freezing

/-! # The deterministic time mesh and positive-time polarity -/

public section

namespace SpontaneousStochasticity.Deductions.Polarity

open Filter Homogenization Homogenization.Book.Ch02 MarkovProcess MeasureTheory Set
open PathModulus
open scoped ENNReal NNReal Topology

/-- A Hölder bound on the horizon with a prescribed nonnegative constant. -/
@[expose] def holderPaths {d : ℕ} (T : ℝ≥0) (α H : ℝ) : Set (ContinuousPath (Vec d)) :=
  {w | ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
    vecNorm (w t - w s) ≤ H * ((t : ℝ) - (s : ℝ)) ^ α}

private theorem hit_subset_mesh {d : ℕ} (y : Vec d) (T : ℝ≥0) {h : ℝ≥0}
    (hh : 0 < h) {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H) :
    ContinuousPath.hitsSetBy T {y} ∩ holderPaths T α H ⊆
      ⋃ i : Fin (⌊(T : ℝ) / (h : ℝ)⌋₊ + 1),
        {w : ContinuousPath (Vec d) | w ((i.val : ℝ≥0) * h) ∈
          Metric.ball y ((H + 1) * (h : ℝ) ^ α)} := by
  rintro w ⟨⟨t, ht⟩, hw⟩
  have hh' : 0 < (h : ℝ) := NNReal.coe_pos.mpr hh
  let i : Fin (⌊(T : ℝ) / (h : ℝ)⌋₊ + 1) :=
    ⟨⌊(t.1 : ℝ) / (h : ℝ)⌋₊, Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr t.2) h.2))⟩
  let s := (i.val : ℝ≥0) * h
  have hs : (s : ℝ) ≤ t.1 :=
    (le_div_iff₀ hh').mp (Nat.floor_le (div_nonneg t.1.2 h.2))
  have hgap : (t.1 : ℝ) - s ≤ h := by
    have hu := (div_lt_iff₀ hh').mp (Nat.lt_floor_add_one (a := (t.1 : ℝ) / (h : ℝ)))
    change (t.1 : ℝ) < ((i.val : ℝ) + 1) * (h : ℝ) at hu
    change (t.1 : ℝ) - (i.val : ℝ) * (h : ℝ) ≤ h
    linarith only [hu]
  have hwy : w t.1 = y := ht
  have hdist : dist (w s) y ≤ H * (h : ℝ) ^ α := by
    rw [← hwy, dist_comm, dist_eq_norm]
    refine (norm_le_euclideanNorm _).trans ?_
    rw [← Viscous.viscous_vecNorm_eq_euclideanNorm]
    exact (hw s t.1 (NNReal.coe_le_coe.mp hs) t.2).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hs) hgap hα) hH)
  have hstrict : H * (h : ℝ) ^ α < (H + 1) * (h : ℝ) ^ α :=
    mul_lt_mul_of_pos_right (lt_add_one H) (Real.rpow_pos_of_pos hh' _)
  exact mem_iUnion.mpr ⟨i, hdist.trans_lt hstrict⟩

private theorem lintegral_mesh_bound {d : ℕ} {L R : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    (hInv : Interfaces.Markov.selectedLebesgueDuality L R) (y : Vec d) (T : ℝ≥0)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H) {h : ℝ≥0} (hh : 0 < h) (hh₁ : h ≤ 1) :
    (∫⁻ x, (L x).toMeasure (ContinuousPath.hitsSetBy T {y} ∩ holderPaths T α H)) ≤
      ENNReal.ofReal (((1 + (T : ℝ)) * (2 * (H + 1)) ^ d) * (h : ℝ) ^ (α * d - 1)) := by
  let I := Fin (⌊(T : ℝ) / (h : ℝ)⌋₊ + 1)
  let r := (H + 1) * (h : ℝ) ^ α
  let E (i : I) := {w : ContinuousPath (Vec d) | w ((i.val : ℝ≥0) * h) ∈ Metric.ball y r}
  have hr : 0 < r := by dsimp [r]; positivity
  have hE (i : I) : MeasurableSet (E i) :=
    (ContinuousPath.continuous_eval _).measurable Metric.isOpen_ball.measurableSet
  have hm (i : I) : Measurable (fun x => (L x).toMeasure (E i)) :=
    (Measure.measurable_coe (hE i)).comp (measurable_subtype_coe.comp hM.1)
  have hcard : ((Fintype.card I : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + (T : ℝ)) / h) := by
    rw [ENNReal.le_ofReal_iff_toReal_le (by simp) (by positivity)]
    simp only [I, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    have h₁ : 1 ≤ (1 : ℝ) / h := by
      apply (le_div_iff₀ (NNReal.coe_pos.mpr hh)).mpr
      rw [one_mul]
      exact_mod_cast hh₁
    rw [add_div, add_comm (1 / (h : ℝ))]
    exact add_le_add (Nat.floor_le (div_nonneg T.2 h.2)) h₁
  calc
    _ ≤ ∫⁻ x, ∑ i : I, (L x).toMeasure (E i) := lintegral_mono fun x =>
      (measure_mono (hit_subset_mesh y T hh hα hH)).trans (measure_iUnion_fintype_le _ _)
    _ = ∑ i : I, ∫⁻ x, (L x).toMeasure (E i) := lintegral_finsetSum _ (fun i _ => hm i)
    _ = ((Fintype.card I : ℕ) : ℝ≥0∞) * volume (Metric.ball y r) := by
      simp only [E, pathModulus_lintegral_ball_of_selected_invariance hM hInv,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((1 + (T : ℝ)) / h) * volume (Metric.ball y r) :=
      mul_le_mul' hcard le_rfl
    _ = _ := by
      rw [Real.volume_pi_ball y hr, Fintype.card_fin, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow : (((h : ℝ) ^ α) ^ d) = (h : ℝ) ^ (α * d) :=
        (Real.rpow_mul_natCast (x := (h : ℝ)) h.2 α d).symm
      rw [show 2 * r = (2 * (H + 1)) * (h : ℝ) ^ α by dsimp [r]; ring,
        mul_pow, hpow, Real.rpow_sub (NNReal.coe_pos.mpr hh), Real.rpow_one]
      ring

/-- The Hölder estimate and Lebesgue invariance force a point's finite-horizon
hitting probability to vanish at Lebesgue-almost every start. -/
theorem ae_pointHit_prob_eq_zero_of_mesh {d : ℕ} (hd : 2 ≤ d)
    {L R : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily L K) (hInv : Interfaces.Markov.selectedLebesgueDuality L R)
    (y : Vec d) (T : ℝ≥0) {α : ℝ} (hα : 1 / (d : ℝ) < α)
    (hHolder : ∀ x, ∀ᵐ w ∂(L x).toMeasure, ∃ H ≥ (0 : ℝ), w ∈ holderPaths T α H) :
    ∀ᵐ z ∂(volume : Measure (Vec d)), (L z).toMeasure (ContinuousPath.hitsSetBy T {y}) = 0 := by
  let E := ContinuousPath.hitsSetBy T ({y} : Set (Vec d))
  let G (n : ℕ) := E ∩ holderPaths T α n
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hα₀ : 0 < α := (one_div_pos.mpr hdpos).trans hα
  have hp : 0 < α * d - 1 := sub_pos.mpr ((div_lt_iff₀ hdpos).mp hα)
  have hzero (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Vec d)), (L x).toMeasure (G n) = 0 := by
    apply (lintegral_eq_zero_iff' ?_).mp
    · apply nonpos_iff_eq_zero.mp
      let D := (1 + (T : ℝ)) * (2 * ((n : ℝ) + 1)) ^ d
      have hh := (Real.continuousAt_rpow_const 0 (α * d - 1) (.inr hp.le)).tendsto
      rw [Real.zero_rpow hp.ne'] at hh
      have ht : Tendsto (fun h : ℝ => ENNReal.ofReal (D * h ^ (α * d - 1))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero, ENNReal.ofReal_zero] using
          (ENNReal.tendsto_ofReal (hh.const_mul D)).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with h hh
      have hh₀ : 0 < h := hh.1
      have hcoe : (h.toNNReal : ℝ) = h := Real.coe_toNNReal _ hh₀.le
      exact hcoe ▸ lintegral_mesh_bound hM hInv y T hα₀.le (Nat.cast_nonneg n)
        (Real.toNNReal_pos.mpr hh₀) (by exact_mod_cast (hcoe.trans_le hh.2))
    · have hclosed (H : ℝ) : IsClosed (holderPaths (d := d) T α H) := by
        have he : holderPaths (d := d) T α H =
            ⋂ (s : ℝ≥0) (t : ℝ≥0) (_ : s ≤ t) (_ : t ≤ T),
              {w : ContinuousPath (Vec d) | vecNorm (w t - w s) ≤ H * ((t : ℝ) - s) ^ α} := by
          ext w
          simp [holderPaths]
        rw [he]
        refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
          isClosed_iInter fun _ => ?_
        simp only [Viscous.viscous_vecNorm_eq_euclideanNorm, euclideanNorm_eq_norm_ofVec]
        exact isClosed_le (((HilbertVec.continuousLinearEquivVec d).symm.continuous.comp
          ((ContinuousPath.continuous_eval t).sub (ContinuousPath.continuous_eval s))).norm)
          continuous_const
      exact ((Measure.measurable_coe ((pathHitsSetBy_isClosed T isClosed_singleton).measurableSet.inter
        (hclosed n).measurableSet)).comp (measurable_subtype_coe.comp hM.1)).aemeasurable
  filter_upwards [eventually_countable_forall.mpr hzero] with x hx
  exact nonpos_iff_eq_zero.mp (by
    apply le_trans (measure_mono_ae (μ := (L x).toMeasure) (s := E) (t := ⋃ n, G n) ?_)
    · exact (measure_iUnion_null_iff.mpr hx).le
    · filter_upwards [hHolder x] with w hw hE
      obtain ⟨H, _, hH⟩ := hw
      obtain ⟨n, hn⟩ := exists_nat_ge H
      exact mem_iUnion.mpr ⟨n, hE, fun s t hst ht => (hH s t hst ht).trans
        (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) _))⟩)

/-- Proposition 2.9(iv) for one stream. Null occupation allows a deterministic
restart at arbitrarily small positive times outside the exceptional starts. -/
theorem polarity_of_holder {d : ℕ} (hd : 2 ≤ d)
    {L R : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily L K) (hInv : Interfaces.Markov.selectedLebesgueDuality L R)
    (hL : Continuous L) {α : ℝ} (hα : 1 / (d : ℝ) < α)
    (hHolder : ∀ T x, ∀ᵐ w ∂(L x).toMeasure, ∃ H ≥ (0 : ℝ), w ∈ holderPaths T α H)
    (x : Vec d)
    (hOcc : ∀ Z : Set (Vec d), MeasurableSet Z → volume Z = 0 →
      (∫⁻ w, (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
        Z.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal)) ∂(L x).toMeasure) = 0) :
    (∀ y : Vec d, (L x).toMeasure
      {w : ContinuousPath (Vec d) | ∃ t : ℝ≥0, 0 < t ∧ w t = y} = 0) ∧
    ∀ T : ℝ≥0, 0 < T →
      (∀ y : Vec d, (L x).toMeasure {w : ContinuousPath (Vec d) | w T = y} = 0) ∧
      ∀ v : C(Icc (0 : ℝ≥0) T, Vec d),
        (L x).toMeasure {w : ContinuousPath (Vec d) | ∀ t : Icc (0 : ℝ≥0) T, w t.1 = v t} = 0 := by
  have hAvoid (y : Vec d) (T : ℝ≥0) :
      (L x).toMeasure {w : ContinuousPath (Vec d) | ∃ t : ℝ≥0, 0 < t ∧ t ≤ T ∧ w t = y} = 0 := by
    let Z := {z : Vec d | 0 < (L z).toMeasure (ContinuousPath.hitsSetBy T {y})}
    have hZM : MeasurableSet Z :=
      measurableSet_lt measurable_const (pathHitsSetBy_measurable_prob hL T isClosed_singleton)
    have hZnull : volume Z = 0 := compl_mem_ae_iff.mp
      ((ae_pointHit_prob_eq_zero_of_mesh hd hM hInv y T hα (hHolder T)).mono
        fun z hz => not_lt_of_ge hz.le)
    exact measure_pointHit_positive_window_of_null_occupation hM x y T (hOcc Z hZM hZnull)
  have hPolar (y : Vec d) :
      (L x).toMeasure {w : ContinuousPath (Vec d) | ∃ t : ℝ≥0, 0 < t ∧ w t = y} = 0 := by
    let E (n : ℕ) := {w : ContinuousPath (Vec d) | ∃ t : ℝ≥0, 0 < t ∧ t ≤ (n : ℝ≥0) ∧ w t = y}
    apply measure_mono_null (t := ⋃ n, E n) _ (measure_iUnion_null_iff.mpr fun n => hAvoid y n)
    rintro w ⟨t, ht, hwy⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
    exact mem_iUnion.mpr ⟨n, t, ht, by exact_mod_cast hn, hwy⟩
  refine ⟨hPolar, fun T hT => ?_⟩
  have hTime (y : Vec d) : (L x).toMeasure {w : ContinuousPath (Vec d) | w T = y} = 0 :=
    nonpos_iff_eq_zero.mp ((measure_timeAtom_le_positiveHit (L x) y hT).trans_eq (hPolar y))
  exact ⟨hTime, fun v => nonpos_iff_eq_zero.mp
    ((measure_pathAtom_le_timeAtom (L x) T v).trans_eq (hTime _))⟩

/-- The logarithmic modulus implies a Hölder exponent strictly above the
reciprocal of the dimension. -/
theorem exists_polarity_exponent {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) :
    ∃ α : ℝ, 0 < α ∧ 1 / (d : ℝ) < α ∧ α < 1 / (2 - γ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₀ : (0 : ℝ) < 2 - γ := by linarith only [hg.2]
  have h₁ : 2 - γ < d := by linarith only [hg.1, hd']
  obtain ⟨α, ha, hb⟩ := exists_between (one_div_lt_one_div_of_lt h₀ h₁)
  exact ⟨α, (one_div_pos.mpr (h₀.trans h₁)).trans ha, ha, hb⟩

end SpontaneousStochasticity.Deductions.Polarity
