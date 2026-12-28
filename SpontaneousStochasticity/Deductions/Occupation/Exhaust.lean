module

public import SpontaneousStochasticity.Stopped.Occupation
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
import SpontaneousStochasticity.Energyform.CubeLimits
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Measure.Regular

/-! # Exhaustion of the discounted occupation in Proposition 2.9 -/

public section

namespace SpontaneousStochasticity.Deductions.Occupation

open Homogenization MarkovProcess MeasureTheory Set Filter TopologicalSpace Stopped Viscous
open scoped ENNReal NNReal Topology

variable {d : ℕ}

local notation "Path" => ContinuousPath (Vec d)

/-- Continuous unit cutoffs supported inside an open set eventually equal one at each point. -/
theorem cutoffs {U : Set (Vec d)} (hU : IsOpen U) :
    ∃ f : ℕ → C(Vec d, ℝ), (∀ n, HasCompactSupport (f n) ∧ tsupport (f n) ⊆ U ∧
      ∀ y, f n y ∈ Icc (0 : ℝ) 1) ∧ ∀ y ∈ U, ∀ᶠ n in atTop, f n y = 1 := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  choose f hf hk hs hb using fun n =>
    exists_continuousMap_one_of_isCompact_subset_isOpen
      ((isCompact_compactCovering U n).image continuous_subtype_val) hU
      (Subtype.coe_image_subset _ _)
  refine ⟨f, fun n => ⟨hk n, hs n, hb n⟩, fun y hy => ?_⟩
  obtain ⟨k, h⟩ := exists_mem_compactCovering (⟨y, hy⟩ : U)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact hf n ⟨⟨y, hy⟩, compactCovering_subset U hn h, rfl⟩

private theorem eventually_alive (w : Path) (t : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, (t : ℝ≥0∞) <
      ContinuousPath.exitTime (triadicCube d ⟨n+1, Nat.succ_pos n⟩) w := by
  have heq : Iic t = Icc 0 t := by ext s; simp
  have hc : IsCompact (w '' Iic t) := heq ▸ isCompact_Icc.image w.continuous
  filter_upwards [Energyform.eventually_subset_energyform_triadicCube hc] with n hn
  rw [← not_le, ContinuousPath.exitTime_le_iff_mem_hitsSetBy _ (triadicCube d ⟨n+1, Nat.succ_pos n⟩).isOpen t w]
  rintro ⟨s, hs⟩
  exact hs (hn ⟨s, s.property, rfl⟩)

private theorem fatou_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {g : ℕ → α → ℝ≥0∞} (hg : ∀ i, AEMeasurable (g i) μ)
    (h : ∀ a, f a ≤ liminf (fun n => g n a) atTop) :
    ∫⁻ a, f a ∂μ ≤ liminf (fun n => ∫⁻ a, g n a ∂μ) atTop := by
  exact le_trans (lintegral_mono h) (lintegral_liminf_le' hg)

/-- Exhaustion by cubes removes the killing for every continuous path. -/
theorem exhaust (μ : Measure Path) (x : Vec d) (Z : Set (Vec d))
    (h : ∀ M : ℕ+, x ∈ triadicCube d M →
      (∫⁻ w, ENNReal.ofReal (occupationIntegral (triadicCube d M) 1
        (Z.indicator (fun _ => 1)) w) ∂μ) = 0)
    (hZ : MeasurableSet Z) :
    (∫⁻ w, (∫⁻ t in Ici (0 : ℝ),
      ENNReal.ofReal (Real.exp (-t)) * Z.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal))
      ∂μ) = 0 := by
  let Q (n : ℕ) := triadicCube d ⟨n+1, Nat.succ_pos n⟩
  let f := Z.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hZ
  let g (n : ℕ) (w : Path) := ENNReal.ofReal (occupationIntegral (Q n) 1 f w)
  have hz : ∀ᶠ n in atTop, (∫⁻ w, g n w ∂μ) = 0 := by
    filter_upwards [Energyform.eventually_subset_energyform_triadicCube
      (isCompact_singleton (x := x))] with n hn
    exact h _ (hn (mem_singleton x))
  apply le_bot_iff.mp
  refine (fatou_le (g := g)
    (fun n => (measurable_occupationIntegral_stopped (Q n).isOpen 1 hf).ennreal_ofReal.aemeasurable) ?_).trans
    (le_of_eq ((liminf_congr hz).trans tendsto_const_nhds.liminf_eq))
  intro w
  let G (n : ℕ) (t : ℝ) := Real.exp (-1 * t) * stoppedObservation (Q n) f t.toNNReal w
  have hi (n : ℕ) : IntegrableOn (G n) (Ici 0) :=
    integrable_stopped_discount (Q n).isOpen one_pos hf zero_le_one
      (fun y => by simp [f, indicator]; split <;> simp) w
  have he (n : ℕ) : g n w = ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (G n t) := by
    unfold g
    rw [occupationIntegral_eq_stoppedObservation]
    apply ofReal_integral_eq_lintegral_ofReal (hi n)
    exact Eventually.of_forall fun t => by
      simp only [G, stoppedObservation, f, indicator]
      split_ifs <;> positivity
  simp_rw [he]
  apply fatou_le (g := fun n t => ENNReal.ofReal (G n t))
    (fun n => (hi n).aemeasurable.ennreal_ofReal)
  intro t
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [eventually_alive w t.toNNReal] with n hn
  change (↑t.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime (Q n) w at hn
  by_cases ht : w t.toNNReal ∈ Z <;> simp [G, stoppedObservation, hn, f, ht]

/-- Proposition 2.9(ii). Open approximation and continuous cutoffs reduce
killed null occupation to the small-volume bound on continuous tests. -/
theorem killed_null (μ : Measure Path) [IsProbabilityMeasure μ] (Q : Opens (Vec d))
    (Z : Set (Vec d)) (hZ : MeasurableSet Z) (hz : volume Z = 0)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ U : Set (Vec d), IsOpen U → U ⊆ Q → volume U ≤ δ →
      ∀ f : C(Vec d, ℝ), HasCompactSupport f → tsupport f ⊆ U →
        (∀ y, f y ∈ Icc (0 : ℝ) 1) →
        (∫ w, occupationIntegral Q 1 f w ∂μ) ≤ ε) :
    (∫⁻ w, ENNReal.ofReal (occupationIntegral Q 1 (Z.indicator (fun _ => 1)) w) ∂μ) = 0 := by
  apply le_bot_iff.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  obtain ⟨ε, _, hε, hεb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
  obtain ⟨δ, hd, hs⟩ := h ε (ENNReal.ofReal_pos.mp hε)
  obtain ⟨V, hv, ho, hm⟩ := Z.exists_isOpen_lt_of_lt δ (by rwa [hz])
  let U := V ∩ (Q : Set (Vec d))
  have hu := ho.inter Q.isOpen
  obtain ⟨f, hf, he⟩ := cutoffs hu
  let g (n : ℕ) := occupationIntegral Q 1 (f n)
  have hg (n : ℕ) : Measurable (g n) :=
    measurable_occupationIntegral_stopped Q.isOpen 1 (f n).continuous.measurable
  have hn (n : ℕ) (y : Vec d) : ‖f n y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg ((hf n).2.2 y).1]
    exact ((hf n).2.2 y).2
  have hp (n : ℕ) (w : Path) : 0 ≤ g n w := by
    apply setIntegral_nonneg
    · exact measurableSet_Ici.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    · exact fun t _ => mul_nonneg (Real.exp_pos _).le ((hf n).2.2 _).1
  have hle (n : ℕ) : (∫⁻ w, ENNReal.ofReal (g n w) ∂μ) ≤ ENNReal.ofReal ε := by
    have hi : Integrable (g n) μ := Integrable.of_bound (hg n).aestronglyMeasurable _
      (Eventually.of_forall (norm_occupationIntegral_stopped_le one_pos zero_le_one (hn n)))
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hp n))]
    exact ENNReal.ofReal_le_ofReal (hs U hu inter_subset_right
      ((measure_mono inter_subset_left).trans hm.le) (f n) (hf n).1 (hf n).2.1 (hf n).2.2)
  refine (fatou_le (g := fun n w => ENNReal.ofReal (g n w))
    (fun n => (hg n).ennreal_ofReal.aemeasurable) ?_).trans
    ((liminf_le_limsup).trans ((limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall hle)).trans hεb.le))
  intro w
  let D := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w}
  have hmD : MeasurableSet D :=
    measurableSet_Ici.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  let F (a : Vec d → ℝ) (t : ℝ) := Real.exp (-1 * t) * a (w t.toNNReal)
  have hi (a : Vec d → ℝ) (ha : Measurable a) (ha' : ∀ y, ‖a y‖ ≤ 1) :
      IntegrableOn (F a) D := by
    apply ((integrableOn_stopped_discount_exp one_pos).mono_set
      (show D ⊆ Ici 0 from inter_subset_left)).mono'
    · exact (measurable_const.mul measurable_id).exp.aestronglyMeasurable.mul
        (ha.comp (w.continuous.measurable.comp measurable_real_toNNReal)).aestronglyMeasurable
    · exact Eventually.of_forall fun t => by
        simp only [F, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (ha' _)
  let a := Z.indicator (fun _ => (1 : ℝ))
  have ha := hi a (measurable_const.indicator hZ) (fun y => by simp [a, indicator]; split <;> simp)
  have heq (n : ℕ) : ENNReal.ofReal (g n w) = ∫⁻ t in D, ENNReal.ofReal (F (f n) t) :=
    ofReal_integral_eq_lintegral_ofReal (hi _ (f n).continuous.measurable (hn n))
      (Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le ((hf n).2.2 _).1)
  simp_rw [heq]
  change ENNReal.ofReal (∫ t in D, F a t) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal ha (Eventually.of_forall fun t => by
    simp only [F, a, indicator]; split <;> positivity)]
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le'
    (f := fun n t => ENNReal.ofReal (F (f n) t))
    (fun n => (hi _ (f n).continuous.measurable (hn n)).aemeasurable.ennreal_ofReal))
  filter_upwards [ae_restrict_mem hmD] with t ht
  apply le_liminf_of_le (by isBoundedDefault)
  by_cases htZ : w t.toNNReal ∈ Z
  · have htQ := ContinuousPath.mem_of_lt_exitTime (Q : Set (Vec d)) w t.toNNReal
      ht.2
    filter_upwards [he _ ⟨hv htZ, htQ⟩] with n hn'
    simp [F, a, htZ, hn']
  · simp [F, a, htZ]

end SpontaneousStochasticity.Deductions.Occupation
