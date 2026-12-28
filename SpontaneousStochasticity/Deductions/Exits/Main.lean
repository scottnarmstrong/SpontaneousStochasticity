module

public import SpontaneousStochasticity.Deductions.Interfaces
public import SpontaneousStochasticity.PathResults.Interfaces.Scales
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
public import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Threshold.Smallness
import SpontaneousStochasticity.KBridge.Occupation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import Mathlib.Analysis.Convex.Integral

/-! # Laplace estimates for exits at vanishing viscosity -/
public section
namespace SpontaneousStochasticity.Deductions.Exits
open Homogenization MarkovProcess MeasureTheory Set Filter Viscous PathResults Interfaces.Tight
open Algsuperdiff.Process.ContinuousPath Algsuperdiff.Section5.Support
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
open Resolvent Interfaces.Closed
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato

variable {d : ℕ} {γ a : ℝ}

private def wt (Q : Set (Vec d)) (l : ℝ) (w : ContinuousPath (Vec d)) :=
  (discountedStoppingWeight l (ContinuousPath.exitTime Q) w).toReal

private lemma finiteWeight (Q : Set (Vec d)) (l : ℝ) (w : ContinuousPath (Vec d)) :
    discountedStoppingWeight l (ContinuousPath.exitTime Q) w < ⊤ := by
  unfold discountedStoppingWeight Set.indicator
  split_ifs <;> simp

private lemma integrableWeight (Q : Set (Vec d)) (ho : IsOpen Q) (hl : 0 ≤ a)
    (P : PathLaw d) : Integrable (wt Q a) P.toMeasure := by
  apply Integrable.of_bound
    (measurable_discountedStoppingWeight _ (ContinuousPath.isStoppingTime_exitTime Q ho)
      a).ennreal_toReal.aestronglyMeasurable 1
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  unfold discountedStoppingWeight Set.indicator
  split_ifs with h
  · rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hl) ENNReal.toReal_nonneg)
  simp

/-- Jensen's inequality transfers an exit estimate to a smaller discount. -/
private lemma jensen (Q : Set (Vec d)) (ho : IsOpen Q) (P : PathLaw d)
    {b p u : ℝ} (hb : 0 ≤ b) (hp : 0 < p) (hp1 : p ≤ 1) (ha : 0 ≤ a)
    (hle : b * p ≤ a)
    (h : (∫⁻ w, discountedStoppingWeight b (ContinuousPath.exitTime Q) w ∂P.toMeasure)
      ≤ ENNReal.ofReal (Real.exp u)) :
    (∫ w, wt Q a w ∂P.toMeasure) ≤ Real.exp (u * p) := by
  have he (w : ContinuousPath (Vec d)) : wt Q (b*p) w = wt Q b w ^ p := by
    unfold wt discountedStoppingWeight Set.indicator
    split_ifs
    · rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        ← Real.exp_mul]
      congr 1
      ring
    simp [hp.ne']
  have hi : Integrable (fun w => wt Q b w ^ p) P.toMeasure := by
    simp_rw [← he]
    exact integrableWeight Q ho (by positivity) P
  calc
    _ ≤ ∫ w, wt Q b w ^ p ∂P.toMeasure := by
      apply integral_mono (integrableWeight Q ho ha P) hi
      intro w
      dsimp only
      rw [← he]
      unfold wt discountedStoppingWeight Set.indicator
      split_ifs
      · rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle) ENNReal.toReal_nonneg)
      exact le_rfl
    _ ≤ (∫ w, wt Q b w ∂P.toMeasure) ^ p :=
      (Real.concaveOn_rpow hp.le hp1).le_map_integral
        (Real.continuous_rpow_const hp.le).continuousOn isClosed_Ici
        (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (integrableWeight Q ho hb P) hi
    _ ≤ _ := by
      rw [Real.exp_mul]
      apply Real.rpow_le_rpow (integral_nonneg fun _ => ENNReal.toReal_nonneg) _ hp.le
      rw [integral_toReal (μ := P.toMeasure) (measurable_discountedStoppingWeight (ContinuousPath.exitTime Q)
        (ContinuousPath.isStoppingTime_exitTime Q ho) b).aemeasurable
        (Eventually.of_forall (finiteWeight Q b))]
      exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h

private lemma transform (Q : Set (Vec d)) (ho : IsOpen Q) (hl : 0 < a) (P : PathLaw d)
    (hf : (∫⁻ w, ContinuousPath.exitTime Q w ∂P.toMeasure) < ⊤) :
    1 - a * (∫ w, cubeOccupation Q a 1 w ∂P.toMeasure) =
      ∫ w, wt Q a w ∂P.toMeasure := by
  have he : cubeOccupation Q a 1 =ᵐ[P.toMeasure] fun w => (1 - wt Q a w) / a := by
    filter_upwards [ae_lt_top' (ContinuousPath.measurable_exitTime Q ho).aemeasurable hf.ne]
      with w hw
    let T := (ContinuousPath.exitTime Q w).toReal
    have ht : 0 ≤ T := ENNReal.toReal_nonneg
    have hs : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w} = Ico 0 T := by
      ext t
      exact and_congr_right fun h => ENNReal.ofReal_lt_iff_lt_toReal h hw.ne
    have hi : cubeOccupation Q a 1 w = ∫ t in Ico (0 : ℝ) T, Real.exp (-a*t) := by
      unfold cubeOccupation occupationIntegral
      rw [hs]
      apply setIntegral_congr_fun measurableSet_Ico
      intro t ht'
      have hmem := ContinuousPath.mem_of_lt_exitTime Q w t.toNNReal
        (show ENNReal.ofReal t < _ from (ENNReal.ofReal_lt_iff_lt_toReal ht'.1 hw.ne).mpr ht'.2)
      dsimp only
      rw [extendCubeDatum_apply, dite_eq_left hmem]
      exact mul_one _
    rw [hi, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-a*s)) (-a * Real.exp (-a*t)) t := by
      simpa only [mul_comm (Real.exp _), mul_one, id_eq] using ((hasDerivAt_id t).const_mul (-a)).exp
    have hc : Continuous (fun t : ℝ => -a * Real.exp (-a*t)) := by fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
      (fun t _ => hd t) (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, mul_zero, Real.exp_zero] at h
    unfold wt discountedStoppingWeight
    rw [indicator_of_mem (show w ∈ {v | ContinuousPath.exitTime Q v < ⊤} from hw) ,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, eq_div_iff hl.ne']
    linarith
  rw [integral_congr_ae he, integral_div, integral_sub (integrable_const _)
    (integrableWeight Q ho hl.le P), integral_const, probReal_univ, one_smul,
    mul_div_cancel₀ _ hl.ne', sub_sub_cancel]

private lemma rate (n : ℤ) {ν : ℝ} (hν : 0 < ν) (ha : 0 < a) (hg : 0 < γ)
    (h : ν ≤ (3 : ℝ) ^ (γ * n)) :
    0 < lengthTimeScale ν a γ ((3 : ℝ) ^ n) ∧
    (lengthTimeScale ν a γ ((3 : ℝ) ^ n))⁻¹ *
      min 1 ((3 : ℝ) ^ (2-γ) / Real.sqrt (1 + a / γ)) ≤ tightnessDiscount γ n := by
  have h3 : 0 < (3 : ℝ) := by norm_num
  have hp : 0 < (3 : ℝ) ^ n := zpow_pos h3 _
  let R := (3 : ℝ) ^ (γ * n)
  have hR : 0 < R := by unfold R; positivity
  have he : ((3 : ℝ) ^ n) ^ (2 * γ) = R ^ 2 := by
    rw [← Real.rpow_intCast_mul h3.le, ← Real.rpow_mul_natCast h3.le]
    push_cast
    ring_nf
  unfold lengthTimeScale Algsuperdiff.Section5.Support.effectiveDiffusivity
  rw [he]
  refine ⟨by positivity, ?_⟩
  rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hs : Real.sqrt (ν^2 + a * γ⁻¹ * R^2) ≤ Real.sqrt (1 + a / γ) * R := by
    rw [← Real.sqrt_sq hR.le, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hh : ν^2 ≤ R^2 := pow_le_pow_left₀ hν.le h 2
    rw [Real.sqrt_sq hR.le, div_eq_mul_inv]
    linarith
  refine (mul_le_mul hs (min_le_right _ _) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_comm (Real.sqrt _) R, mul_assoc, mul_div_cancel₀ _ (show Real.sqrt (1+a/γ) ≠ 0 by positivity)]
  unfold tightnessDiscount R
  rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast h3.le, ← Real.rpow_add h3, ← Real.rpow_add h3]
  ring_nf

private lemma markov (Q : Set (Vec d)) (ho : IsOpen Q) (P : PathLaw d) (ha : 0 ≤ a)
    {u : ℝ} (h : (∫ w, wt Q a w ∂P.toMeasure) ≤ Real.exp u) (t : ℝ≥0) :
    P.toMeasure {w | ContinuousPath.exitTime Q w ≤ (t : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.exp (a*t + u)) := by
  let F := discountedStoppingWeight a (ContinuousPath.exitTime Q)
  have hm := measurable_discountedStoppingWeight (ContinuousPath.exitTime Q) (ContinuousPath.isStoppingTime_exitTime Q ho) a
  have hb : (∫⁻ w, F w ∂P.toMeasure) ≤ ENNReal.ofReal (Real.exp u) := by
    have hh := integral_toReal (μ := P.toMeasure) hm.aemeasurable
      (Eventually.of_forall (finiteWeight Q a))
    have hi := (integrableWeight Q ho ha P).hasFiniteIntegral
    have hf : (∫⁻ w, F w ∂P.toMeasure) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun w => ?_) hi
      unfold wt F
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (finiteWeight Q a w).ne]
    rw [← ENNReal.ofReal_toReal hf.ne, ← hh]
    exact ENNReal.ofReal_le_ofReal h
  let b := ENNReal.ofReal (Real.exp (-(a*t)))
  have hs : {w | ContinuousPath.exitTime Q w ≤ (t : ℝ≥0∞)} ⊆ {w | b ≤ F w} := by
    intro w hw
    have hf : ContinuousPath.exitTime Q w < ⊤ := lt_of_le_of_lt hw ENNReal.coe_lt_top
    change b ≤ F w
    unfold F discountedStoppingWeight
    rw [indicator_of_mem (show w ∈ {v | ContinuousPath.exitTime Q v < ⊤} from hf)]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.coe_ne_top hw) ha)
  have hi : ENNReal.ofReal (Real.exp (a*t)) * b = 1 := by
    unfold b
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine (measure_mono hs).trans ?_
  have hh := mul_le_mul_right ((mul_meas_ge_le_lintegral (μ := P.toMeasure) hm b).trans hb)
    (ENNReal.ofReal (Real.exp (a*t)))
  rwa [← mul_assoc, hi, one_mul] at hh

private abbrev Pos := Ioi (0 : ℝ)
private abbrev zeroFilter := comap (Subtype.val : Pos → ℝ) (𝓝[>] (0 : ℝ))

private def seq (R : ℝ) (hR : 0 < R) (i : ℕ) : Pos :=
  ⟨(2⁻¹ : ℝ)^i * R, by change 0 < (2⁻¹ : ℝ)^i * R; positivity⟩

private lemma seqLimit {R : ℝ} (hR : 0 < R) : Tendsto (seq R hR) atTop zeroFilter := by
  apply tendsto_comap_iff.mpr
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun i => (seq R hR i).2⟩
  simpa only [zero_mul, Function.comp_def, seq] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2⁻¹ : ℝ)) (by norm_num)).mul_const R

private lemma event {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) (he : μ E = 1) (D : ℕ → Set Ω)
    (hm : ∀ i, MeasurableSet (D i)) {b : ℝ≥0∞} (hb : ∀ i, μ (D i)ᶜ ≤ b) :
    ∃ A : Set Ω, MeasurableSet A ∧ 1 - b ≤ μ A ∧ A ⊆ E ∧
      ∀ j ∈ A, ∃ᶠ i in atTop, j ∈ D i := by
  let B (i : ℕ) := ⋃ k ≥ i, D k
  have hmB (i) : MeasurableSet (B i) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hm k
  have ha : Antitone B := by
    intro i k hik j hj
    obtain ⟨l,hl⟩ := mem_iUnion.mp hj
    obtain ⟨hlk,hh⟩ := mem_iUnion.mp hl
    exact mem_iUnion₂.mpr ⟨l,hik.trans hlk,hh⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun i => (hmB i).nullMeasurableSet)
    ha ⟨0, measure_ne_top _ _⟩
  refine ⟨E ∩ ⋂ i, B i, hE.inter (MeasurableSet.iInter hmB), ?_, inter_subset_left, ?_⟩
  · have hae : ∀ᵐ j ∂μ, j ∈ E := (ae_iff_prob_eq_one hE.mem).mpr he
    have hh : E ∩ ⋂ i, B i =ᵐ[μ] ⋂ i, B i := by
      filter_upwards [hae] with j hj
      simp [hj]
    rw [measure_congr hh]
    apply ge_of_tendsto ht
    filter_upwards with i
    have hh := hb i
    rw [prob_compl_eq_one_sub (hm i)] at hh
    exact (tsub_le_iff_tsub_le.mp hh).trans (measure_mono (show D i ⊆ B i from fun _ h => mem_iUnion₂.mpr ⟨i,le_rfl,h⟩))
  · intro j hj
    rw [frequently_atTop]
    intro i
    obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp (mem_iInter.mp hj.2 i)
    exact ⟨k,hk,h⟩

private lemma transfer {X : Type} [TopologicalSpace X] [CompactSpace X]
    (F : Pos → C(X, ℝ)) (v : C(X, ℝ)) (hv : Tendsto F zeroFilter (𝓝 v))
    (S : Set X) {b c : ℝ} (hbc : b < c) {R : ℝ} (hR : 0 < R)
    (hf : ∃ᶠ i in atTop, ∀ x ∈ S, F (seq R hR i) x ≤ b) :
    (∀ x ∈ S, v x ≤ b) ∧ ∀ᶠ ν in zeroFilter, ∀ x ∈ S, F ν x ≤ c := by
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp hv
  have hb (x) (hx : x ∈ S) : v x ≤ b :=
    le_of_tendsto_of_tendsto_of_frequently
      ((hu.tendsto_at x).comp (seqLimit hR)) tendsto_const_nhds
      (hf.mono fun _ hi => hi x hx)
  refine ⟨hb, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp hu (c-b) (sub_pos.mpr hbc)] with ν hν x hx
  have hh := hν x
  rw [Real.dist_eq] at hh
  linarith [hb x hx, neg_le_abs (v x - F ν x)]

private abbrev cube (z : Vec d) (m : ℤ) := openCube z ((3 : ℝ)^m)
private abbrev inner (z : Vec d) (m : ℤ) := closure (cube z (m-1))

private lemma oneLoad (z : Vec d) (m : ℤ) :
    ∃ f : KilledBoundedLoad (cube z m),
      (f.1 : Vec d → ℝ) =ᵐ[volume.restrict (cube z m)] (fun _ => (1 : ℝ)) := by
  let : IsFiniteMeasure (volume.restrict (cube z m)) :=
    (killed_openCube_domain z _).isFiniteMeasure_restrict_volume
  have he := Lp.coeFn_const 2 (volume.restrict (cube z m)) (1 : ℝ)
  exact ⟨⟨Lp.const 2 (volume.restrict (cube z m)) (1 : ℝ),
    (memLp_const (p := ∞) (1 : ℝ)).ae_eq he.symm⟩, he⟩

private lemma unitTransform [NeZero d] (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (j : OmegaReg d γ) (ν : Pos) (z : Vec d) (m : ℤ) (l : Pos)
    (f : KilledBoundedLoad (cube z m))
    (hf : (f.1 : Vec d → ℝ) =ᵐ[volume.restrict (cube z m)] fun _ => (1 : ℝ))
    (hL : IsViscousPathFamily hg j ν (livePathLawFor hd hg j ν))
    (x : Vec d) (hx : x ∈ cube z m) :
    1 - l.val * killedIteratedResolventRep hd hg j z (zpow_pos zero_lt_three m)
      ν l f [] ⟨x, subset_closure hx⟩ =
      ∫ w, wt (cube z m) l.val w ∂(livePathLawFor hd hg j ν x).toMeasure := by
  have ho := (killed_openCube_domain z ((3 : ℝ)^m)).isOpen
  have he : (f.1 : Vec d → ℝ) =ᵐ[volume.restrict (cube z m)] extendCubeDatum (cube z m) 1 := by
    filter_upwards [hf, ae_restrict_mem ho.measurableSet] with y hy hyQ
    rw [extendCubeDatum_apply, dite_eq_left hyQ]
    exact hy
  have hh := KBridge.killedResolventRep_eq_occupation hd hg j ν hL z
    (zpow_pos zero_lt_three m) l.property.le 1 f.1 he f.2 hx
  exact (congrArg (fun r => 1 - l.val * r) hh).trans
    (transform _ ho l.2 _ ((hL.2 z _ (zpow_pos zero_lt_three m)).1 x hx))

private lemma extendBound {z : Vec d} {m : ℤ} {b : ℝ}
    (v : C(closure (cube z m), ℝ))
    (h : ∀ x ∈ cube z (m-1), ∀ hx : x ∈ closure (cube z m), v ⟨x,hx⟩ ≤ b) :
    ∀ x : closure (cube z m), x.val ∈ inner z m → v x ≤ b := by
  let g : C(inner z m, ℝ) :=
    v.comp ⟨fun x => ⟨x.val, subset_closure (Goodexit.exit_closed_middle_subset z m x.2)⟩,
      continuous_subtype_val.subtype_mk _⟩
  intro x hx
  have hd : Dense {y : inner z m | y.val ∈ cube z (m-1)} := by
    rw [dense_iff_closure_eq]
    change closure (Subtype.val ⁻¹' cube z (m-1) : Set (inner z m)) = _
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      show Subtype.val '' (Subtype.val ⁻¹' cube z (m-1) : Set (inner z m)) = cube z (m-1) from
        Subset.antisymm (image_preimage_subset _ _) fun y hy => ⟨⟨y,subset_closure hy⟩,hy,rfl⟩]
    ext y
    exact iff_of_true y.2 (mem_univ _)
  have hs : {y : inner z m | y.val ∈ cube z (m-1)} ⊆ {y | g y ≤ b} :=
    fun y hy => h _ hy _
  exact closure_minimal hs (isClosed_le g.continuous continuous_const) (hd ⟨x.val,hx⟩)

private lemma goodBound [NeZero d] (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (laws : viscousLawsStmt) {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ a P)
    (ha : 0 < a) {p : ExitParameters} {c C q : ℝ} (he : exitEstimates hd hg hP p c C)
    (m n : ℤ) (hm : 3 ≤ m-n) (z : Vec d) (j : OmegaReg d γ) (neg : Bool)
    (f : KilledBoundedLoad (cube z m))
    (hf : (f.1 : Vec d → ℝ) =ᵐ[volume.restrict (cube z m)] fun _ => (1 : ℝ))
    (ν : Pos) (hν : ν.val ≤ (3 : ℝ) ^ (γ*n))
    (hy : exitDepth hP p ν m z j.val ≤ ((m-n).toNat : ℕ∞))
    (hq : 2*q ≤ c * min 1 ((3 : ℝ) ^ (2-γ) / Real.sqrt (1+a/γ))) :
    let l : Pos := ⟨tightnessDiscount γ n, Real.rpow_pos_of_pos zero_lt_three _⟩
    let s := if neg then Gauge.negateOmegaReg j else j
    ∀ x : closure (cube z m), x.val ∈ inner z m →
      1 - l.val * killedIteratedResolventRep hd hg s z (zpow_pos zero_lt_three m)
        ν l f [] x ≤ Real.exp (-2*q * (3 : ℝ)^(m-n)) := by
  intro l s
  have hL := ((laws.2 d hd γ hg ν).2 s).1
  obtain ⟨K,hK⟩ := Threshold.viscous_admissible_exit_family hd hg j ν neg _ hL
  obtain ⟨y,hy'⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hy)
  have hy'' := ENat.natCast_le_natCast.mp (hy'.le.trans hy)
  have hlap := ((he ν m).2.2.2.2 z j y hy'.symm neg _ K hK).1 n (by omega) (by omega)
  let v := killedIteratedResolventRep hd hg s z (zpow_pos zero_lt_three m) ν l f []
  refine extendBound (z := z) (m := m) (b := Real.exp (-2*q * (3 : ℝ)^(m-n))) (1 - l.val • v) ?_
  intro x hx hx'
  have hxQ := Goodexit.exit_closed_middle_subset z m (subset_closure hx)
  change 1 - l.val * v ⟨x,hx'⟩ ≤ _
  unfold v
  rw [unitTransform hd hg s ν z m l f hf hL x hxQ]
  have hr := rate n ν.2 ha hg.1 hν
  refine (jensen _ (killed_openCube_domain z _).isOpen _ (inv_nonneg.mpr hr.1.le)
    (by have := hg.1; positivity) (min_le_left _ _) l.2.le hr.2 (hlap x hx)).trans ?_
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right hq (zpow_pos zero_lt_three (m-n)).le
  linarith only [hh]

private lemma tailBound {q C : ℝ} (hC : 0 < C) (hg : 0 < γ ∧ γ ≤ 1/32) (hq : q ≤ 1)
    (hr : 2*C ≤ Threshold.exitThresholdRate γ) (k : ℕ) :
    2 * Real.exp (-(C⁻¹ * γ⁻¹ * |Real.log γ| ^ (-6 : ℤ) * (3 : ℝ)^k)) ≤
      Real.exp (-q * (3 : ℝ)^k) := by
  have hh : 2 ≤ C⁻¹ * γ⁻¹ * |Real.log γ| ^ (-6 : ℤ) := by
    rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hC]
    unfold Threshold.exitThresholdRate at hr
    have := hg.1
    refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast]
    have hn : Real.log γ ≠ 0 := (Real.log_neg hg.1 (by linarith [hg.2])).ne
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have ht := mul_le_mul_of_nonneg_right hh (show 0 ≤ (3 : ℝ)^k by positivity)
  have hu := mul_le_mul_of_nonneg_right hq (show 0 ≤ (3 : ℝ)^k by positivity)
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp]
  linarith only [ht,hu,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := k)]

private lemma limitSign [NeZero d] (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (laws : viscousLawsStmt) {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ a P)
    (ha : 0 < a) {p : ExitParameters} {c C q : ℝ} (he : exitEstimates hd hg hP p c C)
    (m n : ℤ) (hm : 3 ≤ m-n) (z : Vec d) (hz : z ∈ triadicLattice ((3 : ℝ)^(m-2)))
    (j : OmegaReg d γ) {E : Set (ShellSequence d)} (hE : isClosedCubeEvent hd hg P E)
    (hj : j.val ∈ E) (neg : Bool) (hq0 : 0 < q)
    (hq : 2*q ≤ c * min 1 ((3 : ℝ) ^ (2-γ) / Real.sqrt (1+a/γ)))
    (hf : ∃ᶠ i in atTop, exitDepth hP p
      (seq ((3 : ℝ)^(γ*n)) (by positivity) i) m z j.val ≤
        ((m-n).toNat : ℕ∞)) :
    let l : Pos := ⟨tightnessDiscount γ n, Real.rpow_pos_of_pos zero_lt_three _⟩
    let s := if neg then Gauge.negateOmegaReg j else j
    (∃ (f : KilledBoundedLoad (cube z m)) (v : C(closure (cube z m), ℝ)),
      ((f.1 : Vec d → ℝ) =ᵐ[volume.restrict (cube z m)] fun _ => (1 : ℝ)) ∧
      isClosedCubeIterateLimit hd hg j neg z (zpow_pos zero_lt_three m) l f [] v ∧
      ∀ x : closure (cube z m), x.val ∈ inner z m →
        1 - l.val * v x ≤ Real.exp (-2*q * (3 : ℝ)^(m-n))) ∧
    ∀ᶠ ν in zeroFilter, ∀ x ∈ inner z m, ∀ t : ℝ≥0,
      (livePathLawFor hd hg s ν x).toMeasure {w | ContinuousPath.exitTime (cube z m) w ≤ t} ≤
        ENNReal.ofReal (Real.exp (l.val * t - q * (3 : ℝ)^(m-n))) := by
  intro l s
  obtain ⟨f,hf1⟩ := oneLoad z m
  have hc := killed_openCube_domain z ((3 : ℝ)^m)
  have hdata : (f.1 : Vec d → ℝ) =ᵐ[volume.restrict (cube z m)]
      Pairing.pairingClosedMapExtension (U := cube z m) (1 : C(closure (cube z m), ℝ)) := by
    filter_upwards [hf1, ae_restrict_mem hc.isOpen.measurableSet] with x hx hxQ
    rw [Pairing.pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
    exact hx
  obtain ⟨k,hk⟩ := Classical.axiomOfChoice (show ∀ i, ∃ k : ℤ, z i = (3 : ℝ)^(m-2) * k from hz)
  have hz' : z = fun i => (3 : ℝ)^(m-2) * (k i : ℝ) := funext hk
  obtain ⟨v,hv,_⟩ : ∃! v, isClosedCubeIterateLimit hd hg j neg z
      (zpow_pos zero_lt_three m) l f [] v := by
    subst z
    exact hE.2.2.2 j hj m k 0 l Fin.elim0 f Fin.elim0 ⟨_,hdata⟩
      (fun i => Fin.elim0 i) neg
  let : CompactSpace (closure (cube z m)) := isCompact_iff_compactSpace.mp
    hc.isBoundedDomain.isBounded.isCompact_closure
  let F (ν : Pos) := killedIteratedResolventRep hd hg s z (zpow_pos zero_lt_three m) ν l f []
  have ht : Tendsto F zeroFilter (𝓝 v) := hv.1
  let R := (3 : ℝ)^(γ*n)
  have hR : 0 < R := by unfold R; positivity
  have hb := transfer (fun ν => 1 - l.val • F ν) (1 - l.val • v)
    (tendsto_const_nhds.sub (tendsto_const_nhds.smul ht))
    {x | x.val ∈ inner z m}
    (b := Real.exp (-2*q * (3 : ℝ)^(m-n))) (c := Real.exp (-q * (3 : ℝ)^(m-n)))
    (Real.exp_lt_exp.mpr (by nlinarith [mul_pos hq0 (zpow_pos zero_lt_three (m-n))])) hR
    (hf.mono fun i hi => goodBound hd hg laws hP ha he m n hm z j neg f hf1 _ (by
      change (2⁻¹ : ℝ)^i * R ≤ R
      exact mul_le_of_le_one_left hR.le (pow_le_one₀ (by norm_num) (by norm_num))) hi hq)
  refine ⟨⟨f,v,hf1,hv,hb.1⟩, ?_⟩
  filter_upwards [hb.2] with ν hν x hx t
  have hxQ := Goodexit.exit_closed_middle_subset z m hx
  have hh : 1 - l.val * F ν ⟨x,subset_closure hxQ⟩ ≤ _ :=
    hν ⟨x,subset_closure hxQ⟩ hx
  unfold F at hh
  rw [unitTransform hd hg s ν z m l f hf1 ((laws.2 d hd γ hg ν).2 s).1 x hxQ] at hh
  simpa only [sub_eq_add_neg, neg_mul] using markov _ hc.isOpen _ l.2.le hh t

/-- Lemma 7.12. A single event controls both signs, all starting points in the
closed middle cube, and all sufficiently small positive viscosities. -/
theorem tightnessI (exits : cubeExitsStmt) (laws : viscousLawsStmt)
    (lattice : latticeStmt) (iterates : iteratesStmt) : tightnessIStmt := by
  intro d hd a ha
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g,p,c,C,hc,hC,hex⟩ := exits d hd a ha
  obtain ⟨κ,hκ,g',hl⟩ := lattice d a hd ha
  obtain ⟨r,hr,hrate⟩ := Threshold.exists_exitThresholdRate_ge (2*C) (by positivity)
  refine ⟨⟨min (min g.val g'.val) r, lt_min (lt_min g.2.1 g'.2.1) hr,
    (min_le_left _ _).trans ((min_le_left _ _).trans g.2.2)⟩, ?_⟩
  intro γ hγ
  have hg1 := hγ.1
  have hg2 : γ ≤ min (min g.val g'.val) r := hγ.2
  have h1 := (le_min_iff.mp hg2).1
  have hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hg1, (le_min_iff.mp h1).1.trans g.2.2⟩
  let q := min 1 (c * min 1 ((3 : ℝ) ^ (2-γ) / Real.sqrt (1+a/γ)) / 2)
  have hq : 0 < q := by unfold q; positivity
  have hq' : 2*q ≤ c * min 1 ((3 : ℝ) ^ (2-γ) / Real.sqrt (1+a/γ)) := by
    linarith only [show q ≤ c * min 1 ((3 : ℝ) ^ (2-γ) / Real.sqrt (1+a/γ)) / 2 from min_le_right _ _]
  refine ⟨q,hq,?_⟩
  intro P hP m n hm z hz
  have hmn : 3 ≤ m-n := by omega
  have he := hex γ ⟨hg1,(le_min_iff.mp h1).1⟩ P hP
  obtain ⟨E,hE,hfull,hreg,hlim⟩ := hl γ ⟨hg1,(le_min_iff.mp h1).2⟩ P hP
  have hcc := iterates d hd γ hg _ (by have := hκ.1; positivity) P E hE hfull hreg hlim
  let R := (3 : ℝ)^(γ*n)
  have hR : 0 < R := by unfold R; positivity
  let k := (m-n).toNat
  let D (i : ℕ) := {j | exitDepth hP p (seq R hR i) m z j ≤ (k : ℕ∞)}
  have hmD (i) : MeasurableSet (D i) :=
    (Set.to_countable (Iic (k : ℕ∞))).measurableSet.preimage ((he (seq R hR i) m).1 z)
  have ht (i) : P.toMeasure (D i)ᶜ ≤ ENNReal.ofReal (Real.exp (-q * (3 : ℝ)^(m-n))) := by
    have hh : (D i)ᶜ = {j | (k : ℕ∞) < exitDepth hP p (seq R hR i) m z j} := by
      ext j
      exact not_le (a := exitDepth hP p (seq R hR i) m z j) (b := (k : ℕ∞))
    rw [hh]
    refine ((he _ m).2.2.2.1 z k (by unfold k; omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hk : (3 : ℝ)^(m-n) = (3 : ℝ)^k := by
      unfold k
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hk]
    exact tailBound hC hg (min_le_left _ _) (hrate γ hg1 (le_min_iff.mp hg2).2) k
  obtain ⟨A,hA,hprob,hsub,hfreq⟩ := event P.toMeasure hE hfull D hmD ht
  refine ⟨A,hA,hprob,hsub.trans hreg,?_⟩
  intro j
  let sample : OmegaReg d γ := ⟨j.val,hreg (hsub j.2)⟩
  have hs := fun b => limitSign hd hg laws hP ha he m n hmn z hz sample hcc
    (hsub j.2) b hq hq' (hfreq j.val j.2)
  refine ⟨?_,fun b => (hs b).1⟩
  have hu := eventually_all.mpr fun b => (hs b).2
  obtain ⟨u,hu0,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_comap.mp hu)
  change 0 < u at hu0
  refine ⟨min R (u/2), by positivity, min_le_left _ _, ?_⟩
  intro b x hx ν hν t _
  have hn : ν.val ∈ Ioo (0 : ℝ) u :=
    ⟨ν.2, lt_of_le_of_lt (hν.trans (min_le_right _ _)) (by linarith)⟩
  exact hu' hn ν rfl b x hx t

end
end SpontaneousStochasticity.Deductions.Exits
