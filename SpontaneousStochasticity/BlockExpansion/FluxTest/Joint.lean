module

public import SpontaneousStochasticity.BlockExpansion.FluxTest.Interface
import SpontaneousStochasticity.Blocksetup.PotentialMeasurability
import SpontaneousStochasticity.Grad.GlobalPotential
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Trace.Density
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Jointly measurable primitives on the triadic exhaustion -/

public section

namespace SpontaneousStochasticity.BlockExpansion.FluxTest

open MeasureTheory Homogenization Filter Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace Topology Pointwise NNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem square_norm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf)

private theorem joint_rep {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {μ : Measure X} [IsFiniteMeasure μ]
    {u : Ω → Lp ℝ 2 μ} (hu : @Measurable _ _ _ (borel _) u) :
    ∃ v : Ω → X → ℝ, Measurable (Function.uncurry v) ∧ ∀ ω, v ω =ᵐ[μ] u ω := by
  classical
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let z := TopologicalSpace.denseSeq (Lp ℝ 2 μ)
  let δ (n : ℕ) := (2⁻¹ : ℝ≥0∞) ^ n
  have h (n : ℕ) (ω : Ω) : ∃ k, edist (z k) (u ω) < δ n := by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := EMetric.mem_closure_iff.mp
      (TopologicalSpace.denseRange_denseSeq (Lp ℝ 2 μ) (u ω)) (δ n)
      (pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
    exact ⟨k, (edist_comm _ _).trans_lt hk⟩
  let a (n : ℕ) (ω : Ω) := z (Nat.find (h n ω))
  have ha (n : ℕ) : Measurable (fun t : Ω × X => a n t.1 t.2) :=
    Measurable.find (f := fun k (t : Ω × X) => z k t.2)
      (p := fun k t => edist (z k) (u t.1) < δ n)
      (fun k => (Lp.stronglyMeasurable (z k)).measurable.comp (f := Prod.snd) measurable_snd)
      (fun k => measurableSet_lt (measurable_const.edist (hu.comp measurable_fst)) measurable_const)
      (fun t => h n t.1)
  refine ⟨fun ω x => limsup (fun n => a n ω x) atTop, Measurable.limsup ha, fun ω => ?_⟩
  let b (n : ℕ) (x : X) := ‖a n ω x - u ω x‖ₑ ^ (2 : ℕ)
  have hb (n) : Measurable (b n) := (((Lp.stronglyMeasurable (a n ω)).measurable.sub
    (Lp.stronglyMeasurable (u ω)).measurable).enorm.pow_const _)
  have hf : ∀ᵐ x ∂μ, (∑' n, b n x) < ∞ := by
    apply ae_lt_top (Measurable.tsum hb)
    rw [lintegral_tsum (fun n => (hb n).aemeasurable)]
    refine ne_top_of_le_ne_top (show (∑' n, δ n) ≠ ∞ by simp [δ]) (ENNReal.tsum_le_tsum fun n => ?_)
    have hl : edist (a n ω) (u ω) ≤ δ n := (Nat.find_spec (h n ω)).le
    have hl' : edist (a n ω) (u ω) ≤ 1 := hl.trans (pow_le_one₀ zero_le (by norm_num))
    have he : edist (a n ω) (u ω) ^ 2 = ∫⁻ x, b n x ∂μ := by
      rw [Lp.edist_def, square_norm ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
      rfl
    rw [← he, pow_two]
    exact (mul_le_of_le_one_left zero_le hl').trans hl
  filter_upwards [hf] with x hx
  apply Tendsto.limsup_eq
  refine EMetric.tendsto_nhds.2 fun ε hε => ?_
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  filter_upwards [(tendsto_order.1 ht).2 (ε ^ (2 : ℕ))
    (pos_iff_ne_zero.mpr (pow_ne_zero _ hε.ne'))] with n hn
  rw [edist_eq_enorm_sub]
  exact lt_of_not_ge fun hge => hn.not_ge (pow_le_pow_left' hge 2)

local notation "Q" => openCube (0 : Vec d) 1

theorem unit_prob : IsProbabilityMeasure (volumeMeasureOn Q) := by
  constructor
  rw [volumeMeasureOn, Measure.restrict_apply_univ, Classical.volume_openCube_side _ zero_lt_one]
  simp

private theorem eq_add_const {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (v w : H1Function U) (h : v.grad =ᵐ[volumeMeasureOn U] w.grad) :
    ∃ c : ℝ, (v : Vec d → ℝ) =ᵐ[volumeMeasureOn U] fun x => w x + c := by
  let _ := hU.isFiniteMeasure_restrict_volume
  let z := v + -w
  have hz : z.grad =ᵐ[volumeMeasureOn U] 0 := by
    filter_upwards [h] with x hx
    change v.grad x + (-1 : ℝ) • w.grad x = 0
    rw [hx, neg_one_smul, add_neg_cancel]
  have hzero : z.gradToVectorL2 = 0 := Lp.ext
    (z.coeFn_gradToVectorL2.trans (hz.trans (Lp.coeFn_zero _ _ _).symm))
  have hn := (h1CoerciveEstimate_of_isOpenBoundedConvexDomain hU).bound_subAverage z
  rw [hzero, norm_zero, mul_zero, H1MeanZeroFunction.valueL2Norm] at hn
  have he : z.toMeanZero.toScalarL2 = 0 := norm_le_zero_iff.mp hn
  have hu := z.toMeanZero.toH1Function.coeFn_toScalarL2
  change (z.toMeanZero.toScalarL2 : Vec d → ℝ) =ᵐ[volumeMeasureOn U] z.subAverage at hu
  rw [he] at hu
  refine ⟨integralAverage U z, ?_⟩
  filter_upwards [hu.symm.trans (Lp.coeFn_zero _ _ _)] with x hx
  change v x + (-1 : ℝ) * w x - integralAverage U z = 0 at hx
  linarith only [hx]

private theorem normalize {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U) (hs : Q ⊆ U)
    (v w : H1Function U) (h : v.grad =ᵐ[volumeMeasureOn U] w.grad)
    {f : Vec d → ℝ} (hf : f =ᵐ[volumeMeasureOn U] v) :
    (fun x => f x - ∫ y in Q, f y) =ᵐ[volumeMeasureOn U] fun x => w x - ∫ y in Q, w y := by
  let _ := unit_prob (d := d)
  obtain ⟨c, hc⟩ := eq_add_const hU v w h
  have he := hf.trans hc
  have hi : Integrable w.toFun (volumeMeasureOn Q) :=
    (memL2On_mono hs w.memL2).integrable (by norm_num)
  have heq : (∫ y in Q, f y) = (∫ y in Q, w y) + c := by
    rw [integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))),
      integral_add hi (integrable_const c)]
    change _ + (∫ _ : Vec d, c ∂volumeMeasureOn Q) = _
    simp
  filter_upwards [he] with x hx
  rw [hx, heq, add_sub_add_right_eq_sub]

/-- On the unit cube, equal weak gradients give equal centered functions. -/
theorem centered_eq (v w : H1Function Q) (h : v.grad =ᵐ[volumeMeasureOn Q] w.grad) :
    (fun x => v x - integralAverage Q v) =ᵐ[volumeMeasureOn Q]
      fun x => w x - integralAverage Q w := by
  have hvol : volume Q = 1 := by
    simpa only [volumeMeasureOn, Measure.restrict_apply_univ] using
      (unit_prob (d := d)).measure_univ
  simp only [integralAverage, hvol, ENNReal.toReal_one, inv_one, one_mul]
  exact normalize (Trace.trace_openCube_domain _ _) (Set.Subset.refl Q) v w h EventuallyEq.rfl

private theorem nested {m n : ℕ} (hmn : m ≤ n) :
    openCube (0 : Vec d) ((3 : ℝ) ^ m) ⊆ openCube (0 : Vec d) ((3 : ℝ) ^ n) := by
  rw [Classical.openCube_eq_supBall _ (by positivity),
    Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmn) (by norm_num))

private theorem local_rep (F : ShellGradientL2 P) (M : ℕ+) :
    ∃ v : ShellSequence d → Vec d → ℝ, Measurable (Function.uncurry v) ∧
      ∀ ω (w : H1Function (triadicCube d M)),
        w.grad =ᵐ[volumeMeasureOn (triadicCube d M)]
          (fun x => (shellRealization F ω x).toVec) →
        v ω =ᵐ[volumeMeasureOn (triadicCube d M)] fun x => w x - ∫ y in Q, w y := by
  let U : Set (Vec d) := triadicCube d M
  have hU : IsOpenBoundedConvexDomain U := Trace.trace_openCube_domain _ _
  let _ := hU.isFiniteMeasure_restrict_volume
  let _ := unit_prob (d := d)
  have hs : Q ⊆ U := by
    have H := nested (d := d) (Nat.zero_le M.val)
    rw [pow_zero] at H
    exact H
  obtain ⟨u, hu, hg⟩ := Blocksetup.exists_blocksetup_measurable_potential
    (g := fun ω x => (shellRealization F ω x).toVec) hU
    (measurable_shellRealization (Lp.stronglyMeasurable F).measurable)
  obtain ⟨f, hf, he⟩ := joint_rep hu
  have hi : Measurable (fun ω => ∫ y in Q, f ω y) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := volumeMeasureOn Q)).measurable
  refine ⟨fun ω x => f ω x - ∫ y in Q, f ω y, hf.sub (hi.comp measurable_fst), ?_⟩
  intro ω w hw
  exact normalize hU hs (u ω) w ((hg ω w hw).trans hw.symm)
    ((he ω).trans (u ω).coeFn_toScalarL2)

private theorem transfer {U : Set (Vec d)} (z : H1Function U) {f : Vec d → ℝ}
    (hz : f =ᵐ[volumeMeasureOn U] z) :
    MemScalarL2 U f ∧ GradMemL2On U z.grad ∧ HasWeakGradientOn U f z.grad := by
  refine ⟨z.memL2.ae_eq hz.symm, z.gradMemL2, fun i ψ hψ hc hs => ?_⟩
  rw [integral_congr_ae (hz.mono fun x hx => congrArg
    (fun a => a * fderiv ℝ ψ x (basisVec i)) hx)]
  exact z.hasWeakGradient i ψ hψ hc hs

private theorem shift {U : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn U)]
    (w : H1Function U) (c : ℝ) {f : Vec d → ℝ}
    (h : f =ᵐ[volumeMeasureOn U] fun x => w x - c) :
    MemScalarL2 U f ∧ GradMemL2On U w.grad ∧ HasWeakGradientOn U f w.grad := by
  have he : f =ᵐ[volumeMeasureOn U] w.addConst (-c) := by
    filter_upwards [h] with x hx
    rw [H1Function.addConst_apply, hx, sub_eq_add_neg]
  have H := transfer _ he
  rw [show (w.addConst (-c)).grad = w.grad from funext (w.grad_addConst _)] at H
  exact H

private def idx (n : ℕ) : ℕ+ := ⟨n+1, n.succ_pos⟩

private theorem glue_limit {v : ℕ → Vec d → ℝ} {w : Vec d → ℝ}
    (he : ∀ n, v n =ᵐ[volumeMeasureOn (triadicCube d (idx n))] w) (M : ℕ+) :
    (fun x => limsup (fun n => v n x) atTop) =ᵐ[volumeMeasureOn (triadicCube d M)] w := by
  have hlim : ∀ᵐ x ∂volumeMeasureOn (triadicCube d M), ∀ n : ℕ, M.val ≤ n →
      v n x = w x := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : M.val ≤ n
    · have hsub : (triadicCube d M : Set (Vec d)) ⊆ (triadicCube d (idx n) : Set (Vec d)) :=
        nested (d := d) (hn.trans (Nat.le_succ n))
      exact ((he n).filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl))).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => (hn h).elim
  filter_upwards [hlim] with x hx
  have ht : Tendsto (fun n => v n x) atTop (𝓝 (w x)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop M.val).mono fun n hn => (hx n hn).symm)
  exact ht.limsup_eq

private theorem pinned {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    {w f : Vec d → ℝ} {g : Vec d → Vec d}
    (hw : MemScalarL2 U w ∧ GradMemL2On U g ∧ HasWeakGradientOn U w g)
    (h : f =ᵐ[volumeMeasureOn U] fun x => w x - ∫ y in Q, w y) :
    MemScalarL2 U f ∧ GradMemL2On U g ∧ HasWeakGradientOn U f g := by
  let _ := hU.isFiniteMeasure_restrict_volume
  exact shift (U := U) ⟨w, g, hw.1, hw.2.1, hw.2.2⟩ (∫ y in Q, w y) h

/-- A stationary gradient has a jointly measurable primitive, pinned by its unit-cube mean. -/
theorem exists_potential (hP : ShellLaw d γ cstar P) {F : ShellGradientL2 P}
    (hF : F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩) :
    ∃ u, IsPotential F u := by
  choose v hv he using local_rep F
  let u (ω : ShellSequence d) (x : Vec d) := limsup (fun n => v (idx n) ω x) atTop
  refine ⟨u, Measurable.limsup (fun n => hv (idx n)), ?_⟩
  filter_upwards [ae_global_potential_of_mem_shellPotentialSpace hP hF] with ω hω
  obtain ⟨w, hw⟩ := hω
  intro M
  have hU : IsOpenBoundedConvexDomain (triadicCube d M : Set (Vec d)) :=
    Trace.trace_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)
  refine pinned hU (w := w) (f := u ω) (g := fun x => (shellRealization F ω x).toVec)
    (hw M) (glue_limit (v := fun n => v (idx n) ω)
    (w := fun x => w x - ∫ y in Q, w y) ?_ M)
  intro n
  exact he (idx n) ω ⟨w, fun x => (shellRealization F ω x).toVec,
    (hw (idx n)).1, (hw (idx n)).2.1, (hw (idx n)).2.2⟩ EventuallyEq.rfl

end SpontaneousStochasticity.BlockExpansion.FluxTest
