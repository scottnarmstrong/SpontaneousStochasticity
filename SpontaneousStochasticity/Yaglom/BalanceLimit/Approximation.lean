module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.Approximates
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import SpontaneousStochasticity.Viscous.Assembly.Stream
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecificLimits.Basic

/-! Compactly supported smooth approximations with Borel dependence on the regular sample. -/

public section

namespace SpontaneousStochasticity.Yaglom

open ContinuousLinearMap Filter Function Homogenization MeasureTheory Metric Set
open scoped Convolution ENNReal NNReal Topology Pointwise Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ}

private def streamCutoff (n : ℕ) : ContDiffBump (0 : Vec d) where
  rIn := (n : ℝ) + 1
  rOut := (n : ℝ) + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private def streamMollifier (n : ℕ) : ContDiffBump (0 : Vec d) where
  rIn := ((n : ℝ) + 1)⁻¹ / 2
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

private def compactStream (n : ℕ) (k : Vec d → Mat d) (x : Vec d) : Mat d :=
  streamCutoff n x • k x

private def convolvedStream (n : ℕ) (k : Vec d → Mat d) : Vec d → Mat d :=
  (streamMollifier n).normed volume ⋆[lsmul ℝ ℝ, volume] compactStream n k

private theorem compactStream_continuous (n : ℕ) {k : Vec d → Mat d} (hk : Continuous k) :
    Continuous (compactStream n k) :=
  (streamCutoff n).continuous.smul hk

private theorem compactStream_support (n : ℕ) (k : Vec d → Mat d) :
    Function.support (compactStream n k) ⊆ ball 0 ((n : ℝ) + 2) := by
  intro x hx
  change x ∈ ball 0 (streamCutoff (d := d) n).rOut
  rw [← (streamCutoff (d := d) n).support_eq]
  exact fun hz => hx (by simp only [compactStream, hz, zero_smul])

private theorem convolvedStream_support (n : ℕ) (k : Vec d → Mat d) :
    tsupport (convolvedStream n k) ⊆ closedBall 0 ((n : ℝ) + 3) := by
  apply closure_minimal _ isClosed_closedBall
  refine (support_convolution_subset _).trans ?_
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
  rw [(streamMollifier n).support_normed_eq, mem_ball, dist_zero_right] at hy
  have hz' := compactStream_support n k hz
  rw [mem_ball, dist_zero_right] at hz'
  rw [mem_closedBall, dist_zero_right]
  have hy' : ‖y‖ ≤ 1 := hy.le.trans (inv_le_one_of_one_le₀ (by change 1 ≤ (n : ℝ) + 1; exact le_add_of_nonneg_left (Nat.cast_nonneg n)))
  linarith only [norm_add_le y z, hy', hz']

private theorem convolvedStream_smooth (n : ℕ) {k : Vec d → Mat d} (hk : Continuous k) :
    ContDiff ℝ (⊤ : ℕ∞) (convolvedStream n k) :=
  (streamMollifier n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (streamMollifier n).contDiff_normed (compactStream_continuous n hk).locallyIntegrable

private theorem stream_integrand_integrable (n : ℕ) {a : Vec d → Mat d} (ha : Continuous a)
    (x : Vec d) : Integrable (fun y : Vec d =>
      (streamMollifier n).normed volume y • compactStream n a (x - y)) := by
  have hc : Continuous (fun y : Vec d =>
      (streamMollifier n).normed volume y • compactStream n a (x - y)) :=
    (streamMollifier n).continuous_normed.smul
      ((compactStream_continuous n ha).comp (continuous_const.sub continuous_id))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((streamMollifier (d := d) n).hasCompactSupport_normed (μ := volume))
  intro y hy
  exact subset_closure (fun hz => hy (by simp only [hz, zero_smul]))

private theorem convolvedStream_bound (n : ℕ) {k l : Vec d → Mat d}
    (hk : Continuous k) (hl : Continuous l) {M : ℝ} (hM : 0 ≤ M)
    (hkl : ∀ x ∈ closedBall (0 : Vec d) ((n : ℝ) + 2), ‖k x - l x‖ ≤ M) (x : Vec d) :
    ‖convolvedStream n k x - convolvedStream n l x‖ ≤ M := by
  let b := (streamMollifier (d := d) n).normed volume
  change ‖(∫ y, b y • compactStream n k (x - y)) -
      (∫ y, b y • compactStream n l (x - y))‖ ≤ M
  rw [← integral_sub (stream_integrand_integrable n hk x) (stream_integrand_integrable n hl x)]
  have hb : ∀ y, 0 ≤ b y := (streamMollifier n).nonneg_normed
  have hbound (z : Vec d) : ‖compactStream n k z - compactStream n l z‖ ≤ M := by
    by_cases hz : z ∈ ball (0 : Vec d) ((n : ℝ) + 2)
    · rw [compactStream, compactStream, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (streamCutoff n).nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) (streamCutoff n).le_one |>.trans
        (hkl z (ball_subset_closedBall hz))
    · have hzero : (streamCutoff n : Vec d → ℝ) z = 0 :=
        notMem_support.mp (by
          rw [(streamCutoff n).support_eq]
          exact hz)
      simpa only [compactStream, hzero, zero_smul, sub_self, norm_zero] using hM
  calc
    _ ≤ ∫ y, b y * M :=
      norm_integral_le_of_norm_le ((streamMollifier n).integrable_normed.mul_const M)
        (.of_forall fun y => by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hb y)]
          exact mul_le_mul_of_nonneg_left (hbound (x - y)) (hb y))
    _ = M := by rw [integral_mul_const, (streamMollifier n).integral_normed, one_mul]

private theorem convolvedStream_skew (n : ℕ) {k : Vec d → Mat d} (hk : Continuous k)
    (hs : ∀ x, matTranspose (k x) = -k x) (x : Vec d) :
    matTranspose (convolvedStream n k x) = -convolvedStream n k x := by
  let : @CompleteSpace (Mat d) Matrix.normedAddCommGroup.toUniformSpace :=
    FiniteDimensional.complete ℝ _
  let T : Mat d →L[ℝ] Mat d :=
    (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ ℝ).toLinearMap.toContinuousLinearMap
  let F (y : Vec d) := (streamMollifier n).normed volume y • compactStream n k (x - y)
  have hi : Integrable F (volume : Measure (Vec d)) := stream_integrand_integrable n hk x
  change T (∫ y, F y) = -(∫ y, F y)
  calc
    _ = ∫ y, T (F y) := (T.integral_comp_comm hi).symm
    _ = ∫ y, -F y := by
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      dsimp only [F]
      rw [map_smul, compactStream, map_smul]
      change (streamMollifier n).normed volume y •
        (streamCutoff n (x - y) • matTranspose (k (x - y))) = _
      rw [hs, smul_neg, smul_neg]
    _ = _ := integral_neg _

private theorem convolvedStream_locallyUniformly {k : Vec d → Mat d} (hk : Continuous k) :
    TendstoLocallyUniformly (fun n => convolvedStream n k) k atTop := by
  let : @CompleteSpace (Mat d) Matrix.normedAddCommGroup.toUniformSpace :=
    FiniteDimensional.complete ℝ _
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Vec d)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hu := (isCompact_closedBall (0 : Vec d) (R + 1)).uniformContinuousOn_of_continuous
    hk.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2) (half_pos hε)
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hn
  have hR' : ∀ᶠ n : ℕ in atTop, R + 1 ≤ (n : ℝ) + 1 :=
    hn.eventually_ge_atTop _
  filter_upwards [hR', ht.eventually (gt_mem_nhds hδ)] with n hnR hnδ
  intro x hx
  have hxR := hR hx
  have hxN := closedBall_subset_closedBall (by linarith : R ≤ (n : ℝ) + 1) hxR
  have hone (z : Vec d) (hz : z ∈ closedBall 0 ((n : ℝ) + 1)) :
      compactStream n k z = k z := by
    rw [compactStream, (streamCutoff n).one_of_mem_closedBall hz, one_smul]
  have hnear (z : Vec d) (hz : z ∈ ball x (streamMollifier (d := d) n).rOut) :
      dist (compactStream n k z) (compactStream n k x) ≤ ε / 2 := by
    have hr : (streamMollifier (d := d) n).rOut ≤ 1 :=
      inv_le_one_of_one_le₀ (by change 1 ≤ (n : ℝ) + 1; exact le_add_of_nonneg_left (Nat.cast_nonneg n))
    have hz' : z ∈ closedBall 0 (R + 1) := by
      exact (dist_triangle z x 0).trans (by linarith only [mem_ball.mp hz, mem_closedBall.mp hxR, hr])
    rw [hone x hxN, hone z (closedBall_subset_closedBall hnR hz')]
    exact (hδ' z hz' x (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) hxR)
      ((mem_ball.mp hz).trans hnδ)).le
  have h := (streamMollifier n).dist_normed_convolution_le (μ := (volume : Measure (Vec d)))
    (compactStream_continuous n hk).aestronglyMeasurable hnear
  rw [hone x hxN] at h
  rw [dist_comm]
  exact h.trans_lt (half_lt_self hε)

private theorem measurable_of_compactStream_bound {A X Y : Type*} [MeasurableSpace A]
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {u : A → X} {v : A → Y} (hu : Measurable u)
    (hbound : ∀ a b, dist (v a) (v b) ≤ dist (u a) (u b)) :
    Measurable v := by
  have hv (x : range u) : ∃! y, ∀ a, u a = x.1 → v a = y := by
    obtain ⟨a, ha⟩ := x.2
    exact ⟨v a, fun b hb => (Metric.inseparable_iff.mpr (le_antisymm
      ((hbound b a).trans (by rw [hb, ha, dist_self])) dist_nonneg)).eq,
      fun y hy => (hy a ha).symm⟩
  let g (x : range u) : Y := (hv x).choose
  have hg (a : A) : g ⟨u a, mem_range_self a⟩ = v a :=
    ((hv _).choose_spec.1 a rfl).symm
  have hLip : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    rw [hg, hg, NNReal.coe_one, one_mul]
    exact hbound a b
  have he : (fun a => g ⟨u a, mem_range_self a⟩) = v := funext hg
  rw [← he]
  exact hLip.continuous.measurable.comp hu.subtype_mk

/-- Mollification with deterministic cutoffs produces measurable compact restrictions. -/
theorem exists_measurable_smoothStream_approximation {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) :
    ∃ (h : ℕ → OmegaReg d gamma → SmoothStream d)
      (K : ℕ → Set (Vec d)) (hK : ∀ n, IsCompact (K n)),
      (∀ n j, tsupport (h n j).1 ⊆ K n) ∧
      (∀ j, Approximates (fun n => h n j) (fun x => -anchoredStream hg j x)) ∧
      ∀ n,
        let : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK n)
        Measurable (fun j : OmegaReg d gamma =>
          (⟨fun x : K n => (h n j).1 x, (h n j).2.1.continuous.comp continuous_subtype_val⟩ :
            C(K n, Mat d))) := by
  let k (j : OmegaReg d gamma) := fun x => -anchoredStream hg j x
  have hk (j : OmegaReg d gamma) : Continuous (k j) := (Viscous.anchoredStream_continuous hg j).neg
  let K (n : ℕ) := closedBall (0 : Vec d) ((n : ℝ) + 3)
  let h (n : ℕ) (j : OmegaReg d gamma) : SmoothStream d :=
    ⟨convolvedStream n (k j), convolvedStream_smooth n (hk j),
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (convolvedStream_support n (k j)),
      convolvedStream_skew n (hk j) fun x => by
        change matTranspose (-anchoredStream hg j x) = -(-anchoredStream hg j x)
        rw [show matTranspose (-anchoredStream hg j x) = -matTranspose (anchoredStream hg j x) from rfl,
          Viscous.anchoredStream_skew hg j x]⟩
  refine ⟨h, K, fun _ => isCompact_closedBall _ _, fun n j => convolvedStream_support n (k j),
    fun j => convolvedStream_locallyUniformly (hk j), fun n => ?_⟩
  let : CompactSpace (K n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let L := closedBall (0 : Vec d) ((n : ℝ) + 2)
  let : CompactSpace L := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let u := Viscous.anchoredStreamRestrict hg L
  have hu : Measurable u := Viscous.measurable_anchoredStreamRestrict hg L (isCompact_closedBall _ _)
  apply measurable_of_compactStream_bound hu
  intro j j'
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro x
  rw [dist_eq_norm]
  apply convolvedStream_bound n (hk j) (hk j') dist_nonneg _ x.1
  intro z hz
  have hz' := (ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist (u j) (u j'))) ⟨z, hz⟩
  simpa only [dist_eq_norm, u, Viscous.anchoredStreamRestrict_apply, k, neg_sub_neg,
    norm_sub_rev] using hz'

end

end SpontaneousStochasticity.Yaglom
