module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Gaussian limits for continuous fields -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace SpontaneousStochasticity.Deductions.Shells

private theorem centered_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hm : ∀ n, Measurable (X n)) (hy : Measurable Y)
    (hg : ∀ n, HasGaussianLaw (X n) P) (hz : ∀ n, ∫ w, X n w ∂P = 0)
    (ht : ∀ w, Tendsto (fun n => X n w) atTop (𝓝 (Y w))) :
    IsGaussian (P.map Y) := by
  let v := fun n => Var[X n; P].toNNReal
  have hd := tendstoInDistribution_of_ae_tendsto (μ' := P) (X := X) (Z := Y) (fun n => (hm n).aemeasurable)
    hy.aemeasurable (ae_of_all _ ht)
  let f := charFun (P.map Y)
  have hc (t : ℝ) : Tendsto (fun n => Complex.exp (-((v n : ℝ) : ℂ) * t ^ 2 / 2))
      atTop (𝓝 (f t)) := by
    have h := hd.tendsto_charFun t
    simp only [fun n => (hg n).map_eq_gaussianReal, hz, charFun_gaussianReal,
      Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, neg_div, neg_mul] at h ⊢
    exact h
  have hf : f 0 ≠ 0 := by simp [f]
  have hev := (continuous_charFun (μ := P.map Y)).continuousAt (x := 0)
  obtain ⟨s, hs, hs'⟩ := ((eventually_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ) : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0).and
    ((hev.eventually_ne hf).filter_mono nhdsWithin_le_nhds)).exists
  let b := -Real.log ‖f s‖ * 2 / s ^ 2
  have hv : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 b) := by
    refine ((((hc s).norm.log (norm_ne_zero_iff.mpr hs')).neg.mul_const 2).div_const
      (s ^ 2)).congr fun n => ?_
    simp only [Complex.norm_exp, Real.log_exp]
    have hr : (-((v n : ℝ) : ℂ) * (s : ℂ) ^ 2 / 2).re =
      -(v n : ℝ) * s ^ 2 / 2 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hr]
    change s ≠ 0 at hs
    field_simp
  have hb : 0 ≤ b := ge_of_tendsto' hv fun n => (v n).coe_nonneg
  let q : NNReal := ⟨b, hb⟩
  have := instIsProbabilityMeasureGaussianReal 0 q
  have he : P.map Y = gaussianReal 0 q := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, ← neg_div, ← neg_mul]
    exact tendsto_nhds_unique (hc t)
      (((hv.ofReal.neg.mul_const ((t : ℂ) ^ 2)).div_const 2).cexp)
  rw [he]
  exact isGaussian_gaussianReal 0 q
variable {K E : Type} [MetricSpace K] [CompactSpace K] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

private theorem sample_operator (r : ℝ) (hr : 0 < r) :
    ∃ (I : Finset K) (A : (I → E) →ₗ[ℝ] C(K, E)), ∀ (f : C(K, E)) (ε : ℝ), 0 ≤ ε →
      (∀ x y, dist x y < r → dist (f x) (f y) < ε) →
      ‖A (fun i => f i) - f‖ ≤ ε := by
  obtain ⟨s, -, hs, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_univ (X := K)).totallyBounded r hr
  let I := hs.toFinset
  let w (i : I) (x : K) := max (r - dist x i.val) 0
  have hw (i : I) (x : K) : 0 ≤ w i x := le_max_right _ _
  have hp (x : K) : 0 < ∑ i, w i x := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    exact Finset.sum_pos' (fun i _ => hw i x)
      ⟨⟨y, hs.mem_toFinset.mpr hy⟩, Finset.mem_univ _, lt_max_of_lt_left
        (sub_pos.mpr (Metric.mem_ball.mp hxy))⟩
  let p (x : K) (i : I) := w i x / ∑ j, w j x
  have hsum (x : K) : ∑ i, p x i = 1 := by
    simp only [p, ← Finset.sum_div, div_self (hp x).ne']
  have hc (i : I) : Continuous (fun x => p x i) := by
    unfold p w
    exact Continuous.div (by fun_prop) (by fun_prop) fun x => (hp x).ne'
  let A : (I → E) →ₗ[ℝ] C(K, E) :=
    { toFun := fun z => ⟨fun x => ∑ i, p x i • z i, by fun_prop⟩
      map_add' := by intros; ext; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c z
        ext x
        simp [Finset.smul_sum, smul_comm c] }
  refine ⟨I, A, fun f ε hε h => ((A _ - f).norm_le hε).2 fun x => ?_⟩
  change ‖∑ i, p x i • f i.val - f x‖ ≤ ε
  rw [show (∑ i, p x i • f i.val) - f x = ∑ i, p x i • (f i.val - f x) by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, p x i * ε := by
      apply Finset.sum_le_sum
      intro i _
      have hn := div_nonneg (hw i x) (hp x).le
      rw [norm_smul, Real.norm_of_nonneg hn]
      by_cases hi : dist i.val x < r
      · exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (h _ _ hi).le) hn
      · simp [p, w, dist_comm x i.val, max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
    _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]

/-- A continuous random field is Gaussian if all finite samples have centered
Gaussian linear projections. Continuous partitions recover every dual projection. -/
public theorem gaussian_continuous [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → C(K, E)} (hm : Measurable F)
    (hg : ∀ (I : Finset K) (L : (I → E) →L[ℝ] ℝ),
      HasGaussianLaw (fun w => L (fun i => F w i)) P ∧
        ∫ w, L (fun i => F w i) ∂P = 0) : IsGaussian (P.map F) := by
  obtain ⟨r, -, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose I A h using fun n => sample_operator (K := K) (E := E) (r n) (hr n)
  apply isGaussian_of_isGaussian_map
  intro L
  rw [Measure.map_map L.measurable hm]
  let X := fun n w => L (A n (fun i => F w i))
  have hx (n : ℕ) := hg (I n) (L.comp (A n).toContinuousLinearMap)
  refine centered_limit (X := X) ?_ (L.measurable.comp hm) (fun n => (hx n).1)
    (fun n => (hx n).2) fun w => L.continuous.continuousAt.tendsto.comp ?_
  · intro n
    exact (L.comp (A n).toContinuousLinearMap).measurable.comp
      (Measurable.of_eval fun i : I n => (ContinuousMap.measurable_eval i.val).comp hm)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (F w).continuous) (ε / 2) (by positivity)
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
    rw [dist_eq_norm]
    exact (h n (F w) _ (by positivity : 0 ≤ ε / 2)
      (fun _ _ hxy => hd (hxy.trans hn))).trans_lt (half_lt_self hε)
