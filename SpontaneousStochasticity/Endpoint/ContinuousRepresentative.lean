module

public import SpontaneousStochasticity.Endpoint.MollifierDerivative
public import SpontaneousStochasticity.Endpoint.ScaleAlgebra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Continuous representatives of essentially bounded dyadic coefficients -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function Filter MeasureTheory
open scoped ENNReal Convolution ContDiff Topology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem norm_le_everywhere_of_ae {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) {C : ℝ} (h : ∀ᵐ x ∂volume, ‖f x‖ ≤ C) (x : E) : ‖f x‖ ≤ C := by
  by_contra! hBad
  let U := {y : E | C < ‖f y‖}
  have hU : IsOpen U := isOpen_lt continuous_const hf.norm
  have hp := hU.measure_pos volume ⟨x, hBad⟩
  have hz : volume U = 0 := by
    simpa only [U, Set.compl_ofPred, not_le] using (ae_iff.mp h)
  exact hp.ne' hz

private theorem tendsto_endpointModulus_zero {gamma : ℝ} (hγ : 0 < gamma) :
    Tendsto (endpointModulus gamma) atTop (𝓝 0) := by
  let r : ℝ := (2 : ℝ) ^ (-gamma)
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr₀]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hγ)
  have hh : Summable (fun n : ℕ => (1 + (n : ℝ)) * r ^ n) := by
    simp only [add_mul, one_mul]
    exact (summable_geometric_of_norm_lt_one hr).add (by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr)
  apply squeeze_zero (fun n => by unfold endpointModulus; positivity) _ hh.tendsto_atTop_zero
  intro n
  unfold endpointModulus
  have he : (2 : ℝ) ^ (-gamma * (n : ℝ)) = r ^ n := by
    unfold r
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  rw [he, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr₀ _)
  rw [Real.sqrt_eq_rpow]
  exact (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg n))
    (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- An essentially bounded field with the dyadic translation bounds of
§10 has a continuous representative satisfying the same bounds pointwise.
The exceptional set of a translation estimate may depend on the translation. -/
theorem exists_continuous_representative_of_dyadic_ae {gamma : ℝ} (hγ : 0 < gamma)
    (b : E → F) (hb : Measurable b) (A M : ℝ) (hA : 0 ≤ A)
    (hbound : ∀ᵐ x ∂volume, ‖b x‖ ≤ M)
    (hmod : ∀ n y, ‖y‖ ≤ (2 : ℝ)⁻¹ ^ n →
      ∀ᵐ x ∂volume, ‖b (x - y) - b x‖ ≤ A * endpointModulus gamma n) :
    ∃ c : E → F, Continuous c ∧ c =ᵐ[volume] b ∧ (∀ x, ‖c x‖ ≤ M) ∧
      ∀ n x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n → ‖c x - c y‖ ≤ A * endpointModulus gamma n := by
  let Ω (n : ℕ) := A * endpointModulus gamma n
  let S (n : ℕ) := dyadicSmooth n b
  have hΩ : Tendsto Ω atTop (𝓝 0) := by
    simpa only [Ω, mul_zero] using tendsto_const_nhds.mul (tendsto_endpointModulus_zero hγ)
  have hΩ₀ (n : ℕ) : 0 ≤ Ω n := by unfold Ω endpointModulus; positivity
  have hbL : LocallyIntegrable b volume :=
    (memLp_top_of_bound hb.aestronglyMeasurable M hbound).locallyIntegrable (by simp)
  have hS (n : ℕ) : Continuous (S n) := (contDiff_dyadicSmooth_of_locallyIntegrable n hbL).continuous
  have herr (n : ℕ) : ∀ᵐ x ∂volume, ‖S n x - b x‖ ≤ Ω n := by
    let P (x y : E) : Prop := ‖y‖ ≤ (2 : ℝ)⁻¹ ^ n → ‖b (x - y) - b x‖ ≤ Ω n
    have hm : MeasurableSet {z : E × E | P z.1 z.2} := by
      have hset : {z : E × E | P z.1 z.2} =
          {z : E × E | ‖z.2‖ ≤ (2 : ℝ)⁻¹ ^ n}ᶜ ∪
          {z : E × E | ‖b (z.1 - z.2) - b z.1‖ ≤ Ω n} := by
        ext z
        change (_ → _) ↔ ¬ _ ∨ _
        exact imp_iff_not_or
      rw [hset]
      exact (measurableSet_le measurable_snd.norm measurable_const).compl.union
        (measurableSet_le (((hb.comp (measurable_fst.sub measurable_snd)).sub
          (hb.comp measurable_fst)).norm) measurable_const)
    have hP : ∀ᵐ x : E ∂volume, ∀ᵐ y : E ∂volume, P x y := by
      apply (Measure.ae_ae_comm hm).mpr
      refine ae_of_all _ fun y => ?_
      by_cases hy : ‖y‖ ≤ (2 : ℝ)⁻¹ ^ n
      · exact (hmod n y hy).mono fun _ hx _ => hx
      · exact ae_of_all _ fun _ h => (hy h).elim
    filter_upwards [hP] with x hx
    let a := dyadicMollifier (d := d) n
    have ha := (dyadicMollifier_contDiff (d := d) n).continuous.integrable_of_hasCompactSupport
      (μ := volume) (hasCompactSupport_dyadicMollifier n)
    have hi : Integrable (fun y => a y • b (x - y)) volume :=
      (hasCompactSupport_dyadicMollifier n).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (dyadicMollifier_contDiff n).continuous hbL x
    have hi' : Integrable (fun y => a y • (b (x - y) - b x)) volume := by
      simp_rw [smul_sub]
      exact hi.sub (ha.smul_const _)
    have he : S n x - b x = ∫ y, a y • (b (x - y) - b x) ∂volume := by
      simp_rw [smul_sub]
      rw [integral_sub hi (ha.smul_const _), integral_smul_const, integral_dyadicMollifier, one_smul]
      rfl
    rw [he]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae hi'.norm (ha.mul_const (Ω n)) ?_).trans_eq ?_
    · filter_upwards [hx] with y hy
      rw [norm_smul, Real.norm_of_nonneg (dyadicMollifier_nonneg n y)]
      by_cases hy' : ‖y‖ ≤ (2 : ℝ)⁻¹ ^ n
      · exact mul_le_mul_of_nonneg_left (hy hy') (dyadicMollifier_nonneg n y)
      · rw [dyadicMollifier_eq_zero n (le_of_not_ge hy'), zero_mul, zero_mul]
    · rw [integral_mul_const, integral_dyadicMollifier, one_mul]
  have hCauchy (n l : ℕ) (x : E) : ‖S n x - S l x‖ ≤ Ω n + Ω l := by
    apply norm_le_everywhere_of_ae ((hS n).sub (hS l))
    filter_upwards [herr n, herr l] with y h₁ h₂
    change ‖S n y - S l y‖ ≤ _
    rw [show S n y - S l y = (S n y - b y) + -(S l y - b y) by abel]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add h₁ h₂)
  have hEx (x : E) : ∃! c : F, Tendsto (fun n => S n x) atTop (𝓝 c) := by
    have hc : CauchySeq (fun n => S n x) := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      have hh := (tendsto_order.1 hΩ).2 (ε / 2) (by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.1 hh
      refine ⟨N, fun n hn l hl => ?_⟩
      rw [dist_eq_norm]
      exact (hCauchy n l x).trans_lt (by linarith [hN n hn, hN l hl])
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨c, hc, fun y hy => tendsto_nhds_unique hy hc⟩
  let c (x : E) : F := Classical.choose (hEx x)
  have hc (x : E) := (Classical.choose_spec (hEx x)).1
  have hdist (n : ℕ) (x : E) : ‖S n x - c x‖ ≤ Ω n := by
    have hl : Tendsto (fun l : ℕ => ‖S n x - S l x‖) atTop (𝓝 ‖S n x - c x‖) :=
      (((tendsto_const_nhds (x := S n x))).sub (hc x)).norm
    have hr := (tendsto_const_nhds (x := Ω n)).add hΩ
    rw [add_zero] at hr
    exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun l => hCauchy n l x)
  have hUn : TendstoUniformly S c atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    exact ((tendsto_order.1 hΩ).2 ε hε).mono fun n hn x => by
      rw [dist_comm, dist_eq_norm]
      exact (hdist n x).trans_lt hn
  have hcC : Continuous c := hUn.continuous (Frequently.of_forall hS)
  have hcEq : c =ᵐ[volume] b := by
    filter_upwards [(ae_all_iff.2 herr)] with x hx
    have hh := ((hc x).sub (tendsto_const_nhds (x := b x))).norm
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (le_of_tendsto_of_tendsto hh hΩ (Eventually.of_forall hx)) (norm_nonneg _)))
  refine ⟨c, hcC, hcEq, fun x => norm_le_everywhere_of_ae hcC ?_ x, fun n x y hxy => ?_⟩
  · filter_upwards [hcEq, hbound] with y h₁ h₂
    rwa [h₁]
  let t := y - x
  have ht : ‖t‖ ≤ (2 : ℝ)⁻¹ ^ n := by unfold t; rwa [norm_sub_rev]
  have hshift : (fun a : E => c (a - t)) =ᵐ[volume] fun a => b (a - t) :=
    hcEq.comp_tendsto (measurePreserving_sub_right volume t).quasiMeasurePreserving.tendsto_ae
  have hC : Continuous (fun a : E => c (a - t) - c a) :=
    (hcC.comp (continuous_id.sub continuous_const)).sub hcC
  have h := norm_le_everywhere_of_ae hC (C := Ω n) (by
    filter_upwards [hshift, hcEq, hmod n t ht] with a h₁ h₂ h₃
    rw [h₁, h₂]
    exact h₃) y
  have he : y - t = x := by unfold t; abel
  rwa [he] at h

end SpontaneousStochasticity.Endpoint
