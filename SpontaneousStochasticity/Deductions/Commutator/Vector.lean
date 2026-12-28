module

public import SpontaneousStochasticity.Deductions.Commutator.Scalar
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Finite-dimensional norm estimates for the commutator -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open scoped SchwartzMap Convolution ContDiff
open MeasureTheory.Measure Function LineDeriv TemperedDistribution

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

open scoped Matrix.Norms.Elementwise
local notation "Y" => EuclideanSpace ℂ (Fin d)
local notation "e" i => EuclideanSpace.single (𝕜 := ℝ) i 1
local notation "B" => besselPotential E ℂ
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

theorem pointwise_sum {ι : Type*} [Fintype ι] {Z : Type*} [NormedAddCommGroup Z]
    {f : ι → E → Z} (hf : ∀ i, MemLp (f i) 2 volume) :
    MemLp (fun x => ∑ i, f i x) 2 volume ∧
    lpNorm (fun x => ∑ i, f i x) 2 volume ≤ ∑ i, lpNorm (f i) 2 volume := by
  refine ⟨memLp_finsetSum _ (fun i _ => hf i), ?_⟩
  rw [show (fun x => ∑ i, f i x) = ∑ i, f i from funext fun _ => (Finset.sum_apply ..).symm]
  exact lpNorm_sum_le (fun i _ => hf i) (by norm_num)

theorem vector_norm {f : Fin d → E → ℂ} (hf : ∀ i, MemLp (f i) 2 volume) :
    MemLp (fun x => WithLp.toLp 2 (fun i => f i x) : E → Y) 2 volume ∧
    lpNorm (fun x => WithLp.toLp 2 (fun i => f i x) : E → Y) 2 volume ≤
      ∑ i, lpNorm (f i) 2 volume := by
  have ht := pointwise_sum (f := fun i x => ‖f i x‖) fun i => (hf i).norm
  refine ⟨memLp_piLp_iff.mpr hf, (lpNorm_mono_real ht.1 ?_).trans (ht.2.trans_eq ?_)⟩
  · intro x
    have he : (WithLp.toLp 2 (fun i => f i x) : Y) = ∑ i, PiLp.single 2 i (f i x) := by
      apply WithLp.ofLp_injective
      rw [WithLp.ofLp_sum]
      funext i
      simp [Finset.sum_apply, PiLp.ofLp_single, Pi.single_apply]
    rw [he]
    simpa using norm_sum_le Finset.univ (fun i => (PiLp.single 2 i (f i x) : Y))
  · exact Finset.sum_congr rfl fun i _ => lpNorm_norm (hf i).aestronglyMeasurable _

theorem distribution_sum (J : Fin d → 𝓢'(E, ℂ)) (ψ : 𝓢(E, ℂ)) :
    (∑ i, J i) ψ = ∑ i, J i ψ := by
  suffices ∀ s : Finset (Fin d), (∑ i ∈ s, J i) ψ = ∑ i ∈ s, J i ψ from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

@[expose] def energy (γ : ℝ) (u : L²) :=
  ∫ ξ : E, endpointFourierWeight γ ‖ξ‖ * ‖(𝓕 u) ξ‖ ^ 2

@[expose] def factor (γ : ℝ) := (1 + (∑' i : ℤ, major γ i) ^ 2) * Real.sqrt (Real.log (Real.exp 1 + 2))

theorem factor_pos (γ : ℝ) : 0 < factor γ := by
  have ht := Real.log_pos (show (1 : ℝ) < Real.exp 1 + 2 by linarith [Real.exp_pos 1])
  unfold factor
  positivity

theorem envelope_pos (γ : ℝ) (u : L²) (n : ℕ) : 0 ≤ envelope γ (coeff γ u) n :=
  tsum_nonneg fun l => by unfold endpointKernel coeff; positivity

theorem weighted_series {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) {u : L²}
    (hu : MemLogarithmicEndpoint γ u) {P Q : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hh : ∀ n, 0 ≤ g n)
    (hF : ∀ n, f n ≤ P * cost γ n * envelope γ (coeff γ u) n)
    (hG : ∀ n, g n ≤ Q * freq γ n * envelope γ (coeff γ u) n) :
    let t := fun n => f n * g n / (1 + (n : ℝ))
    Summable t ∧ (∑' n, t n) ≤ (1 + P * Q) * factor γ * energy γ u := by
  intro t
  let a := coeff γ u
  let w := fun n => envelope γ a n ^ 2 / Real.sqrt (1 + (n : ℝ))
  have hs := scale_sum hg' hu
  have hs2 := (summable_endpoint_weighted_convolution hg a (coeff_nonneg γ u) hs.1).2
  have hw : Summable w := by
    simpa only [w, sq] using summable_endpoint_weighted_product (envelope γ a) (envelope γ a)
      (envelope_pos γ u) (envelope_pos γ u) hs2 hs2
  have ht (n : ℕ) : t n ≤ P * Q * w n := by
    refine (div_le_div_of_nonneg_right (mul_le_mul (hF n) (hG n) (hh n)
      (mul_nonneg (by unfold cost; positivity) (envelope_pos γ u n))) (by positivity)).trans_eq ?_
    have he : cost γ n * freq γ n = Real.sqrt (1 + (n : ℝ)) := by
      unfold cost freq
      rw [mul_right_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -γ * (n : ℝ) / 2 + γ * n / 2 = 0 by ring, Real.rpow_zero, one_mul]
    have hr : 0 < Real.sqrt (1 + (n : ℝ)) := by positivity
    unfold w a
    rw [show (1 + (n : ℝ)) = Real.sqrt (1 + (n : ℝ)) ^ 2 from
      (Real.sq_sqrt (by positivity)).symm]
    rw [Real.sqrt_sq hr.le, ← he]
    have hh' : 0 < cost γ n * freq γ n := he.symm ▸ hr
    field_simp
  have hn (n : ℕ) : 0 ≤ t n := div_nonneg (mul_nonneg (hf n) (hh n)) (by positivity)
  have hh' := hw.mul_left (P * Q)
  have hs' := Summable.of_nonneg_of_le hn ht hh'
  refine ⟨hs', (hs'.tsum_le_tsum ht hh').trans ?_⟩
  rw [tsum_mul_left]
  have hw' : 0 ≤ ∑' l, a l ^ 2 / Real.sqrt (1 + (l : ℝ)) := tsum_nonneg fun _ => by positivity
  have hv := hw'.trans hs.2
  unfold factor energy
  rw [mul_assoc (1 + P * Q), mul_assoc (1 + _ ^ 2)]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    ((young_energy hg a (coeff_nonneg γ u) hs.1).trans
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) hs.2 hw' (by positivity)))
    (tsum_nonneg fun _ => by unfold w; positivity) (by positivity)

end

end SpontaneousStochasticity.Deductions.Commutator
