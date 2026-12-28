module

public import SpontaneousStochasticity.Endpoint.Logarithmic
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # Sharp frequency bands and the logarithmic endpoint energy -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open Function MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

/-- The first band includes the origin. -/
@[expose] def shell (l : ℕ) : Set E :=
  {ξ | (l = 0 ∨ (2 : ℝ) ^ l ≤ ‖ξ‖) ∧ ‖ξ‖ < (2 : ℝ) ^ (l+1)}

theorem shell_measurable (l : ℕ) : MeasurableSet (shell (d := d) l) :=
  ((show MeasurableSet {ξ : E | l = 0} by by_cases h : l = 0 <;> simp [h]).union (measurableSet_le measurable_const measurable_norm)).inter
    (measurableSet_lt measurable_norm measurable_const)

theorem shell_disjoint : Pairwise (Disjoint on (shell (d := d))) := by
  suffices ∀ i j : ℕ, i < j → Disjoint (shell (d := d) i) (shell j) from
    fun i j h => (lt_or_gt_of_ne h).elim (this i j) (fun h => (this j i h).symm)
  intro i j h
  apply Set.disjoint_left.mpr
  intro ξ hi hj
  exact hi.2.not_ge ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h).trans
    (hj.1.resolve_left (by omega)))

/-- Inverse Plancherel projection onto a half-open annulus. -/
def band (u : L²) (l : ℕ) : L² :=
  𝓕⁻ (((Lp.memLp (𝓕 u : L²)).indicator (shell_measurable l)).toLp ((shell l).indicator (𝓕 u : L²)))

theorem fourier_band (u : L²) (l : ℕ) :
    (𝓕 (band u l) : L²) =ᵐ[volume] (shell l).indicator (𝓕 u : L²) := by
  unfold band
  rw [FourierTransform.fourier_fourierInv_eq]
  exact MemLp.coeFn_toLp _

/-- On one shell the logarithm costs at most a square root of the index. -/
theorem shell_weight {γ : ℝ} (hγ : γ ≤ 1) {l : ℕ} {ξ : E} (h : ξ ∈ shell l) :
    ((2 : ℝ) ^ l) ^ (2 * (1 - γ / 2)) / Real.sqrt (1 + (l : ℝ)) ≤
      Real.sqrt (Real.log (Real.exp 1 + 2)) * endpointFourierWeight γ ‖ξ‖ := by
  have ha : 1 ≤ Real.exp 1 + 2 := by linarith [Real.exp_pos 1]
  have hb : (2 : ℝ) ≤ Real.exp 1 + 2 := by linarith [Real.exp_pos 1]
  have hl : Real.exp 1 + ‖ξ‖ ≤ (Real.exp 1 + 2) ^ (l+1) := by
    rw [pow_succ, mul_add]
    apply add_le_add
    · exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ ha)
    · have ht := h.2.le
      rw [pow_succ] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hb l) (by norm_num))
  have hs := Real.sqrt_le_sqrt (Real.log_le_log (by positivity) hl)
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one, add_comm (l : ℝ),
    Real.sqrt_mul (by positivity)] at hs
  have hp : (0 : ℝ) < Real.log (Real.exp 1 + ‖ξ‖) :=
    Real.log_pos (by linarith [Real.add_one_le_exp 1, norm_nonneg ξ])
  unfold endpointFourierWeight
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    Real.rpow_mul (by positivity), Real.rpow_two]
  have ht : ((2 : ℝ) ^ l) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
    rcases h.1 with h0 | h0
    · simp [h0]
    · exact (pow_le_pow_left₀ (by positivity) h0 2).trans (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul (Real.rpow_le_rpow (by positivity) ht (by linarith)) hs
    (by positivity) (by positivity)).trans_eq (by ring)

theorem shell_norm (u : L²) (l : ℕ) :
    ‖band u l‖ ^ 2 = ∫ ξ in shell l, ‖(𝓕 u) ξ‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq (band u l), ← real_inner_self_eq_norm_sq, L2.inner_def,
    ← integral_indicator (shell_measurable l)]
  apply integral_congr_ae
  filter_upwards [fourier_band u l] with ξ h
  rw [h, real_inner_self_eq_norm_sq]
  by_cases hx : ξ ∈ shell l <;> simp [hx]

/-- The endpoint integral bounds the full band energy in Lemma 10.8. -/
theorem band_energy {γ : ℝ} (hγ : γ ≤ 1) {u : L²} (hu : MemLogarithmicEndpoint γ u) :
    let a := fun l : ℕ => (2 : ℝ) ^ ((1 - γ / 2) * (l : ℝ)) * ‖band u l‖
    let w := fun l : ℕ => a l ^ 2 / Real.sqrt (1 + (l : ℝ))
    Summable w ∧ (∑' l, w l) ≤ Real.sqrt (Real.log (Real.exp 1 + 2)) *
      ∫ ξ : E, endpointFourierWeight γ ‖ξ‖ * ‖(𝓕 u) ξ‖ ^ 2 := by
  intro a w
  let c := Real.sqrt (Real.log (Real.exp 1 + 2))
  let f := fun ξ : E => endpointFourierWeight γ ‖ξ‖ * ‖(𝓕 u) ξ‖ ^ 2
  have hn (ξ : E) : 0 ≤ f ξ := by unfold f endpointFourierWeight; positivity
  have hf : Integrable f volume := by
    refine ⟨?_, ?_⟩
    · have hm := (Lp.memLp (𝓕 u : L²)).integrable_norm_pow (by norm_num)
      exact (show Measurable (fun ξ : E => endpointFourierWeight γ ‖ξ‖) by
        unfold endpointFourierWeight
        fun_prop).aestronglyMeasurable.mul hm.aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_enorm]
      unfold MemLogarithmicEndpoint at hu
      refine lt_of_le_of_lt (lintegral_mono fun ξ => le_of_eq ?_) hu
      rw [Real.enorm_eq_ofReal (hn ξ)]
      unfold f
      rw [ENNReal.ofReal_mul (by unfold endpointFourierWeight; positivity),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have ht := hasSum_integral_iUnion shell_measurable shell_disjoint hf.integrableOn
  have hw (l : ℕ) : w l ≤ c * ∫ ξ in shell l, f ξ := by
    unfold w a
    rw [mul_pow, shell_norm, mul_div_right_comm, ← integral_const_mul, ← integral_const_mul,
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    refine setIntegral_mono_on (((Lp.memLp (𝓕 u : L²)).integrable_norm_pow
      (by norm_num)).integrableOn.const_mul _) (hf.integrableOn.const_mul c) (shell_measurable l) ?_
    intro ξ h
    unfold f
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    convert shell_weight hγ h using 2
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring_nf
  have hs : Summable w := Summable.of_nonneg_of_le (fun l => by unfold w; positivity) hw
    (ht.summable.mul_left c)
  refine ⟨hs, (hs.tsum_le_tsum hw (ht.summable.mul_left c)).trans ?_⟩
  rw [tsum_mul_left, ht.tsum_eq]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hf (ae_of_all _ hn))
    (Real.sqrt_nonneg _)

end

end SpontaneousStochasticity.Deductions.Commutator
