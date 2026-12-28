module

public import SpontaneousStochasticity.Deductions.Commutator.Inputs
public import SpontaneousStochasticity.Deductions.Commutator.Tests
public import SpontaneousStochasticity.Deductions.Commutator.Convergence
public import SpontaneousStochasticity.Endpoint.NegativeMultiplier
import SpontaneousStochasticity.Endpoint.DerivativeBesselMap
public import SpontaneousStochasticity.Endpoint.ModulusHolder

/-! # Sobolev duality and summation of differentiated frequency bands -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open scoped SchwartzMap Convolution ContDiff
open Function LineDeriv TemperedDistribution

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

local notation "B" => besselPotential E ℂ

/-- The properties of the multiplier and its adjoint needed for duality. -/
@[expose] def Multiplies (θ : ℝ) (b : E → ℝ) (T : L² →L[ℂ] L²) : Prop :=
  (∀ (f t g x : L²), B θ (ι₂ f) = ι₂ t →
    (∀ᵐ y ∂volume, g y = b y • f y) → B θ (ι₂ g) = ι₂ x → T t = x) ∧
  ∀ (g w v : L²), (∀ᵐ y ∂volume, w y = b y • g y) →
    B (-θ) (ι₂ g) = ι₂ v → B (-θ) (ι₂ w) = ι₂ (ContinuousLinearMap.adjoint T v)

/-- The coefficient bound is needed only for the existence of the multiplier. -/
theorem multiplier (hpos : Positive (d := d)) (hneg : Negative (d := d)) (hpl : ∀ u : L², ‖𝓕 u‖ = ‖u‖)
    {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) {b : E → ℝ} {A M : ℝ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hb : ∀ x, ‖b x‖ ≤ M)
    (hmod : ∀ l x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖b x - b y‖ ≤ A * endpointModulus γ l) :
    ∃ T : L² →L[ℂ] L², Multiplies (3 * γ / 4) b T ∧
      ∀ (D : 𝓢'(E, ℂ)) (v : L²), B (-(3 * γ / 4)) D = ι₂ v →
        ∃ J : 𝓢'(E, ℂ), B (-(3 * γ / 4)) J = ι₂ (ContinuousLinearMap.adjoint T v) := by
  obtain ⟨R, hR, hbound, hholder⟩ := exists_holder_bound_of_endpointModulus
    (β := 7 * γ / 8) (by linarith) (by linarith) b A M hA hM hb hmod
  obtain ⟨_, _, ht⟩ := exists_positive_bessel_multiplier_clm («E» := E)
    (θ := 3 * γ / 4) (β := 7 * γ / 8)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨T, _, hT⟩ := ht b R hR hbound hholder
  exact ⟨T, hT, dual_product hpos hneg hpl (θ := 3 * γ / 4) (β := 7 * γ / 8)
    (by linarith) (by linarith) (by linarith) hR hbound hholder hT.1⟩

theorem product_density {b : E → ℝ} (hb : Continuous b) {M : ℝ} (hM : ∀ x, ‖b x‖ ≤ M)
    (v : L²) : ∃ w : L², ∀ᵐ x ∂volume, w x = b x • v x := by
  have hm := hb.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)
  have h : MemLp (fun x => b x • v x) 2 volume := by
    apply MemLp.of_le_mul (c := M) (Lp.memLp v) hm
    filter_upwards with x
    change ‖b x • v x‖ ≤ M * ‖v x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  exact ⟨h.toLp _, h.coeFn_toLp⟩

/-- Both series converge as tempered distributions, before testing against a kernel. -/
theorem flux_series {γ θ : ℝ} (hs : 1 - θ < 1 - γ / 2)
    {b : E → ℝ} (hb : Continuous b) {M : ℝ} (hM : ∀ x, ‖b x‖ ≤ M)
    {T : L² →L[ℂ] L²} (hT : Multiplies θ b T)
    (hdual : ∀ (D : 𝓢'(E, ℂ)) (v : L²), B (-θ) D = ι₂ v →
      ∃ J : 𝓢'(E, ℂ), B (-θ) J = ι₂ (ContinuousLinearMap.adjoint T v))
    {u : L²} (hu : MemLogarithmicEndpoint γ u)
    {m : E} (v : ℕ → L²) (hv : ∀ l, lineDerivOp m (ι₂ (band u l)) = ι₂ (v l)) :
    ∃ (J : 𝓢'(E, ℂ)) (z : L²) (w : ℕ → L²),
      B (-θ) (lineDerivOp m (ι₂ u)) = ι₂ z ∧ B (-θ) J = ι₂ (ContinuousLinearMap.adjoint T z) ∧
      (∀ l, ∀ᵐ x ∂volume, w l x = b x • v l x) ∧
      HasSum (fun l => ι₂ (v l)) (lineDerivOp m (ι₂ u)) ∧ HasSum (fun l => ι₂ (w l)) J := by
  obtain ⟨t, ht, ht', hsum⟩ := sum_bands_sobolev hu hs
  obtain ⟨D, hD⟩ := exists_bessel_derivative_clm (1 - θ) m
  have ho : (1 - θ) - 1 = -θ := by ring
  have hz := hD t (ι₂ u) ht
  rw [ho] at hz
  have hvb (l : ℕ) : B (-θ) (ι₂ (v l)) = ι₂ (D (band t l)) := by
    simpa only [ho, hv] using hD (band t l) (ι₂ (band u l)) (ht' l)
  choose w hw using fun l => product_density hb hM (v l)
  let P := B θ ∘L ι₂ ∘L D
  let Q := B θ ∘L ι₂ ∘L ContinuousLinearMap.adjoint T ∘L D
  obtain ⟨J, hJ⟩ := hdual _ _ hz
  refine ⟨J, D t, w, hz, hJ, hw, ?_, ?_⟩
  · have he (l : ℕ) : P (band t l) = ι₂ (v l) :=
      ((besselPotential_neg_apply_eq_iff θ _ _).mp (hvb l))
    rw [← (besselPotential_neg_apply_eq_iff θ _ _).mp hz]
    change HasSum _ (P t)
    simpa only [Function.comp_def, he] using hsum.map P P.continuous
  · have he (l : ℕ) : Q (band t l) = ι₂ (w l) :=
      ((besselPotential_neg_apply_eq_iff θ _ _).mp (hT.2 _ _ _ (hw l) (hvb l)))
    rw [← (besselPotential_neg_apply_eq_iff θ _ _).mp hJ]
    change HasSum _ (Q t)
    simpa only [Function.comp_def, he] using hsum.map Q Q.continuous

end

end SpontaneousStochasticity.Deductions.Commutator
