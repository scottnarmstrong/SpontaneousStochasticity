module

public import SpontaneousStochasticity.Endpoint.NegativeMultiplier
public import SpontaneousStochasticity.Endpoint.PositiveMultiplier
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # Identifying the duality product with an adjoint -/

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

open scoped ComplexInnerProductSpace
local notation "B" => besselPotential E ℂ

@[expose] def Positive : Prop :=
  ∀ {θ β : ℝ}, 0 < θ → θ < β → β ≤ 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : E → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x, ‖b x‖ ≤ M) → (∀ x y, ‖b y - b x‖ ≤ M * ‖y - x‖ ^ β) →
      ∀ (u v : L²), B θ (ι₂ u) = ι₂ v →
        ∃ w z : L², (∀ᵐ x ∂volume, w x = b x • u x) ∧ B θ (ι₂ w) = ι₂ z ∧ ‖z‖ ≤ C * M * ‖v‖

@[expose] def Negative : Prop :=
  ∀ {θ β : ℝ}, 0 < θ → θ < β → β ≤ 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : E → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x, ‖b x‖ ≤ M) → (∀ x y, ‖b y - b x‖ ≤ M * ‖y - x‖ ^ β) →
      ∀ (D : 𝓢'(E, ℂ)) (v : L²), B (-θ) D = ι₂ v →
        ∃! J : 𝓢'(E, ℂ), ∃ z : L², B (-θ) J = ι₂ z ∧ ‖z‖ ≤ C * M * ‖v‖ ∧
          ∀ (u t w x : L²), B θ (ι₂ u) = ι₂ t →
            (∀ᵐ y ∂volume, w y = b y • u y) → B θ (ι₂ w) = ι₂ x →
            ⟪z, t⟫ = ⟪v, x⟫

theorem positive_preimage (hp : ∀ u : L², ‖𝓕 u‖ = ‖u‖) {θ : ℝ} (ht : 0 < θ) (t : L²) :
    ∃ f : L², B θ (ι₂ f) = ι₂ t := by
  suffices ∃ f : L², B (-θ) (ι₂ t) = ι₂ f ∧ ‖f‖ ≤ ‖t‖ by
    obtain ⟨f, hf, _⟩ := this
    exact ⟨f, (besselPotential_neg_apply_eq_iff _ _ _).mp hf⟩
  apply (Fractional.exists_besselPotential_eq_lp_norm_le_iff (-θ) t (norm_nonneg t)).mpr
  have he : (∫⁻ ξ : E, ‖(𝓕 t) ξ‖ₑ ^ 2) = ENNReal.ofReal ‖t‖ ^ 2 := by
    rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _),
      ← Lp.enorm_def, ← ofReal_norm, hp]
  rw [← he]
  apply lintegral_mono
  intro ξ
  refine mul_le_of_le_one_left' ?_
  apply ENNReal.ofReal_le_one.mpr
  simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 by simp) (neg_nonpos.mpr ht.le)

theorem adjoint_eq_of_pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (z v : H) (h : ∀ t, ⟪z, t⟫ = ⟪v, T t⟫) :
    z = ContinuousLinearMap.adjoint T v := by
  apply ext_inner_right ℂ
  intro t
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact h t

/-- The test pairing of the negative-order multiplier determines its
representative for every vector of the positive Sobolev space. -/
theorem dual_product (hpos : Positive (d := d)) (hneg : Negative (d := d)) (hp : ∀ u : L², ‖𝓕 u‖ = ‖u‖)
    {θ β : ℝ} (ht : 0 < θ) (hb : θ < β) (hb' : β ≤ 1)
    {b : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, ‖b x‖ ≤ M)
    (hmod : ∀ x y, ‖b y - b x‖ ≤ M * ‖y - x‖ ^ β)
    {T : L² →L[ℂ] L²} (hT : ∀ f t g x : L², B θ (ι₂ f) = ι₂ t →
      (∀ᵐ y ∂volume, g y = b y • f y) → B θ (ι₂ g) = ι₂ x → T t = x)
    (D : 𝓢'(E, ℂ)) (v : L²) (hv : B (-θ) D = ι₂ v) :
    ∃ J : 𝓢'(E, ℂ), B (-θ) J = ι₂ (ContinuousLinearMap.adjoint T v) := by
  obtain ⟨_, _, hmul⟩ := hpos ht hb hb'
  obtain ⟨_, _, hdual⟩ := hneg ht hb hb'
  obtain ⟨J, ⟨z, hz, _, hpair⟩, _⟩ := hdual b M hM hbound hmod D v hv
  suffices he : z = ContinuousLinearMap.adjoint T v from ⟨J, by rw [hz, he]⟩
  apply adjoint_eq_of_pairing
  intro t
  obtain ⟨f, hf⟩ := positive_preimage hp ht t
  obtain ⟨g, x, hg, hx, _⟩ := hmul b M hM hbound hmod f t hf
  rw [hT f t g x hf hg hx]
  exact hpair f t g x hf hg hx

end

end SpontaneousStochasticity.Deductions.Commutator
