module

public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.Endpoint.PositiveMultiplier
import SpontaneousStochasticity.Fractional.BesselNorm
import SpontaneousStochasticity.Fractional.FrozenDuality
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The negative-order multiplier as the adjoint of the positive multiplier -/

public section

namespace SpontaneousStochasticity.Endpoint

open MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ

omit [SecondCountableTopology E] in
private theorem lp_toTempered_injective : Function.Injective (ι₂ : L² → 𝓢'(E, ℂ)) :=
  LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot

omit [SecondCountableTopology E] in
private theorem bessel_inverse (θ : ℝ) (D : 𝓢'(E, ℂ)) : B (-θ) (B θ D) = D := by
  rw [besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
    ContinuousLinearMap.id_apply]

omit [SecondCountableTopology E] in
private theorem bessel_injective (θ : ℝ) : Function.Injective (B θ : 𝓢'(E, ℂ) → 𝓢'(E, ℂ)) := by
  intro D D' h
  simpa only [bessel_inverse] using congrArg (B (-θ)) h

omit [SecondCountableTopology E] in
private theorem exists_positive_bessel_preimage (θ : ℝ) (hθ : 0 ≤ θ) (u : L²) :
    ∃ v : L², (B θ) (ι₂ v) = ι₂ u := by
  have hh : (∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖ ^ (2 : ℕ)) ^ (-θ)) *
      ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) ∂volume) ≤ ENNReal.ofReal ‖u‖ ^ (2 : ℕ) := by
    calc
      _ ≤ ∫⁻ x : E, ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) ∂volume := by
        apply lintegral_mono
        intro x
        dsimp only
        have hf : (1 + ‖x‖ ^ (2 : ℕ)) ^ (-θ) ≤ 1 := by
          exact (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg ‖x‖))
            (neg_nonpos.mpr hθ)).trans_eq (Real.rpow_zero _)
        have hle : ENNReal.ofReal ((1 + ‖x‖ ^ (2 : ℕ)) ^ (-θ)) ≤ 1 :=
          ENNReal.ofReal_le_one.mpr hf
        simpa only [one_mul] using mul_le_mul_left hle (‖(𝓕 u) x‖ₑ ^ (2 : ℕ))
      _ = _ := by
        rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _),
          ← Lp.enorm_def, ← enorm_norm (𝓕 u), Lp.norm_fourier_eq, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg u)]
  obtain ⟨v, hv, _⟩ :=
    (Fractional.exists_besselPotential_eq_lp_norm_le_iff (-θ) u (norm_nonneg u)).mpr hh
  refine ⟨v, ?_⟩
  have he := congrArg (B θ) hv
  simpa only [← Lp.toTemperedDistributionCLM_apply, besselPotential_besselPotential_apply,
    neg_add_cancel, besselPotential_zero, ContinuousLinearMap.id_apply] using he.symm

/-- The Hölder multiplier on positive-order Bessel representatives,
as a continuous linear operator on L². Its adjoint gives the negative product. -/
theorem exists_positive_bessel_multiplier_clm {θ β : ℝ} (hθ : 0 < θ) (hβ : θ < β)
    (hβ' : β ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : E → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x, ‖b x‖ ≤ M) → (∀ x y, ‖b y - b x‖ ≤ M * ‖y - x‖ ^ β) →
      ∃ T : L² →L[ℂ] L², ‖T‖ ≤ C * M ∧
        (∀ (u t w x : L²), B θ (ι₂ u) = ι₂ t →
          (∀ᵐ y ∂volume, w y = b y • u y) → B θ (ι₂ w) = ι₂ x → T t = x) ∧
        ∀ (g w v : L²), (∀ᵐ y ∂volume, w y = b y • g y) →
          B (-θ) (ι₂ g) = ι₂ v →
          B (-θ) (ι₂ w) = ι₂ (ContinuousLinearMap.adjoint T v) := by
  obtain ⟨C, hC, hpos⟩ := exists_positive_bessel_multiplier (E := E) hθ hβ hβ'
  refine ⟨C, hC, fun b M hM hb hb' => ?_⟩
  let R (t x : L²) : Prop :=
    ∃ u w : L², B θ (ι₂ u) = ι₂ t ∧ (∀ᵐ y ∂volume, w y = b y • u y) ∧ B θ (ι₂ w) = ι₂ x
  have huniq {t x x' : L²} (hx : R t x) (hx' : R t x') : x = x' := by
    obtain ⟨u, w, hu, hw, hB⟩ := hx
    obtain ⟨u', w', hu', hw', hB'⟩ := hx'
    have hUU : u = u' :=
      lp_toTempered_injective (bessel_injective θ (hu.trans hu'.symm))
    subst u'
    have hWW : w = w' := Lp.ext (by
      filter_upwards [hw, hw'] with x h₁ h₂
      exact h₁.trans h₂.symm)
    subst w'
    exact lp_toTempered_injective (hB.symm.trans hB')
  have hex (t : L²) : ∃! x : L², R t x := by
    obtain ⟨u, hu⟩ := exists_positive_bessel_preimage θ hθ.le t
    obtain ⟨w, x, hw, hx, _⟩ := hpos b M hM hb hb' u t hu
    exact ⟨x, ⟨u, w, hu, hw, hx⟩, fun _ hy => huniq hy ⟨u, w, hu, hw, hx⟩⟩
  let T₀ (t : L²) : L² := Classical.choose (hex t)
  have hT₀ (t : L²) : R t (T₀ t) := (Classical.choose_spec (hex t)).1
  let T₁ : L² →ₗ[ℂ] L² :=
    { toFun := T₀
      map_add' := fun t t' => by
        obtain ⟨u, w, hu, hw, hbw⟩ := hT₀ t
        obtain ⟨u', w', hu', hw', hbw'⟩ := hT₀ t'
        refine huniq (hT₀ (t + t')) ⟨u + u', w + w', ?_, ?_, ?_⟩
        · simp only [map_add, hu, hu']
        · filter_upwards [hw, hw', Lp.coeFn_add u u', Lp.coeFn_add w w'] with y h₁ h₂ h₃ h₄
          rw [h₄, h₃]
          change w y + w' y = b y • (u y + u' y)
          rw [h₁, h₂, smul_add]
        · simp only [map_add, hbw, hbw']
      map_smul' := fun c t => by
        obtain ⟨u, w, hu, hw, hbw⟩ := hT₀ t
        refine huniq (hT₀ (c • t)) ⟨c • u, c • w, ?_, ?_, ?_⟩
        · simp only [map_smul, hu]
        · filter_upwards [hw, Lp.coeFn_smul c u, Lp.coeFn_smul c w] with y h₁ h₂ h₃
          rw [h₃, h₂]
          change c • w y = b y • (c • u y)
          rw [h₁, smul_comm]
        · simp only [RingHom.id_apply, map_smul, hbw] }
  have hT₁ (t : L²) : ‖T₁ t‖ ≤ (C * M) * ‖t‖ := by
    obtain ⟨u, hu⟩ := exists_positive_bessel_preimage θ hθ.le t
    obtain ⟨w, x, hw, hx, hnorm⟩ := hpos b M hM hb hb' u t hu
    change ‖T₀ t‖ ≤ _
    rw [huniq (hT₀ t) ⟨u, w, hu, hw, hx⟩]
    exact hnorm
  let T := T₁.mkContinuous (C * M) hT₁
  have hT : ‖T‖ ≤ C * M := T₁.mkContinuous_norm_le (mul_nonneg hC hM) hT₁
  have hTapply (u t w x : L²) (hu : B θ (ι₂ u) = ι₂ t)
      (hw : ∀ᵐ y ∂volume, w y = b y • u y) (hx : B θ (ι₂ w) = ι₂ x) : T t = x :=
    huniq (hT₀ t) ⟨u, w, hu, hw, hx⟩
  refine ⟨T, hT, hTapply, fun g w v hw hg => ?_⟩
  obtain ⟨z, hz⟩ := exists_positive_bessel_preimage θ hθ.le w
  have hz' : B (-θ) (ι₂ w) = ι₂ z := by
    simpa only [bessel_inverse] using (congrArg (B (-θ)) hz).symm
  have he : z = ContinuousLinearMap.adjoint T v := by
    apply ext_inner_right ℂ
    intro t
    obtain ⟨u, a, hu, ha, hx⟩ := hT₀ t
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hTx : T t = T₀ t := rfl
    rw [hTx, ← Fractional.inner_eq_inner_opposite_besselPotential θ w u z t hz' hu,
      ← Fractional.inner_eq_inner_opposite_besselPotential θ g a v (T₀ t) hg hx, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw, ha] with y h₁ h₂
    rw [h₁, h₂]
    simp only [RCLike.inner_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring
  exact hz'.trans (congrArg ι₂ he)

/-- Bounded real Hölder multiplication on negative-order Sobolev distributions.
The displayed pairing with every positive-order Bessel representative
determines the product uniquely. -/
theorem exists_negative_bessel_multiplier {θ β : ℝ} (hθ : 0 < θ) (hβ : θ < β)
    (hβ' : β ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : E → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x, ‖b x‖ ≤ M) → (∀ x y, ‖b y - b x‖ ≤ M * ‖y - x‖ ^ β) →
      ∀ (D : 𝓢'(E, ℂ)) (v : L²), B (-θ) D = ι₂ v →
        ∃! J : 𝓢'(E, ℂ), ∃ z : L², B (-θ) J = ι₂ z ∧ ‖z‖ ≤ C * M * ‖v‖ ∧
          ∀ (u t w x : L²), B θ (ι₂ u) = ι₂ t →
            (∀ᵐ y ∂volume, w y = b y • u y) → B θ (ι₂ w) = ι₂ x →
            ⟪z, t⟫ = ⟪v, x⟫ := by
  obtain ⟨C, hC, hT⟩ := exists_positive_bessel_multiplier_clm (E := E) hθ hβ hβ'
  obtain ⟨_, _, hpos⟩ := exists_positive_bessel_multiplier (E := E) hθ hβ hβ'
  refine ⟨C, hC, fun b M hM hb hb' _D v _hD => ?_⟩
  obtain ⟨T, hT, hTapply, _⟩ := hT b M hM hb hb'
  let z := ContinuousLinearMap.adjoint T v
  let J := B θ (ι₂ z)
  have hpair (u t w x : L²) (hu : B θ (ι₂ u) = ι₂ t)
      (hw : ∀ᵐ y ∂volume, w y = b y • u y) (hx : B θ (ι₂ w) = ι₂ x) : ⟪z, t⟫ = ⟪v, x⟫ := by
    have hTx : T t = x := hTapply u t w x hu hw hx
    rw [show z = ContinuousLinearMap.adjoint T v from rfl, ContinuousLinearMap.adjoint_inner_left, hTx]
  refine ⟨J, ⟨z, bessel_inverse θ _, ?_, hpair⟩, ?_⟩
  · have hnorm : ‖ContinuousLinearMap.adjoint T‖ = ‖T‖ :=
      ContinuousLinearMap.adjoint.norm_map T
    exact ((ContinuousLinearMap.adjoint T).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hnorm.trans_le hT) (norm_nonneg v))
  · rintro J' ⟨z', hz', _, hpair'⟩
    have he : z' = z := by
      apply ext_inner_right ℂ
      intro t
      obtain ⟨u, hu⟩ := exists_positive_bessel_preimage θ hθ.le t
      obtain ⟨w, x, hw, hx, _⟩ := hpos b M hM hb hb' u t hu
      exact (hpair' u t w x hu hw hx).trans (hpair u t w x hu hw hx).symm
    rw [he] at hz'
    exact bessel_injective (-θ) (hz'.trans (bessel_inverse θ _).symm)

end SpontaneousStochasticity.Endpoint
