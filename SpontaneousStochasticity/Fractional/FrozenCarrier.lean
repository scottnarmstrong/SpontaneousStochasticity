module

public import SpontaneousStochasticity.Fractional.NormComparison
public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
public import SpontaneousStochasticity.Statements.Defs.OpenCube

/-! # Fractional norm comparison on the real Sobolev carrier -/

public section

namespace SpontaneousStochasticity.Fractional

open Homogenization MeasureTheory FourierTransform
open scoped ENNReal

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)

/-- The Euclidean energy written as the double integral of the difference
quotient, with the exponent `d + 2*s` used in the paper. -/
theorem fractionalEnergy_euclidean_eq {d : ℕ} (s : ℝ) (μ : Measure (Eucl d))
    (g : (Eucl d) → ℝ) :
    fractionalEnergy s μ g =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal
        (‖g x - g y‖ ^ (2 : ℕ) / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ∂μ ∂μ := by
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← div_eq_mul_inv, finrank_euclideanSpace_fin, norm_sub_rev (g y) (g x), norm_sub_rev y x]

/-- Squared inhomogeneous Gagliardo norm in the coordinates used by
`HasSobolevNormLE`. Both terms use unnormalized Lebesgue measure. -/
@[expose] noncomputable def fractionalNormSq {d : ℕ} (s : ℝ) (f : Vec d → ℝ) : ℝ≥0∞ :=
  let g : (Eucl d) → ℝ := f ∘ WithLp.ofLp
  (eLpNorm g 2 volume) ^ (2 : ℕ) + fractionalEnergy s volume g

private theorem fractionalEnergy_congr_ae {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [MeasurableSpace X] {μ : Measure X} (s : ℝ)
    {f g : X → ℂ} (h : f =ᵐ[μ] g) :
    fractionalEnergy s μ f = fractionalEnergy s μ g := by
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  apply lintegral_congr_ae
  filter_upwards [h] with y hy
  rw [hx, hy]

private theorem fractionalNormSq_eq {d : ℕ} (s : ℝ) (f : Vec d → ℝ)
    (u : Lp (α := Eucl d) ℂ 2 volume)
    (hu : ∀ᵐ x ∂(volume : Measure (Eucl d)), u x = Complex.ofReal (f (WithLp.ofLp x))) :
    fractionalNormSq s f = ‖u‖ₑ ^ (2 : ℕ) + fractionalEnergy s volume (u : (Eucl d) → ℂ) := by
  let g : (Eucl d) → ℝ := f ∘ WithLp.ofLp
  let gC : (Eucl d) → ℂ := fun x => Complex.ofReal (g x)
  have hgC : AEStronglyMeasurable gC volume := (Lp.aestronglyMeasurable u).congr hu
  have hgm : AEStronglyMeasurable g volume := by
    simpa only [Function.comp_apply, Complex.ofReal_re, gC] using
      Complex.continuous_re.comp_aestronglyMeasurable hgC
  have he : eLpNorm gC 2 volume = eLpNorm g 2 volume :=
    eLpNorm_congr_norm_ae hgC hgm (Filter.Eventually.of_forall fun x => Complex.norm_real (g x))
  have hg : fractionalEnergy s volume gC = fractionalEnergy s volume g := by
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro y
    simp only [gC, ← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real]
  change eLpNorm g 2 volume ^ (2 : ℕ) + fractionalEnergy s volume g = _
  have hu' : (u : (Eucl d) → ℂ) =ᵐ[volume] gC := hu
  rw [← hg, ← he, ← fractionalEnergy_congr_ae s hu', ← eLpNorm_congr_ae hu', Lp.enorm_def]

/-- Whole-space Fourier/Gagliardo equivalence at every strictly fractional
order, with a constant fixed before the function and before its norm bound. -/
theorem exists_hasSobolevNormLE_fractional_comparison (d : ℕ) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧
      (∀ (f : Vec d → ℝ) (C : ℝ), HasSobolevNormLE s f C →
        fractionalNormSq s f ≤ K * ENNReal.ofReal C ^ (2 : ℕ)) ∧
      (∀ (f : Vec d → ℝ) (C : ℝ), 0 ≤ C → MemLp f 2 volume →
        fractionalNormSq s f ≤ ENNReal.ofReal C ^ (2 : ℕ) →
        HasSobolevNormLE s f (Real.sqrt K.toReal * C)) := by
  obtain ⟨K, hK, hKt, hcompare⟩ := exists_gagliardo_bessel_comparison (E := Eucl d) hs hs'
  refine ⟨K, hK, hKt, ?_, ?_⟩
  · intro f C h
    obtain ⟨u, v, hu, hv, hC⟩ := h
    have hbound := (exists_besselPotential_eq_lp_norm_le_iff s u
      ((norm_nonneg v).trans hC)).mp ⟨v, hv, hC⟩
    rw [fractionalNormSq_eq s f u hu]
    exact (hcompare u).1.trans (mul_le_mul_right hbound K)
  · intro f C hC hf h
    let g : (Eucl d) → ℂ := fun x => Complex.ofReal (f (WithLp.ofLp x))
    have hg : MemLp g 2 volume := (hf.comp_measurePreserving (PiLp.volume_preserving_ofLp _)).ofReal
    let u := hg.toLp g
    have hu := hg.coeFn_toLp
    have hsq : ENNReal.ofReal (Real.sqrt K.toReal * C) ^ (2 : ℕ) =
        K * ENNReal.ofReal C ^ (2 : ℕ) := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hKt.ne]
    rw [fractionalNormSq_eq s f u hu] at h
    have hb := (hcompare u).2.trans (mul_le_mul_right h K)
    rw [← hsq] at hb
    obtain ⟨v, hv, hvC⟩ := (exists_besselPotential_eq_lp_norm_le_iff s u
      (mul_nonneg (Real.sqrt_nonneg _) hC)).mpr hb
    exact ⟨u, v, hu, hv, hvC⟩

/-- An infinite Gagliardo seminorm rules out every finite Sobolev norm bound. -/
theorem not_hasSobolevNormLE_of_fractionalEnergy_eq_top {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) {f : Vec d → ℝ}
    (h : fractionalEnergy s volume (fun x : Eucl d => f (WithLp.ofLp x)) = ⊤) (C : ℝ) :
    ¬ HasSobolevNormLE s f C := by
  obtain ⟨K, _, hKt, hforward, _⟩ := exists_hasSobolevNormLE_fractional_comparison d hs hs'
  intro hC
  have hh : ⊤ ≤ K * ENNReal.ofReal C ^ (2 : ℕ) := calc
    ⊤ = _ := h.symm
    _ ≤ fractionalNormSq s f := le_add_of_nonneg_left bot_le
    _ ≤ _ := hforward f C hC
  exact not_lt_of_ge hh (ENNReal.mul_lt_top hKt (by finiteness))

/-- The order used in the operator-rate estimate. A cell can use this bound
after restricting volume to the cell. -/
theorem exists_fractionalEnergy_five_eighths_le (d : ℕ) :
    ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ (f : Vec d → ℝ) (C : ℝ),
      HasSobolevNormLE (5 / 8) f C →
      fractionalEnergy (5 / 8) volume (fun x : Eucl d => f (WithLp.ofLp x)) ≤
        K * ENNReal.ofReal C ^ (2 : ℕ) := by
  obtain ⟨K, hK, hKt, hforward, _⟩ :=
    exists_hasSobolevNormLE_fractional_comparison d (s := 5 / 8) (by norm_num) (by norm_num)
  refine ⟨K, hK, hKt, fun f C h => ?_⟩
  calc
    _ ≤ fractionalNormSq (5 / 8) f := le_add_of_nonneg_left bot_le
    _ ≤ _ := hforward f C h

/-- Restricting the two integrations to an open cube decreases the energy. -/
theorem fractionalEnergy_openCube_le {d : ℕ} (s : ℝ)
    (f : Vec d → ℝ) (z : Vec d) (r : ℝ) :
    fractionalEnergy s
      (volume.restrict (WithLp.ofLp ⁻¹' openCube z r : Set (Eucl d)))
      (fun x => f (WithLp.ofLp x)) ≤
      fractionalEnergy s volume (fun x : Eucl d => f (WithLp.ofLp x)) := by
  apply (lintegral_mono' Measure.restrict_le_self (le_refl _)).trans
  exact lintegral_mono fun _ => lintegral_mono' Measure.restrict_le_self (le_refl _)

/-- The cube estimate used for the projection error at order `5/8`. -/
theorem exists_openCube_fractionalEnergy_five_eighths_le (d : ℕ) :
    ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ (f : Vec d → ℝ) (C : ℝ) (z : Vec d) (r : ℝ),
      HasSobolevNormLE (5 / 8) f C →
      let S : Set (Eucl d) := WithLp.ofLp ⁻¹' openCube z r
      (∫⁻ x in S, ∫⁻ y in S, ENNReal.ofReal
        (‖f (WithLp.ofLp x) - f (WithLp.ofLp y)‖ ^ (2 : ℕ) /
          ‖x - y‖ ^ ((d : ℝ) + 5 / 4)) ∂volume ∂volume) ≤
        K * ENNReal.ofReal C ^ (2 : ℕ) := by
  obtain ⟨K, hK, hKt, hKbound⟩ := exists_fractionalEnergy_five_eighths_le d
  refine ⟨K, hK, hKt, fun f C z r h => ?_⟩
  let S : Set (Eucl d) := WithLp.ofLp ⁻¹' openCube z r
  let g : (Eucl d) → ℝ := fun x => f (WithLp.ofLp x)
  have he := (fractionalEnergy_openCube_le (5 / 8) f z r).trans (hKbound f C h)
  change fractionalEnergy (5 / 8) (volume.restrict S) g ≤ _ at he
  rw [fractionalEnergy_euclidean_eq, show 2 * (5 / 8 : ℝ) = 5 / 4 by norm_num] at he
  exact he

end SpontaneousStochasticity.Fractional
