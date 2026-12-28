module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import SpontaneousStochasticity.Fractional.FrozenDuality

/-! # Restriction and Sobolev duality for real trial pairings -/

public section

namespace SpontaneousStochasticity.CurrentResults.Support

open Homogenization MeasureTheory Yaglom TopologicalSpace

variable {d : ℕ}

/-- A whole-space load restricts contractively to the cube. Its pairing with
each trial equals the integral against the zero extension. -/
theorem exists_restriction (Q : Opens (Vec d)) (g : WholeL2 d) :
    ∃ h : ScalarL2 (Q : Set (Vec d)), ‖h‖ ≤ ‖g‖ ∧
      ∀ p : DirichletTrial Q, Integrable (fun x => g x * extendedPotential p x) ∧
        (∫ x, g x * extendedPotential p x) = inner ℝ h (potential p) := by
  let U := (Q : Set (Vec d))
  have hU : MeasurableSet U := Q.isOpen.measurableSet
  have hμ : volume.restrict U ≤ volume.restrict Set.univ :=
    Measure.restrict_mono (Set.subset_univ _) le_rfl
  have hg := (Lp.memLp g).mono_measure hμ
  refine ⟨hg.toLp _, ?_, fun p => ⟨?_, ?_⟩⟩
  · rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμ)
  · have hg' : MemLp (⇑g) 2 volume := by simpa only [Measure.restrict_univ] using Lp.memLp g
    exact hg'.integrable_mul ((memLp_indicator_iff_restrict hU).mpr (Lp.memLp (potential p)))
  · have he : (fun x => g x * extendedPotential p x) =
        U.indicator (fun x => g x * potential p x) := by
      funext x
      change g x * U.indicator (⇑(potential p)) x = _
      by_cases hx : x ∈ U <;> simp [hx]
    rw [he, integral_indicator hU, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, mul_comm]

/-- Opposite Bessel orders cancel in the real integral after passage to
Euclidean coordinates. -/
theorem pairing_sq_le_sobolev {g f : Vec d → ℝ} {t A B : ℝ}
    (hg : HasSobolevNormLE (-t) g A) (hf : HasSobolevNormLE t f B) :
    (∫ x, g x * f x) ^ 2 ≤ B ^ 2 * A ^ 2 := by
  obtain ⟨u, v, hu, hv, hA⟩ := hg
  obtain ⟨w, z, hw, hz, hB⟩ := hf
  let e := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have hm : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have he : inner ℂ u w = Complex.ofReal (∫ x, g x * f x) := by
    rw [L2.inner_def, ← integral_complex_ofReal, ← hm.integral_comp' (fun x => Complex.ofReal (g x * f x))]
    apply integral_congr_ae
    filter_upwards [hu, hw] with x hx hy
    rw [hx, hy, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
    rfl
  have h := (norm_inner_le_norm (𝕜 := ℂ) v z).trans
    (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))
  rw [← Fractional.inner_eq_inner_opposite_besselPotential t u w v z hv hz, he,
    Complex.norm_real, Real.norm_eq_abs, mul_comm A B] at h
  have h' := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h)).mpr h
  rwa [sq_abs, mul_pow] at h'

end SpontaneousStochasticity.CurrentResults.Support
