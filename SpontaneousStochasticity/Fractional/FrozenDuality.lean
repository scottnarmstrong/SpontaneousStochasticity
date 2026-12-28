module

public import SpontaneousStochasticity.Fractional.Duality
import SpontaneousStochasticity.Fractional.BesselNorm
public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
public import SpontaneousStochasticity.Statements.Defs.ScalarGradient
public import SpontaneousStochasticity.Statements.Defs.OpenCube
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Negative Sobolev duality for real functions and cube-restricted gradients -/

public section

namespace SpontaneousStochasticity.Fractional

open Homogenization MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap ComplexInnerProductSpace

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The L² pairing between opposite Sobolev orders is the L² pairing
between their Bessel representatives. -/
theorem inner_eq_inner_opposite_besselPotential {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (s : ℝ) (u w v z : Lp (α := X) ℂ 2 volume)
    (hv : besselPotential X ℂ (-s) (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v)
    (hz : besselPotential X ℂ s (Lp.toTemperedDistribution w) = Lp.toTemperedDistribution z) :
    ⟪u, w⟫ = ⟪v, z⟫ := by
  rw [← Lp.inner_fourier_eq u w, ← Lp.inner_fourier_eq v z, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(besselPotential_eq_lp_iff_ae_fourier (-s) u v).mp hv,
    (besselPotential_eq_lp_iff_ae_fourier s w z).mp hz] with x hx hy
  rw [hx, hy]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hcancel : (Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2))) *
      Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (-s / 2)) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  rw [mul_mul_mul_comm, hcancel, one_mul]

/-- Negative Sobolev duality for a real L² function, tested against Schwartz
functions. -/
theorem hasSobolevNormLE_negative_iff_schwartz_pairing {d : ℕ} (s : ℝ)
    {f : Vec d → ℝ} (hf : MemLp f 2 volume) {C : ℝ} (hC : 0 ≤ C) :
    HasSobolevNormLE (-s) f C ↔
      ∀ φ : 𝓢(E d, ℂ), ‖∫ x : E d, φ x • Complex.ofReal (f (WithLp.ofLp x)) ∂volume‖ ≤ C *
        ‖((SchwartzMap.fourierMultiplierCLM ℂ
          (fun x : E d => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2))) φ).toLp 2 volume)‖ := by
  let g : (E d) → ℂ := fun x => Complex.ofReal (f (WithLp.ofLp x))
  have hg : MemLp g 2 volume := (hf.comp_measurePreserving (PiLp.volume_preserving_ofLp _)).ofReal
  let u := hg.toLp g
  have hu : (u : (E d) → ℂ) =ᵐ[volume] g := hg.coeFn_toLp
  have hex : HasSobolevNormLE (-s) f C ↔
      ∃ v : Lp (α := E d) ℂ 2 volume,
        besselPotential (E d) ℂ (-s) (Lp.toTemperedDistribution u) =
          Lp.toTemperedDistribution v ∧ ‖v‖ ≤ C := by
    constructor
    · rintro ⟨w, v, hw, hv, hvc⟩
      have hw' : (w : (E d) → ℂ) =ᵐ[volume] g := hw
      have hwu : w = u := Lp.ext (hw'.trans hu.symm)
      exact ⟨v, hwu ▸ hv, hvc⟩
    · rintro ⟨v, hv, hvc⟩
      exact ⟨u, v, hu, hv, hvc⟩
  rw [hex, exists_negative_bessel_norm_le_iff_test_bound s _ hC]
  have hpair (φ : 𝓢(E d, ℂ)) :
      Lp.toTemperedDistribution u φ = ∫ x : E d, φ x • g x ∂volume := by
    rw [Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    exact hu.mono fun x hx => congrArg (fun z : ℂ => φ x • z) hx
  simp only [hpair, g]

/-- At each time and in each coordinate, the zero-extended gradient has the
negative norm bound exactly when its cube pairing satisfies the dual bound. -/
theorem hasSobolevNormLE_scalarGradient_openCube_iff_schwartz_pairing {d : ℕ} (s : ℝ)
    (grad : ScalarGradient d) (t : ℝ) (i : Fin d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    {C : ℝ} (hC : 0 ≤ C) :
    HasSobolevNormLE (-s) ((openCube z r).indicator (fun x => grad.1 t x i)) C ↔
      ∀ φ : 𝓢(E d, ℂ),
        ‖∫ x : E d in WithLp.ofLp ⁻¹' openCube z r,
            φ x • Complex.ofReal (grad.1 t (WithLp.ofLp x) i) ∂volume‖ ≤ C *
          ‖((SchwartzMap.fourierMultiplierCLM ℂ
            (fun x : E d => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2))) φ).toLp 2 volume)‖ := by
  let Q := openCube z r
  let g : Vec d → ℝ := fun x => grad.1 t x i
  have hQ : MeasurableSet Q := by
    rw [show Q = openCube z r from rfl, Classical.openCube_eq_supBall z hr]
    exact Metric.isOpen_ball.measurableSet
  have hg : MemLp g 2 volume :=
    (Lp.memLp (grad.1 t)).continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)
  rw [hasSobolevNormLE_negative_iff_schwartz_pairing s (hg.indicator hQ) hC]
  let S : Set (E d) := WithLp.ofLp ⁻¹' Q
  have hS : MeasurableSet S := (PiLp.volume_preserving_ofLp (Fin d)).measurable hQ
  have hpair (φ : 𝓢(E d, ℂ)) :
      (∫ x : E d, φ x • Complex.ofReal (Q.indicator g (WithLp.ofLp x)) ∂volume) =
        ∫ x : E d in S, φ x • Complex.ofReal (g (WithLp.ofLp x)) ∂volume := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show WithLp.ofLp x ∈ Q from hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show WithLp.ofLp x ∉ Q from hx),
        Complex.ofReal_zero, smul_zero]
  simp only [hpair, S, Q, g]

end SpontaneousStochasticity.Fractional
