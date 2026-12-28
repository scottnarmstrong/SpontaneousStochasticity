module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import SpontaneousStochasticity.Endpoint.DerivativeBesselMap
import SpontaneousStochasticity.Domain.FluxUniqueness

/-! # Subcritical bounds and the divergence of the current -/

public section

namespace SpontaneousStochasticity.Deductions.Domain

open CurrentResults Filter Function Homogenization MeasureTheory Set TopologicalSpace
open Interfaces.Domain Interfaces.Killedgraph LineDeriv TemperedDistribution Yaglom
open SpontaneousStochasticity.Domain
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- Fourier differentiation lowers the Sobolev order by one, uniformly in the density. -/
theorem derivative_bound (s : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : Vec d → ℝ) (C : ℝ), 0 ≤ C →
      HasSobolevNormLE s f C → hasDomainGradientSobolevNormLE (s - 1) f (B * C) := by
  choose T hT using fun i : Fin d =>
    Endpoint.exists_bessel_derivative_clm s (EuclideanSpace.single (𝕜 := ℝ) i 1)
  let B := Real.sqrt (∑ i, ‖T i‖ ^ 2)
  refine ⟨B, Real.sqrt_nonneg _, fun f C hC ⟨w, v, hw, hv, hn⟩ => ?_⟩
  refine ⟨w, fun i => T i v, hw, fun i => hT i v _ hv, ?_⟩
  calc
    _ ≤ Real.sqrt (∑ i, (‖T i‖ * C) ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (((T i).le_opNorm v).trans
        (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) 2)
    _ = B * C := by
      simp only [mul_pow, ← Finset.sum_mul, Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg ‖T i‖),
        Real.sqrt_sq_eq_abs, abs_of_nonneg hC, B]

/-- A fixed compact cutoff has a common ball, supremum bound and derivative bound. -/
theorem cutoff_parameters (ζ : 𝓓(G, ℝ)) :
    ∃ ρ A B : ℝ, 1 ≤ ρ ∧ 0 ≤ A ∧ 0 ≤ B ∧
      (∀ x ∈ tsupport (⇑ζ), ‖HilbertVec.ofVec x‖ < ρ) ∧
      (∀ x, |ζ x| ≤ A) ∧
      (∀ x, ‖HilbertVec.ofVec (fun i => fderiv ℝ (⇑ζ) x (basisVec i))‖ ≤ B) := by
  let e : Vec d ≃L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ _).symm
  obtain ⟨r, hr⟩ := (ζ.hasCompactSupport.image e.continuous).isBounded.subset_ball (0 : E)
  obtain ⟨A, hA⟩ := ζ.hasCompactSupport.exists_bound_of_continuous ζ.continuous
  let D (x : Vec d) : E := WithLp.toLp 2 (fun i => fderiv ℝ (⇑ζ) x (basisVec i))
  have hDs : ContDiff ℝ (⊤ : ℕ∞) D := contDiff_piLp' 2 (fun i =>
    (ζ.contDiff.fderiv_right (by simp)).clm_apply (contDiff_const (c := basisVec i)))
  have hD := hDs.continuous
  have hDc : HasCompactSupport D := ζ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport D)
    (closure_minimal (fun x hx => by
      by_contra h
      exact hx (by simp [D, fderiv_of_notMem_tsupport ℝ h, Pi.zero_def])) (isClosed_tsupport (⇑ζ)))
  obtain ⟨B, hB⟩ := hDc.exists_bound_of_continuous hD
  refine ⟨max 1 r, max 0 A, max 0 B, le_max_left .., le_max_left .., le_max_left ..,
    ?_, fun x => (hA x).trans (le_max_right ..), fun x => (hB x).trans (le_max_right ..)⟩
  intro x hx
  have h := hr (show e x ∈ e '' tsupport (⇑ζ) from ⟨x, hx, rfl⟩)
  rw [Metric.mem_ball, dist_zero_right] at h
  exact h.trans_le (le_max_right ..)

/-- A particular local cutoff satisfies the graph bound at each subcritical order. -/
theorem cutoff_bound {L : Vec d → PathLaw d} (h : CutoffBounds γ L)
    (hG : isScalarGeneratorDomainSet G) {u v : ScalarL2 (G : Set (Vec d))}
    (huv : HasPathGeneratorValue L G u v) (s : ℝ) (hs : s < 1 - γ / 2)
    (ζ : 𝓓(G, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ HasSobolevNormLE s (fun x => ζ x * u x) C := by
  obtain ⟨C, hC, hb⟩ := h s hs 1 zero_lt_one
  obtain ⟨ρ, A, B, hρ, hA, hB, hsup, hval, hgrad⟩ := cutoff_parameters ζ
  exact ⟨C * ρ ^ (1 : ℝ) * (A + B) * ‖u - v‖, by positivity,
    hb G hG u v huv ρ hρ ζ hsup A B hval hgrad⟩

private theorem gradient_test {G : Opens (Vec d)} (φ : 𝓓(G, ℝ)) :
    ∃ ψ : 𝓓(G, (EuclideanSpace ℝ (Fin d))), (∀ x i, ψ x i = fderiv ℝ (⇑φ) x (basisVec i)) ∧
      tsupport (⇑ψ) ⊆ tsupport (⇑φ) := by
  let ψ (x : Vec d) : (EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 (fun i => fderiv ℝ (⇑φ) x (basisVec i))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_piLp' 2 (fun i => (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const)
  have hc : tsupport ψ ⊆ tsupport (⇑φ) := closure_minimal (fun x hx => by
    by_contra hn
    exact (notMem_support.mpr (by simp [ψ, Pi.zero_def, fderiv_of_notMem_tsupport ℝ hn])) hx) (isClosed_tsupport (⇑φ))
  exact ⟨⟨ψ, hψ, φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport ψ) hc,
    hc.trans φ.tsupport_subset⟩, fun _ _ => rfl, hc⟩

/-- The two interfaces encode the same Sobolev pairing. -/
theorem flux_pairing_iff {q : ℝ} {K : Vec d → Mat d} {u ζ : Vec d → ℝ}
    {ψ : E → Fin d → ℂ} {a : ℂ} :
    Yaglom.domainFluxPairing q K u ζ ψ a ↔ hasDomainFluxPairing q K u ζ ψ a := by
  unfold Yaglom.domainFluxPairing hasDomainFluxPairing
  rfl

/-- The divergence equation from the graph current, at any allowed order and cutoff. -/
theorem graph_divergence {K : Vec d → Mat d} {u v : ScalarL2 (G : Set (Vec d))}
    (hc : GraphCurrent γ K G u v) (q : ℝ) (hq : γ / 2 < q) (hq' : q < γ)
    (φ ζ : 𝓓(G, ℝ)) (hφζ : tsupport (⇑φ) ⊆ interior {x | ζ x = 1}) :
    hasDomainFluxPairing q K (⇑u) (⇑ζ)
      (fun x i => Complex.ofReal (fderiv ℝ (⇑φ) (WithLp.ofLp x) (basisVec i)))
      (Complex.ofReal (-(∫ x in (G : Set (Vec d)), v x * φ x))) := by
  obtain ⟨ψ, hψ, hsupp⟩ := gradient_test φ
  obtain ⟨a, ha⟩ := hc.1 ψ
  obtain ⟨r, ξ, hr, hr', hξ, _, b, hb, hba⟩ := (hc.2.2 φ).2
  have he := domain_flux_pairing_value_eq (flux_pairing_iff.mp (ha r hr hr' ξ (hsupp.trans hξ)))
    (show hasDomainFluxPairing r K (⇑u) (⇑ξ)
      (fun x i => Complex.ofReal (ψ (WithLp.ofLp x) i)) b by simpa only [hψ] using flux_pairing_iff.mp hb)
  have he' : a = -(∫ x in (G : Set (Vec d)), v x * φ x) := by
    rw [← hba, ← he, Complex.ofReal_re]
  simpa only [hψ, he'] using flux_pairing_iff.mp (ha q hq hq' ζ (hsupp.trans hφζ))

end SpontaneousStochasticity.Deductions.Domain
