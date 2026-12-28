module

public import SpontaneousStochasticity.Deductions.Commutator.Main
public import SpontaneousStochasticity.Deductions.FellerEndpoint.Logic
public import SpontaneousStochasticity.Deductions.Pairing.Multiplier
import SpontaneousStochasticity.Deductions.FellerEndpoint.Defect
import SpontaneousStochasticity.Deductions.FellerEndpoint.Current
import SpontaneousStochasticity.Deductions.FellerEndpoint.Commutator
public import SpontaneousStochasticity.Endpoint.MollifierDerivative
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import SpontaneousStochasticity.Endpoint.DyadicPieces
public import SpontaneousStochasticity.Endpoint.ModulusHolder
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SpontaneousStochasticity.Deductions.Domain.Endpoint
import SpontaneousStochasticity.Domain.Close.ViscousCutoff
import SpontaneousStochasticity.Domain.Close.GradientTest
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Yaglom.Defect.Common

/-! # The endpoint dissipation argument on bounded sets -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open CurrentResults Endpoint Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open Interfaces.Domain SpontaneousStochasticity.Domain Deductions.Pairing
open scoped Distributions ENNReal Topology SchwartzMap
open Set TemperedDistribution LineDeriv

variable {d : ℕ} {γ : ℝ} {G U : Opens (Vec d)}

/-- Local weak approximations with a uniform energy bound and a uniform
negative Sobolev bound for the gradients. -/
structure LocalApproximation (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (s : OmegaReg d γ)
    (G : Opens (Vec d)) (ν : ℕ → PosReal) (f u : ScalarL2 (G : Set (Vec d))) where
  w : ℕ → H1Function (G : Set (Vec d))
  J : ℕ → CurrentWithDivergence G
  converge : Tendsto (fun n => (w n).toScalarL2) atTop (𝓝 u)
  R : ℝ
  R_nonneg : 0 ≤ R
  value_bound : ∀ n, ‖(w n).toScalarL2‖ ≤ R
  energy_bound : ∀ n, 2 * (ν n).1 * ‖(w n).gradToHilbertVectorL2‖ ^ 2 ≤ R ^ 2
  current_eq : ∀ n, ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), (J n).1.1 x =
    HilbertVec.ofVec (matVecMul ((ν n).1 • (1 : Mat d) + anchoredStream hg s x) ((w n).grad x))
  source_eq : ∀ n, ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), (J n).1.2 x =
    f x - (w n).toScalarL2 x
  C : ℝ
  gradient_bound : ∀ n i, HasSobolevNormLE (-(3 * γ / 4))
    ((G : Set (Vec d)).indicator (fun x => (w n).grad x i)) C

/-- The subcritical gradient bound persists after localization and taking the limit. -/
theorem local_gradient_bound (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (s : OmegaReg d γ) (hG : IsOpenBoundedConvexDomain (G : Set (Vec d)))
    {ν : ℕ → PosReal} {f u : ScalarL2 (G : Set (Vec d))}
    (h : LocalApproximation hg s G ν f u) (ζ : 𝓓(G, ℝ)) :
    ∃ C, hasDomainGradientSobolevNormLE (-(3 * γ / 4)) (fun x => ζ x * u x) C := by
  let ζ₀ : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
    ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, subset_univ _⟩
  have hθ : 0 < 3 * γ / 4 := by linarith [hg.1]
  have hθ' : 3 * γ / 4 < 1 := by linarith [hg.2]
  obtain ⟨_, U₀, _, _, V₀, _, _, _, hU₀, hV₀, _⟩ :=
    domain_cutoff_viscous_bessel_gradients hθ hθ' hG le_rfl ζ₀ ζ.tsupport_subset
      (fun n => (h.w n).toScalarL2) u h.converge h.w (fun _ => rfl)
      h.C h.R h.value_bound h.gradient_bound
  exact ⟨_, U₀, V₀, hU₀, hV₀, le_rfl⟩

/-- On a region of logarithmic endpoint regularity the viscous energy in every
nonnegative window tends to zero. -/
theorem local_energy_zero [NeZero d] (hstream : StreamBounds)
    (h10 : type_of% (@Commutator.exists_endpoint_commutator_sum))
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (s : OmegaReg d γ)
    (hG : IsOpenBoundedConvexDomain (G : Set (Vec d))) (hne : (G : Set (Vec d)).Nonempty)
    {ν : ℕ → PosReal} (hν : Tendsto (fun n => (ν n).1) atTop (𝓝 0))
    {f u : ScalarL2 (G : Set (Vec d))} (h : LocalApproximation hg s G ν f u)
    (hUG : U ≤ G) (hu : LocalEndpoint γ U (⇑u)) (χ : 𝓓(U, ℝ)) :
    Tendsto (fun n => ∫ x in (G : Set (Vec d)),
      χ x * (ν n).1 * vecNormSq ((h.w n).grad x)) atTop (𝓝 0) := by
  let q := 3 * γ / 4
  have hq : γ / 2 < q := by dsimp [q]; linarith [hg.1]
  have hq' : q < γ := by dsimp [q]; linarith [hg.1]
  let χG : 𝓓(G, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset.trans hUG⟩
  have hbound := local_gradient_bound hg s hG h
  obtain ⟨η, hη⟩ := domain_exists_supported_cutoff G χ.hasCompactSupport χG.tsupport_subset
  obtain ⟨ζ, hζ⟩ := domain_exists_supported_cutoff G η.hasCompactSupport η.tsupport_subset
  have hχη : tsupport (⇑χG) ⊆ interior {x | η x = 1} := hη
  have hχζ : tsupport (⇑χG) ⊆ interior {x | ζ x = 1} :=
    hχη.trans ((defect_one_interior_subset_tsupport η).trans hζ)
  obtain ⟨J, hJ, _⟩ := (locality hstream hg s hq hq' (⇑u) hbound).2 η
  let v := u - f
  have hdiv (φ ξ : 𝓓(G, ℝ)) (hφξ : tsupport (⇑φ) ⊆ interior {x | ξ x = 1}) :
      hasDomainFluxPairing q (anchoredStream hg s) (⇑u) (⇑ξ)
        (fun x i => Complex.ofReal (fderiv ℝ (⇑φ) (WithLp.ofLp x) (basisVec i)))
        (Complex.ofReal (-(∫ x in (G : Set (Vec d)), v x * φ x))) := by
    have H := local_current_divergence hstream hg s hG hne ν hν f u h.w h.converge
      h.R h.R_nonneg h.value_bound h.energy_bound h.J h.current_eq h.source_eq
      h.C h.gradient_bound hbound φ ξ hφξ
    have he : (∫ x in (G : Set (Vec d)), v x * φ x) =
        ∫ x in (G : Set (Vec d)), (u x - f x) * φ x :=
      integral_congr_ae ((Lp.coeFn_sub u f).mono fun x hx => congrArg (· * φ x) hx)
    rwa [he]
  obtain ⟨a, ha, hlim⟩ :=
    local_commutator_limit hg s q hq hq' hbound hdiv χG η ζ hχη hζ J hJ
  have hzero := Deductions.Domain.endpoint_commutator_zero h10 hg s hUG (⇑u) hu χ η hη J hJ _ hlim
  obtain ⟨b, hb, he⟩ := local_viscous_defect_limit hg s hq hq' hG le_rfl χG ζ
    ζ.tsupport_subset hχζ (fun n => (ν n).1) hν (fun n => (ν n).2.le)
    f u (fun n => (h.w n).toScalarL2) h.converge h.w h.J (fun _ => rfl)
    h.R h.R_nonneg h.value_bound h.energy_bound h.current_eq h.source_eq h.C h.gradient_bound
  have hab := domain_flux_pairing_value_eq ha hb
  have heq : (∫ x in (G : Set (Vec d)), χG x * u x * v x) =
      ∫ x in (G : Set (Vec d)), χG x * u x * (u x - f x) :=
    integral_congr_ae ((Lp.coeFn_sub u f).mono fun x hx => congrArg (fun y => χG x * u x * y) hx)
  rw [heq, hab] at hzero
  rw [hzero] at he
  exact he

end SpontaneousStochasticity.Deductions.FellerEndpoint
