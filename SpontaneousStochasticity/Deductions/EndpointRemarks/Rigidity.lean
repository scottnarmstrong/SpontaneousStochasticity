module

public import SpontaneousStochasticity.Deductions.Commutator.Main
public import SpontaneousStochasticity.Deductions.EndpointRemarks.Critical
import SpontaneousStochasticity.Deductions.Domain.Limit
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.DomainTheorem.ConnectedConstancy
import SpontaneousStochasticity.DomainTheorem.FaceCrossing
import SpontaneousStochasticity.DomainTheorem.LocalFlux
import SpontaneousStochasticity.DomainTheorem.LocalSobolev
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Endpoint.DefectLimit

/-! # Rigidity at the logarithmic endpoint of the generator domain -/

public section

namespace SpontaneousStochasticity.Deductions.EndpointRemarks

open CurrentResults Endpoint Filter Homogenization Interfaces.Domain MeasureTheory TopologicalSpace Yaglom
open SpontaneousStochasticity.DomainTheorem
open scoped SchwartzMap Distributions Topology

variable {d : ℕ} {γ : ℝ} {G U : Opens (Vec d)} {L : Vec d → PathLaw d}
variable {u v : ScalarL2 (G : Set (Vec d))}

/-- Vanishing of the localized energy defect gives a single constant on each
connected open set where the logarithmic Fourier condition holds. -/
theorem locally_constant_of_endpoint
    (h10 : type_of% (@Commutator.exists_endpoint_commutator_sum))
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (hcut : CutoffBounds γ L) (hG : isScalarGeneratorDomainSet G)
    (huv : HasPathGeneratorValue L G u v)
    (hc : GraphCurrent γ (anchoredStream hg k) G u v)
    (hrigid : DissipationRigidity γ (anchoredStream hg k) G u v)
    (hdiss : ∀ χ : 𝓓(G, ℝ), ∃ D : ℝ, IsLocalDissipation γ (anchoredStream hg k) u v χ D ∧
      (∀ D', IsLocalDissipation γ (anchoredStream hg k) u v χ D' → D' = D) ∧
      ((∀ x, 0 ≤ χ x) → 0 ≤ D))
    (hUG : U ≤ G) (hU : IsConnected (U : Set (Vec d))) (hu : LocalEndpoint γ U (⇑u)) :
    ∃ a : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = a := by
  apply domain_ae_const_of_zero_distributional_gradient hU (⇑u)
    ((Lp.memLp u).mono_measure (Measure.restrict_mono hUG le_rfl))
  intro ψ
  refine (hrigid U hUG (fun χ hχ hnon => ?_) ψ).2
  let χU : 𝓓(U, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ⟩
  obtain ⟨η, hη⟩ :=
    SpontaneousStochasticity.Domain.domain_exists_supported_cutoff G
      χ.hasCompactSupport.isCompact χ.tsupport_subset
  obtain ⟨J, hJ, _⟩ := hc.2.1 η
  have hql : γ / 2 < 3 * γ / 4 := by linarith only [hg.1]
  have hqu : 3 * γ / 4 < γ := by linarith only [hg.1]
  have hJq := hJ.1 _ hql hqu
  obtain ⟨D, hD, huD, _⟩ := hdiss χ
  have hlim := Deductions.Domain.commutator_tendsto_dissipation hg k hcut hG huv hc
    χ η hη _ hql hqu J hJq D huD
  have hsum := critical_commutator h10 hg k hUG (⇑u) hu χU η hη J hJq
  have hz : D = 0 := eq_zero_of_tendsto_of_summable_endpoint_defect hlim hsum
  rwa [hz] at hD

/-- A constant representative satisfies the logarithmic condition after
multiplication by each smooth cutoff. -/
theorem endpoint_of_locally_constant {f : Vec d → ℝ} {a : ℝ}
    (ha : ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), f x = a) : LocalEndpoint γ U f :=
  fun ξ => Endpoint.MemLocalSobolev.exists_cutoff_memLogarithmicEndpoint
    (domain_memLocalSobolev_of_smooth _ contDiffOn_const ha) ξ

/-- The generator vanishes locally on any region of constancy. -/
theorem generator_zero_of_locally_constant (hγ : 0 < γ) {K : Vec d → Mat d}
    (hc : GraphCurrent γ K G u v) (hUG : U ≤ G)
    {a : ℝ} (ha : ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = a) :
    ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), v x = 0 := by
  have hql : γ / 2 < 3 * γ / 4 := by linarith
  have hqu : 3 * γ / 4 < γ := by linarith
  apply domain_local_generator_eq_zero (f := u - v) (kappa := K) (theta := 3 * γ / 4)
    hUG ha rfl
  intro φ ζ hφζ
  have he : (∫ x in (G : Set (Vec d)), (u x - (u - v) x) * φ x) =
      ∫ x in (G : Set (Vec d)), v x * φ x :=
    integral_congr_ae ((Lp.coeFn_sub u v).mono fun x hx => by
      dsimp only
      rw [hx, Pi.sub_apply, sub_sub_cancel])
  rw [he]
  exact Deductions.Domain.graph_divergence hc _ hql hqu φ ζ hφζ

private theorem triadicCube_connected (d : ℕ) (M : ℕ+) :
    IsConnected (triadicCube d M : Set (Vec d)) := by
  change IsConnected (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))
  rw [Classical.openCube_eq_supBall _ (by positivity)]
  exact (convex_ball _ _).isConnected ⟨0, Metric.mem_ball_self (by positivity)⟩

/-- The whole-space L² condition and the cube zero-extension bound
exclude nonzero constants on a full generator domain. -/
theorem global_zero_of_constancy (hd : 0 < d) (hg : γ ≤ (1 : ℝ) / 32)
    (hG : isScalarGeneratorDomainSet G) (huv : HasPathGeneratorValue L G u v)
    (hb : CubeBounds γ L)
    (hconst : IsConnected (G : Set (Vec d)) →
      ∃ a : ℝ, ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), u x = a) : u = 0 := by
  rcases hG with rfl | ⟨M, rfl⟩
  · obtain ⟨a, ha⟩ := hconst (by simpa using
      (isConnected_univ : IsConnected (Set.univ : Set (Vec d))))
    exact domain_wholeSpace_eq_zero_of_ae_const hd u ha
  · obtain ⟨a, ha⟩ := hconst (triadicCube_connected d M)
    have hs : (5 : ℝ) / 8 < 1 - γ / 2 := by linarith
    obtain ⟨_, _, hC⟩ := hb _ hs M
    exact domain_cube_eq_zero_of_ae_const hd M (by norm_num) (by norm_num) u ha (hC u v huv)

end SpontaneousStochasticity.Deductions.EndpointRemarks
