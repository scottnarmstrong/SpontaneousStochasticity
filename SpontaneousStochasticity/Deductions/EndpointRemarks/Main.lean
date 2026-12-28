module

public import SpontaneousStochasticity.Deductions.Commutator.Main
public import SpontaneousStochasticity.Deductions.InterfacesRemarks
public import SpontaneousStochasticity.Endpoint.MollifierDerivative
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import SpontaneousStochasticity.Endpoint.DyadicPieces
public import SpontaneousStochasticity.Endpoint.ModulusHolder
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SpontaneousStochasticity.Deductions.EndpointRemarks.Rigidity
import SpontaneousStochasticity.Deductions.EndpointRemarks.Holder
public import SpontaneousStochasticity.Deductions.EndpointRemarks.LocalRate

/-! # The logarithmic endpoint and the rate above it for the generator domain -/

public section

namespace SpontaneousStochasticity.Deductions.EndpointRemarks

open CurrentResults Endpoint Filter Homogenization MeasureTheory TopologicalSpace
open scoped Distributions

/-- After Theorem 1.8, the logarithmic endpoint characterizes local
constancy on connected open sets and forces a global domain function to vanish.
Local Hölder regularity above the critical exponent also forces constancy. -/
theorem endpoint (h : localDissipationStmt)
    (h10 : type_of% (@Commutator.exists_endpoint_commutator_sum)) : endpointStmt := by
  intro d _ hd c hc
  obtain ⟨g, hev⟩ := h d hd c hc
  refine ⟨g, ?_⟩
  intro γ hγ P hP
  dsimp only
  intro A hA L hL
  let hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
  obtain ⟨B, hBA, hsign, hm, hp, hB⟩ := hev γ hγ P hP A hA L hL
  refine ⟨B, hBA, hsign, hm, hp, fun j hj G hG u v huv => ?_⟩
  obtain ⟨⟨hfacts, hcube⟩, hcut, _⟩ := hB j hj
  obtain ⟨_, hc, hrigid, hdiss⟩ := hfacts G hG u v huv
  let k : OmegaReg d γ := ⟨j.1, hA j.2⟩
  have hconst (U : Opens (Vec d)) (hUG : U ≤ G) (hU : IsConnected (U : Set (Vec d)))
      (hu : LocalEndpoint γ U (⇑u)) :
      ∃ a : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = a :=
    locally_constant_of_endpoint h10 hg k hcut hG huv hc hrigid hdiss hUG hU hu
  refine ⟨⟨fun hu => global_zero_of_constancy (by omega) hg.2 hG huv hcube
    (fun hGconn => hconst G le_rfl hGconn hu), ?_⟩, ?_⟩
  · rintro rfl
    exact endpoint_of_locally_constant (γ := γ) (Lp.coeFn_zero _ _ _)
  · intro U hUG hU
    refine ⟨⟨hconst U hUG hU, fun ⟨_, ha⟩ => endpoint_of_locally_constant ha⟩,
      (fun ⟨_, ha⟩ => generator_zero_of_locally_constant hg.1 hc hUG ha), ?_⟩
    intro α hα hHolder
    have hs : 0 < 1 - γ / 2 := by linarith only [hg.2]
    have hs₁ : 1 - γ / 2 < 1 := by linarith only [hg.1]
    have hm := localSobolev_of_localHolder hs hs₁ hα hHolder
    exact hconst U hUG hU (fun ξ => Endpoint.MemLocalSobolev.exists_cutoff_memLogarithmicEndpoint hm ξ)

/-- The localized commutator is absolutely summable with harmonic weights
at the logarithmic endpoint. At higher order it decays with the stated power
of the smoothing radius and the square-root logarithm. -/
theorem commutatorRate (h : localDissipationStmt)
    (h10 : type_of% (@Commutator.exists_endpoint_commutator_sum))
    (hpos : ∀ {d : ℕ}, Commutator.Positive (d := d))
    (hneg : ∀ {d : ℕ}, Commutator.Negative (d := d))
    (hpl : type_of% (@Lp.norm_fourier_eq.{0, 0})) : commutatorRateStmt := by
  intro d _ hd c hc
  obtain ⟨g, hev⟩ := h d hd c hc
  refine ⟨g, ?_⟩
  intro γ hγ P hP
  dsimp only
  intro A hA L hL
  let hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
  obtain ⟨B, hBA, hsign, hm, hp, _⟩ := hev γ hγ P hP A hA L hL
  refine ⟨B, hBA, hsign, hm, hp, fun j _ G _ u _ _ U hUG χ _ η hη J hJ => ?_⟩
  let k : OmegaReg d γ := ⟨j.1, hA j.2⟩
  exact ⟨fun hu => critical_commutator h10 hg k hUG (⇑u) hu χ η hη J hJ,
    fun s hs hu => local_commutator_rate hg k hUG (⇑u) hs.1 hs.2 hu χ η hη J hJ hpos hneg
      (fun w => hpl w)⟩

end SpontaneousStochasticity.Deductions.EndpointRemarks
