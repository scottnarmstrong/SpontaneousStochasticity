module

public import SpontaneousStochasticity.Deductions.InterfacesRemarks
public import SpontaneousStochasticity.Deductions.Pairing.Multiplier
import SpontaneousStochasticity.Deductions.StrongTrials.Gradients
import SpontaneousStochasticity.Deductions.StrongTrials.Pairing
import SpontaneousStochasticity.Deductions.StrongTrials.Products
import SpontaneousStochasticity.Deductions.Current.Pairings
import SpontaneousStochasticity.Cellpair.Projection

/-! # Strong convergence and Sobolev pairing of bounded-energy trials -/

public section

namespace SpontaneousStochasticity.Deductions.StrongTrials

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open CurrentOperatorLimit CurrentResults Filter Homogenization MeasureTheory TemperedDistribution
open TopologicalSpace
open scoped ENNReal Topology

local notation "E" d => EuclideanSpace ℝ (Fin d)
local notation "L²" d => Lp (α := E d) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ volume 2

/-- Bounded-energy trials converge strongly after zero extension at every
subcritical Sobolev order. Their gradients converge one order lower, their
stream products are Cauchy, and every distributional current limit has the
Sobolev pairing given in Section 10.3. -/
theorem strongTrials (hsob : uniformSobolevStmt) (hstream : Pairing.StreamBounds) :
    strongTrialsStmt := by
  intro d hd c hc
  obtain ⟨g, hg⟩ := hsob d hd c hc
  refine ⟨g, fun γ h P hP => ?_⟩
  let hg' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨h.1, h.2.trans g.2.2⟩
  obtain ⟨S, hSm, hSone, hSreg, hS⟩ := hg γ h P hP
  refine ⟨S, hSm, hSone, hSreg, fun sample hsample rev M => ?_⟩
  let k := if rev then Gauge.negateOmegaReg sample else sample
  let Q := triadicCube d M
  intro u w ν p ht
  have hb : Bornology.IsBounded (Q : Set (Vec d)) := by
    dsimp only [Q]
    rw [Cellpair.triadicCube_eq_cellpair_openCubeSet]
    exact isBounded_openCubeSet _
  have hconv (s : ℝ) (hs : s < 1 - γ / 2) :
      let hQ := Q.isOpen.measurableSet
      ∃ (V : ℕ → L² d) (v : L² d),
        (∀ᶠ n in atTop, besselPotential (E d) ℂ s
          (ι₂ (oplimitZeroExtendL2 hQ (potential (p n)))) = ι₂ (V n)) ∧
        besselPotential (E d) ℂ s (ι₂ (oplimitZeroExtendL2 hQ u)) = ι₂ v ∧
        Tendsto V atTop (𝓝 v) := by
    let t := (max s (1 - γ) + (1 - γ / 2)) / 2
    have hmax : max s (1 - γ) < 1 - γ / 2 := max_lt hs (by linarith only [h.1])
    have hst : s < t := by dsimp [t]; linarith only [hmax, le_max_left s (1 - γ)]
    have ht₀ : 0 < t := by
      dsimp [t]
      linarith only [hmax, le_max_right s (1 - γ), hg'.2]
    have ht₁ : t < 1 - γ / 2 := by dsimp [t]; linarith only [hmax]
    obtain ⟨C, hC, hreg⟩ := hS sample hsample rev M t ht₀ ht₁
    obtain ⟨R, hR, hbound⟩ := trial_potential_bound ht hC hreg
    exact trial_potential_convergence hb (Current.weak_trials ht) hst hR hbound
  constructor
  · intro s hs ε hε
    obtain ⟨V, v, hV, hv, hlim⟩ := hconv s hs
    -- Apply the multiplier at an order where the Hölder bound controls it.
    let r := (max s (1 - γ) + (1 - γ / 2)) / 2
    have hmax : max s (1 - γ) < 1 - γ / 2 := max_lt hs (by linarith only [h.1])
    have hsr : s ≤ r := by dsimp [r]; linarith only [hmax, le_max_left s (1 - γ)]
    have hr : 1 - γ < r := by dsimp [r]; linarith only [hmax, le_max_right s (1 - γ)]
    have hr' : r < 1 - γ / 2 := by dsimp [r]; linarith only [hmax]
    obtain ⟨U, _, hU, _, hlimU⟩ := hconv r hr'
    filter_upwards [potential_gradient_difference hV hv hlim ε hε,
      stream_product_cauchy hstream hg' k hb p hsr hr (by linarith only [hr', h.1]) hU hlimU ε hε]
      with n hpot hprod
    exact ⟨hpot.1, hpot.2, hprod⟩
  · intro J hJ s hs ψ
    obtain ⟨V, v, hV, hv, hlim⟩ := hconv s hs.2
    exact trial_current_pairing hstream hg' k hb ht hJ hs.1
      (by linarith only [hs.2, h.1]) hV hv hlim ψ

end SpontaneousStochasticity.Deductions.StrongTrials
