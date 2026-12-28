module

public import SpontaneousStochasticity.Deductions.Results.Block
public import SpontaneousStochasticity.Deductions.Local.Main
public import SpontaneousStochasticity.Deductions.Newton.Main
public import SpontaneousStochasticity.ABKHomogenization.Homogenization
public import SpontaneousStochasticity.Resolvent.Killed.BoundedCoefficient
public import SpontaneousStochasticity.UniformRates.Estimates
public import SpontaneousStochasticity.UniformRates.Assembly
public import SpontaneousStochasticity.UniformRates.Interfaces.Whitney
public import SpontaneousStochasticity.UniformRates.Whitney.Main
public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
public import SpontaneousStochasticity.DiffusivityTheorem.Root

/-! # Rate estimates from the coupled block contraction -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open UniformRates BlockExpansion
open scoped ENNReal

/-- Lemma 3.8: scaling and size of effective diffusivity. -/
theorem diffusivityScaling : Local.Scaling := ABKHomogenization.effectiveDiffusivity_scaling_and_size

/-- Lemma 3.7: Newtonian divergence lift. -/
theorem newtonianField : Local.newtonian_fieldStmt := Newton.newtonian_field

/-- Lemma 3.7: the logarithmic modulus of the Newtonian divergence lift. -/
theorem logModulus : type_of% (@Newton.logModulus) := @Newton.logModulus

/-- Proposition 2.5: complete-block iteration. -/
theorem rateIterate : Interfaces.Iterate.rateIterateStmt :=
  Local.rateIterate localPairing diffusivityScaling blockContraction

/-- Proposition 2.5: the boundary cell estimate using the fourth moment of the pairing. -/
theorem whitneyCell : whitneyCellStmt :=
  Local.whitneyCell localPairing UniformRates.regularityConstant_spec diffusivityScaling
    shellMoments @Resolvent.killedSkewResolventL2_linf @Resolvent.killedSkewResolventL2_energy newtonianField

private theorem remove_weight {b w g K : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) (hw : b * g ≤ w)
    (v ρ : ℝ≥0∞) (h : v + ENNReal.ofReal w * ρ ≤ ENNReal.ofReal K) :
    v + ENNReal.ofReal g * ρ ≤ ENNReal.ofReal (b⁻¹ * K) := by
  have hi := (inv_pos.mpr hb).le
  have h₁ : 1 ≤ b⁻¹ := by rw [← one_div, one_le_div hb]; exact hb₁
  have h₂ : g ≤ b⁻¹ * w := by
    rw [inv_mul_eq_div, le_div_iff₀ hb, mul_comm]
    exact hw
  rw [ENNReal.ofReal_mul hi]
  refine le_trans ?_ (mul_le_mul_right h (ENNReal.ofReal b⁻¹))
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hi]
  refine add_le_add ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) ρ)
  have he := ENNReal.ofReal_le_ofReal h₁
  rw [ENNReal.ofReal_one] at he
  simpa only [one_mul] using mul_le_mul_left he v

/-- Proposition 2.5, first estimate. Retain the strict upper bound on the
exponent supplied by the integer block iteration. -/
theorem sensitivity (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ κ C γ₀ : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        sensitivityBound d cstar (regularityConstant d cstar hc) γ κ C := by
  obtain ⟨b, C, γ₀, hb, hb₁, hC, hγ₀, hcap, hκ, hκ₁, hi⟩ :=
    rateIterate d cstar hc hd _ (UniformRates.regularityConstant_spec d cstar hc)
  refine ⟨b / Real.log 3, b⁻¹ * C, γ₀, hκ, hκ₁, mul_pos (inv_pos.mpr hb) hC,
    hγ₀, hcap, ?_⟩
  intro γ hg hs P hP m ν
  obtain ⟨_, w, ht, hbound⟩ := hi γ hg hs
  obtain ⟨h₁, h₂, h₃⟩ := hbound P hP ν m
  rw [mul_assoc b⁻¹]
  exact remove_weight hb hb₁ ht.2.2.1 _ _ (h₁.trans (ENNReal.ofReal_le_ofReal (h₂.trans h₃)))

/-- Proposition 2.5: the uniform rate. -/
theorem uniformRate : rateStmt :=
  Local.rate_of_packets localPairing diffusivityScaling blockContraction
    UniformRates.regularityConstant_spec shellMoments @Resolvent.killedSkewResolventL2_linf
    @Resolvent.killedSkewResolventL2_energy newtonianField @Resolvent.killedSkewResolventL2_twoViscosity

/-- The sensitivity projection at the prescribed regularity constant. -/
theorem sensitivityRate : Interfaces.Iterate.rateSensitivityStmt := by
  intro d c hd hc R hR
  obtain ⟨b, C, g, hb, hb₁, hC, hg, hcap, hκ, _, hi⟩ :=
    rateIterate d c hc hd R hR
  refine ⟨b / Real.log 3, b⁻¹ * C, g, hκ, mul_pos (inv_pos.mpr hb) hC, hg, hcap, ?_⟩
  intro γ hγ hsmall P hP m ν
  obtain ⟨_, w, ht, hbound⟩ := hi γ hγ hsmall
  obtain ⟨h₁, h₂, h₃⟩ := hbound P hP ν m
  rw [mul_assoc b⁻¹]
  exact remove_weight hb hb₁ ht.2.2.1 _ _ (h₁.trans (ENNReal.ofReal_le_ofReal (h₂.trans h₃)))

end SpontaneousStochasticity.Deductions.Results
