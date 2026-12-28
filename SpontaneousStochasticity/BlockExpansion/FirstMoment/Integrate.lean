module

public import SpontaneousStochasticity.BlockExpansion.FirstMoment.Mean
public import SpontaneousStochasticity.BlockExpansion.FirstMoment.Score
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # Integration of the simultaneous score bound over the full cover -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.FirstMoment

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing PairingScaling
open Interfaces.Common Interfaces.Contract Interfaces.Dirmean Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

noncomputable abbrev padding (d : ℕ) := 2 * (3 : ℝ) ^ ((d : ℝ) * 2)

theorem padding_pos (d : ℕ) : 0 < padding d := by unfold padding; positivity

theorem sensitivity_nonneg (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ) :
    0 ≤ cutoffSensitivity P hP m ν :=
  div_nonneg (mul_nonneg ν.2.le (abs_nonneg _)) (effectiveDiffusivity P hP m ν).2.le

/-- Count the full groups once and pass from a samplewise bound to the lower integral. -/
theorem integrate_cover {ν : Set.Ioi (0 : ℝ)} {m h k l : ℤ} {R U V θ ρ : ℝ}
    {χ : Vec d → ℝ} {I S : Finset (Vec d)} {G : Vec d → Finset (Vec d)}
    (hP : ShellLaw d γ cstar P) (hg : 0 < γ) (hk : 2 ≤ k) (hh : k ≤ h)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (ht : 0 ≤ θ) (hr : 0 ≤ ρ)
    (hc : GroupCover m h k l I S G) (hp : Partition m h S χ)
    (hst : 1/2 ≤ (effectiveDiffusivity P hP (m+h) ν : ℝ) / effectiveDiffusivity P hP m ν)
    (hgroups : ∀ x ∈ I, ∃ b : ShellSequence d → ℝ, Majorant P b ((G x).card *
        price U V θ ρ (gain d k) (decay l) (small γ h)) ∧
      ∀ᵐ ω ∂P.toMeasure, GroupBound ν m h ω (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν)
        (effectiveDiffusivity P hP (m+h) ν) χ (G x) (b ω)) :
    (∫⁻ ω, localPairingRandomScore hP R (m+h) ν 0 ω ∂P.toMeasure) ≤
      ENNReal.ofReal (price (1+padding d*U) (padding d*V) θ ρ (gain d k) (decay l) (small γ h)) := by
  classical
  choose! b hb hbg using hgroups
  have hb' (x) (hx : x ∈ I) : Majorant P (b x) (((3 ^ (d*(k+1).toNat) : ℕ) : ℝ) *
      price U V θ ρ (gain d k) (decay l) (small γ h)) := by
    rw [← (hc.2.1 x hx).2.1]
    exact hb x hx
  have hw := (Majorant.sum I hb').scale
    (by positivity : 0 ≤ 2 * (3 : ℝ) ^ (-(d : ℤ)*h))
  apply Majorant.lintegral (hw.mono ?_)
  · have hall := I.eventually_all.mpr hbg
    have hreg : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
      (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
    filter_upwards [hall, hreg] with ω hω hω'
    exact score_bound hP hg ⟨ω,hω'⟩ ν R hc hp hst hω
  · rw [← mul_assoc, ← mul_assoc]
    exact total_price hu hv ht hr (by unfold gain; positivity) (by unfold decay; positivity)
      (small_nonneg γ h) (count_bound hk hh hc.2.2.2.2.2.1)

/-- Restore the extended fourth moment without losing the zero case. -/
theorem price_ennreal {U V θ b a δ : ℝ} {ρ : ℝ≥0∞}
    (hu : 0 ≤ U) (hv : 0 ≤ V) (ht : 0 ≤ θ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hd : 0 ≤ δ) (hr : ρ < ∞) :
    ENNReal.ofReal (price U V θ ρ.toReal b a δ) =
      ENNReal.ofReal (U * θ) + ENNReal.ofReal (U*(b+a) + V*δ) * ρ := by
  unfold price
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)
    (q := ρ.toReal), ENNReal.ofReal_toReal hr.ne]

end SpontaneousStochasticity.BlockExpansion.FirstMoment
