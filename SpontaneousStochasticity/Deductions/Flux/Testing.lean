module

public import SpontaneousStochasticity.BlockExpansion.FluxTest.Interface
import all SpontaneousStochasticity.BlockExpansion.Stationary.Flux

/-! # Single and paired tests for stationary skew fluxes

We choose the same exponent for every flux in the family. For the paired test
only the difference of the two products needs an integrable majorant.
-/

public section

namespace SpontaneousStochasticity.Deductions.Flux

open MeasureTheory Homogenization Grad Filter BlockExpansion
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {γ cstar ρ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {κ : ShellSequence d → Vec d → Mat d}

/-- The Sobolev threshold lies between one and two in every admissible dimension. -/
private theorem testingExponent (hP : ShellLaw d γ cstar P) :
    2 ≤ d ∧ ∃ p : ℝ, 1 ≤ p ∧ 2 * d / ((d : ℝ) + 2) < p ∧ p < 2 := by
  obtain ⟨h, _, _, _, _, _⟩ := hP
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast h.dimension
  have hpos : 0 < (d : ℝ) + 2 := by positivity
  obtain ⟨p, hp, hp'⟩ := exists_between
    (show 2 * d / ((d : ℝ) + 2) < 2 from (div_lt_iff₀ hpos).2 (by linarith))
  exact ⟨h.dimension, p, le_trans ((le_div_iff₀ hpos).2 (by linarith)) hp.le, hp, hp'⟩

/-- Lemma 4.1(ii) for a single potential and a solenoidal field. -/
theorem singleTest (ht : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    {F : ShellGradientL2 P} (hF : F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    {J : ShellSequence d → HilbertVec d} (hJ : SolenoidalRealization P J)
    (hp : ∀ p : ℝ, 1 ≤ p → p < 2 → MemLp J (ENNReal.ofReal p) P.toMeasure)
    (hi : Integrable (fun ω => ⟪J ω, F ω⟫_ℝ) P.toMeasure) :
    (∫ ω, ⟪J ω, F ω⟫_ℝ ∂P.toMeasure) = 0 := by
  obtain ⟨hd, p, hp₁, hlo, hhi⟩ := testingExponent hP
  have h := (ht d hd γ cstar P hP p hlo hhi).2 1 (fun _ => F) (fun _ => J)
    (fun _ => ⟨hF, hp p hp₁ hhi, hJ⟩)
  simpa only [Fin.sum_univ_one] using h (by simpa only [Fin.sum_univ_one] using hi)

/-- Subtraction preserves both local square integrability and divergence freedom. -/
theorem solenoidalSub {J K : ShellSequence d → HilbertVec d}
    (hJ : SolenoidalRealization P J) (hK : SolenoidalRealization P K) :
    SolenoidalRealization P (J - K) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ K]
  exact Stationary.solenoidal_add hJ (Stationary.solenoidal_smul _ hK)

/-- The affine gradients give fluxes with every moment strictly below two
by Hölder's inequality and the moments of the skew part. -/
theorem fluxMoment (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (e : Vec d) (F : ShellGradientL2 P) (p : ℝ) (hp : 1 ≤ p) (h₂ : p < 2) :
    MemLp (shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω))
      (ENNReal.ofReal p) P.toMeasure :=
  memLp_shellSkewFlux hκ ν ((memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)) hp h₂

/-- Lemma 4.1(ii) with the second flux negated. The integration is performed
after subtraction, including when neither term is separately integrable. -/
theorem pairedTest (ht : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    {F H : ShellGradientL2 P} (hF : F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (hH : H ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    {J K : ShellSequence d → HilbertVec d}
    (hJ : SolenoidalRealization P J) (hK : SolenoidalRealization P K)
    (hpJ : ∀ p : ℝ, 1 ≤ p → p < 2 → MemLp J (ENNReal.ofReal p) P.toMeasure)
    (hpK : ∀ p : ℝ, 1 ≤ p → p < 2 → MemLp K (ENNReal.ofReal p) P.toMeasure)
    (hi : Integrable (fun ω => ⟪J ω, H ω⟫_ℝ - ⟪K ω, F ω⟫_ℝ) P.toMeasure) :
    (∫ ω, (⟪J ω, H ω⟫_ℝ - ⟪K ω, F ω⟫_ℝ) ∂P.toMeasure) = 0 := by
  obtain ⟨hd, p, hp₁, hlo, hhi⟩ := testingExponent hP
  have hneg : SolenoidalRealization P (-K) := by
    rw [← neg_one_smul ℝ K]
    exact Stationary.solenoidal_smul _ hK
  have h := (ht d hd γ cstar P hP p hlo hhi).2 2 ![H, F] ![J, -K] (by
    intro i
    fin_cases i
    · exact ⟨hH, hpJ p hp₁ hhi, hJ⟩
    · exact ⟨hF, (hpK p hp₁ hhi).neg, hneg⟩)
  have he : (fun ω => ∑ i : Fin 2, ⟪![J, -K] i ω, ![H, F] i ω⟫_ℝ) =
      fun ω => ⟪J ω, H ω⟫_ℝ - ⟪K ω, F ω⟫_ℝ := by
    funext ω
    rw [Fin.sum_univ_two]
    change ⟪J ω, H ω⟫_ℝ + ⟪-K ω, F ω⟫_ℝ = _
    rw [inner_neg_left, sub_eq_add_neg]
  rw [he] at h
  exact h hi

end SpontaneousStochasticity.Deductions.Flux
