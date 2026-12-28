module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import SpontaneousStochasticity.CurrentResults.Frequencies.Dyadic
import SpontaneousStochasticity.CurrentResults.Frequencies.Scaling
import SpontaneousStochasticity.CurrentResults.Frequencies.Split

/-! # The frequency argument on a single cube -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.TrialBounds

open CurrentResults Homogenization MeasureTheory Resolvent Yaglom
open scoped ENNReal

variable {d : ℕ} {γ : ℝ} {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32} {k : OmegaReg d γ} {M : ℕ+}

/-- Unit trials in one dyadic block, with the cell factor retained. -/
def Coarse (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ) (M : ℕ+) (t D : ℝ)
    (K : ℕ → ℝ≥0∞) : Prop :=
  ∀ (i : ℕ) (ν : PosReal),
    (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ ν.1 → ν.1 ≤ (2 : ℝ) ^ (-(i : ℤ)) →
    ∀ p : DirichletTrial (triadicCube d M), trialCost hg k ⟨1, one_pos⟩ ν p ≤ 1 →
      HasSobolevNormLE t (extendedPotential p) (D * (K i).toReal)

/-- The two bounds for the frequency split at a given order. -/
def DualBounds (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ) (M : ℕ+) (t : ℝ) : Prop :=
  ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ (i : ℕ) (ν : PosReal),
    (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ ν.1 → ν.1 ≤ (2 : ℝ) ^ (-(i : ℤ)) →
    ∀ p : DirichletTrial (triadicCube d M), trialCost hg k ⟨1, one_pos⟩ ν p ≤ 1 →
      HasSobolevNormLE t (extendedPotential p) (C * (1 + (i : ℝ)) ^ 2) ∧
      ∀ (g : WholeL2 d) (A : ℝ), HasSobolevNormLE (-t) (⇑g) A →
        Integrable (fun x => g x * extendedPotential p x) ∧
        (∫ x, g x * extendedPotential p x) ^ 2 ≤ C * (A ^ 2 + ν.1 ^ κ * ‖g‖ ^ 2)

/-- Lemma 10.7. Split at the frequency balancing the viscosity power.
The remaining power absorbs the polynomial loss on each dyadic block. -/
theorem uniform_of_dual {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    (h : DualBounds hg k M t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : PosReal, ν.1 ≤ 1 →
      ∀ p : DirichletTrial (triadicCube d M),
        let E := currentEnergy hg k ν p.1.toH1Function p.2
        E < ⊤ ∧ HasSobolevNormLE s (extendedPotential p)
          (C * Real.sqrt (‖potential p‖ ^ 2 + ‖p.2.1.2‖ ^ 2 + E.toReal)) := by
  obtain ⟨C, κ, hC, hκ, htest⟩ := h
  have hδ : 0 < κ * (t - s) / (2 * s) :=
    div_pos (mul_pos hκ (sub_pos.mpr hst)) (by positivity)
  obtain ⟨B, hB⟩ := Frequencies.dyadic_bound hδ hC
  refine ⟨Real.sqrt (3 * C + B ^ 2), Real.sqrt_nonneg _, fun ν hν => ?_⟩
  obtain ⟨i, hlo, hhi, hpow⟩ := hB ν hν
  apply Frequencies.of_unit_bound hg k (killed_openCube_domain 0 ((3 : ℝ) ^ M.val)) ν
  intro p hp
  obtain ⟨hc, hd⟩ := htest i ν hlo hhi p hp
  exact Frequencies.frequency_bound hs (hst.le.trans ht) hst ν.2 hν hκ hC hc
    (fun g A hA => (hd g A hA).2) hpow

end SpontaneousStochasticity.Deductions.TrialBounds
