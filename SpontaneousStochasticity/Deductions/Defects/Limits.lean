module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.CurrentResults.Defects.Dyadic
import SpontaneousStochasticity.CurrentResults.Defects.Cube
import SpontaneousStochasticity.CurrentResults.Defects.Physical
import SpontaneousStochasticity.Domain.FluxUniqueness

/-! # The common viscosity sequence and positivity of the local dissipation -/

public section

namespace SpontaneousStochasticity.Deductions.Defects

open CurrentResults CurrentResults.Defects Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

variable {d : ℕ} {γ : ℝ} {G U : Opens (Vec d)}

open Cellprob Interfaces.Domain

/-- Only the approximants, current and intrinsic pairing are needed before Step 4. -/
@[expose] def Pairings (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ) (L : Vec d → PathLaw d) : Prop :=
  ∀ G : Opens (Vec d), isScalarGeneratorDomainSet G →
    ∀ u v, HasPathGeneratorValue L G u v →
      UnitApproximation (anchoredStream hg k) G u v ∧ GraphCurrent γ (anchoredStream hg k) G u v ∧
        ∀ χ : 𝓓(G, ℝ), ∃! D : ℝ, IsLocalDissipation γ (anchoredStream hg k) u v χ D

/-- Lemma 10.9(iii). Positivity follows by testing the common sequence on each window. -/
theorem viscous_limits (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (L : Vec d → PathLaw d) (hp : Pairings hg k L)
    (A : ℝ) (B : ℝ → ℝ) (hB : ∀ s, 0 ≤ B s)
    (hK : GoodFactors (dyadicBudget hg k (5 * γ / 4) 1))
    (hb : ∀ i M, GradientBounds hg k (cellDyadicViscosity i) M
      ((3 : ℝ) ^ ((1 : ℝ) * M.val) * (dyadicBudget hg k (5 * γ / 4) 1 i).toReal)
      (5 * γ / 4) A B)
    (hs : ∀ M : ℕ+, ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : PosReal, ν.1 ≤ 1 →
      ∀ t : DirichletTrial (triadicCube d M),
        HasSobolevNormLE (1 - 3 * γ / 4) (extendedPotential t)
          (C * Real.sqrt (‖potential t‖ ^ 2 + ‖t.2.1.2‖ ^ 2 +
            (currentEnergy hg k ν t.1.toH1Function t.2).toReal))) :
    DefectLimits hg k L := by
  unfold DefectLimits
  intro K factors good
  refine ⟨exists_indices hK, ?_⟩
  intro I hI ν
  refine ⟨dyadic_tendsto hI.1, ?_⟩
  intro G hG u v hu w hw χ hχ e E
  unfold Pairings at hp
  obtain ⟨ha, _, hd⟩ := hp G hG u v hu
  obtain ⟨D, hD, _⟩ := hd χ
  obtain ⟨ζ, hζ⟩ := Domain.domain_exists_supported_cutoff G χ.hasCompactSupport χ.tsupport_subset
  have ht := dyadic_limit hg k factors A B hB hb I hI.1 hI.2 hG ha hw χ ζ hζ hD
  have hn : ∀ r, 0 ≤ E r := fun r => integral_nonneg fun x =>
    mul_nonneg (mul_nonneg (hχ x) r.2.le) (vecNormSq_nonneg _)
  refine ⟨fun r => window_integrable χ r (w r), D, hD,
    ge_of_tendsto ht (Eventually.of_forall fun n => hn (ν n)), ht, ?_⟩
  rintro ⟨M, rfl⟩
  obtain ⟨C, hC, hc⟩ := hs M
  exact cube_limit hg k M C hC hc u v ha w hw χ ζ hζ D hD

end SpontaneousStochasticity.Deductions.Defects
