module

public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Interfaces.Energyform
public import SpontaneousStochasticity.Viscous.Exist.Occupation
public import Mathlib.Probability.Moments.Variance

/-! # Stationary dissipation -/

public section

namespace SpontaneousStochasticity.Interfaces.Coverage

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
open scoped Topology

/-- Simultaneous stationary dissipation for both stream signs and all positive discounts and
nonzero real sources. The limit resolvent is represented by the mean occupation. -/
@[expose] noncomputable def resolventDissipationStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ), 0 < cstar →
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
        ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
          (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
        ∃ B : Set (ShellSequence d), B ⊆ A ∧
          MeasurableSet B ∧ P.toMeasure B = 1 ∧ SignInvariant B ∧
          ∀ j ∈ B, ∀ flow : A, (flow.1 = j ∨ flow.1 = ShellField.negateSequence j) →
            ∀ (lam : ℝ), 0 < lam →
            let L2 := Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))
            ∀ f : L2, f ≠ 0 →
              let O := Viscous.occupationIntegral Set.univ lam (⇑f)
              let mean := fun x : Vec d => ∫ w, O w ∂(L flow x).toMeasure
              let secondMoment := fun x : Vec d => ∫ w, (O w) ^ 2 ∂(L flow x).toMeasure
              let variance := fun x : Vec d => ProbabilityTheory.variance O (L flow x).toMeasure
              (∀ᵐ x ∂volume,
                (∀ᵐ w : ContinuousPath (Vec d) ∂(L flow x).toMeasure,
                  IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * f (w t.toNNReal))
                    (Set.Ici 0)) ∧
                Integrable O (L flow x).toMeasure ∧
                Integrable (fun w => (O w) ^ 2) (L flow x).toMeasure) ∧
              Integrable secondMoment volume ∧
              (∫ x, secondMoment x) ≤ lam⁻¹ ^ 2 * ‖f‖ ^ 2 ∧
              Integrable variance volume ∧
              ∃ (u : L2) (uNu : {v : ℝ // 0 < v} →
                L2 × Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
                (⇑u =ᵐ[volume] mean) ∧
                (∀ nu, Energyform.isWholeSpaceWeakResolvent hg ⟨flow.1, hAreg flow.2⟩
                  nu lam f (uNu nu)) ∧
                let dissipation := fun nu : {v : ℝ // 0 < v} => nu.1 * ‖(uNu nu).2‖ ^ 2
                let pairingLoss := (∫ x, f x * u x) - lam * ‖u‖ ^ 2
                let varianceLoss := lam * ∫ x, variance x
                let rightZero : Filter {v : ℝ // 0 < v} :=
                  Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))
                Tendsto dissipation rightZero (𝓝 pairingLoss) ∧
                pairingLoss = varianceLoss ∧ 0 < varianceLoss

end SpontaneousStochasticity.Interfaces.Coverage
