module

public import SpontaneousStochasticity.DissipationTheorem.AnnealedBound
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.DissipationTheorem.ViscousEnergy
public import SpontaneousStochasticity.Statements.Defs.HasPathEnergyLoss
public import SpontaneousStochasticity.Interfaces.Contract
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.IsViscousScalar
public import SpontaneousStochasticity.Statements.Defs.IsL2PathOrbit
public import SpontaneousStochasticity.Statements.Defs.ScalarDissipation
public import SpontaneousStochasticity.Statements.Defs.HalfEnergyTime
public import Mathlib.MeasureTheory.Measure.Comap
import SpontaneousStochasticity.Deductions.Results.Main

/-! # Anomalous dissipation in Theorem 1.4 -/

public section

namespace SpontaneousStochasticity.Proofs

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess
  MarkovProcess.Semigroup MeasureTheory
open scoped NNReal Topology

/-- The unconditional proof of the statement of `anomalousDissipation`. -/
theorem anomalousDissipation (d : ℕ) (_hd : 2 ≤ d) :
    ∃ a : {r : ℝ // 3 ≤ r}, ∀ (cstar : ℝ) (hcstar : 0 < cstar),
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hsmall : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
        ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hsmall j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      let L2 := Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))
      (∀ (flow rev : OmegaReg d gamma), rev.1 = ShellField.negateSequence flow.1 →
        ∀ (nu : {v : ℝ // 0 < v}) (theta0 : L2),
          (∃ theta grad, IsViscousScalar hsmall flow nu theta0 theta grad) ∧
          ∀ theta grad, IsViscousScalar hsmall flow nu theta0 theta grad →
            IsL2PathOrbit (viscous rev nu) ⊤ theta0 theta ∧
            ∀ T, scalarDissipation nu T grad = ‖theta0‖ ^ 2 - ‖theta T‖ ^ 2) ∧
      (∃ B : Set (ShellSequence d), ∃ hBA : B ⊆ A,
        SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ (flow rev : A),
          (flow.1 = j ∨ flow.1 = ShellField.negateSequence j) →
          rev.1 = ShellField.negateSequence flow.1 →
          ∀ theta0 : L2, theta0 ≠ 0 → ∀ T : ℝ≥0, 0 < T →
            ∃ thetaStar : ℝ≥0 → L2,
              IsL2PathOrbit (L rev) ⊤ theta0 thetaStar ∧
              let loss := ‖theta0‖ ^ 2 - ‖thetaStar T‖ ^ 2
              let variance := fun x : Vec d =>
                (∫ p : ContinuousPath (Vec d), (theta0 (p T)) ^ 2 ∂(L rev x).toMeasure) -
                (∫ p : ContinuousPath (Vec d), theta0 (p T) ∂(L rev x).toMeasure) ^ 2
              (∀ (thetaNu : {v : ℝ // 0 < v} → ℝ≥0 → L2)
                (gradNu : {v : ℝ // 0 < v} → ScalarGradient d),
                (∀ nu, IsViscousScalar hsmall ⟨flow.1, hAreg flow.2⟩ nu
                  theta0 (thetaNu nu) (gradNu nu)) →
                let rightZero : Filter {v : ℝ // 0 < v} :=
                  Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))
                Tendsto (fun nu => thetaNu nu T) rightZero (𝓝 (thetaStar T)) ∧
                Tendsto (fun nu => scalarDissipation nu T (gradNu nu)) rightZero (𝓝 loss)) ∧
              (∀ᵐ x ∂volume, Integrable (fun p : ContinuousPath (Vec d) => (theta0 (p T)) ^ 2)
                (L rev x).toMeasure) ∧
              Integrable variance volume ∧ loss = (∫ x, variance x) ∧ 0 < loss) ∧
      ∀ (ell : ℝ) (hell : 0 < ell) (nu : {v : ℝ // 0 < v}),
        nu.1 ≤ Real.rpow ell gamma →
        ∀ theta0 : L2,
          (∃ z : Vec d, ∀ᵐ x ∂volume, ell < ‖WithLp.toLp 2 (x - z)‖ → theta0 x = 0) →
          let T := halfEnergyTime ⟨gamma, hgamma.1⟩ ⟨cstar, hcstar⟩
            ⟨a.1, lt_of_lt_of_le (by norm_num) a.2⟩ ⟨ell, hell⟩
          ∃ (positiveLoss : OmegaReg d gamma → ℝ) (limitLoss : A → ℝ),
            (∀ j, HasPathEnergyLoss (viscous j nu) T theta0 (positiveLoss j)) ∧
            (∀ j, HasPathEnergyLoss (L j) T theta0 (limitLoss j)) ∧
            (∀ (flow rev : OmegaReg d gamma), rev.1 = ShellField.negateSequence flow.1 →
              ∀ theta grad, IsViscousScalar hsmall flow nu theta0 theta grad →
                scalarDissipation nu T grad = positiveLoss rev) ∧
            ∀ mu : Measure (ShellSequence d),
              (mu = P.toMeasure ∨ mu = P.toMeasure.map ShellField.negateSequence) →
              let muReg := mu.comap (Subtype.val : OmegaReg d gamma → ShellSequence d)
              let muA := mu.comap (Subtype.val : A → ShellSequence d)
              Integrable positiveLoss muReg ∧ Integrable limitLoss muA ∧
              (1 / 2 : ℝ) * ‖theta0‖ ^ 2 ≤ (∫ j, positiveLoss j ∂muReg) ∧
              (1 / 2 : ℝ) * ‖theta0‖ ^ 2 ≤ (∫ j, limitLoss j ∂muA) :=
  SpontaneousStochasticity.Deductions.Results.anomalousDissipation d _hd

end SpontaneousStochasticity.Proofs
