module

public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import MarkovProcess.Feller.Semigroup
import SpontaneousStochasticity.Deductions.Results.Viscous

/-! # Proof of the joint measurability and Feller properties of the viscous laws -/

public section

namespace SpontaneousStochasticity.Proofs

open Homogenization MarkovProcess MeasureTheory
open SpontaneousStochasticity.Viscous

/-- The canonical family satisfies the viscous characterization and is
jointly weak Borel in sample and start, with a Feller strong Markov witness at each sample. -/
theorem viscousPathFamily_properties {d : ℕ} (_hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (nu : {v : ℝ // 0 < v}) :
    ∃ L : OmegaReg d gamma → Vec d → PathLaw d,
      (∀ j, IsViscousPathFamily hgamma j nu (L j)) ∧
      @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) ∧
      ∀ j, ∃ K : SubMarkovKernelSemigroup (Vec d),
        IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup :=
  SpontaneousStochasticity.Deductions.Results.viscousPathFamily_properties _hd hgamma nu

end SpontaneousStochasticity.Proofs
