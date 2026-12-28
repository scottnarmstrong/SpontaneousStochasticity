module

public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import MarkovProcess.Feller.Semigroup
public import SpontaneousStochasticity.Viscous.Assembly.Construction

/-! # The canonical viscous law at each sample and viscosity -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess

variable {d : ℕ} {gamma : ℝ} (hd : 2 ≤ d)
  (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})

/-- The law selected by smooth approximation in Proposition 7.8. -/
noncomputable def livePathLawFor : Vec d → PathLaw d :=
  (construction d hd gamma hgamma).choose j nu

theorem livePathLawFor_constructed :
    Deductions.Constructed (d := d) hgamma (livePathLawFor hd hgamma) :=
  (construction d hd gamma hgamma).choose_spec

theorem livePathLawFor_isViscousPathFamily :
    IsViscousPathFamily hgamma j nu (livePathLawFor hd hgamma j nu) :=
  ((livePathLawFor_constructed hd hgamma).2 j).2 nu |>.1

theorem livePathLawFor_exists_feller :
    ∃ K : SubMarkovKernelSemigroup (Vec d),
      IsStrongMarkovPathFamily (livePathLawFor hd hgamma j nu) K ∧ K.IsFellerKernelSemigroup :=
  ((livePathLawFor_constructed hd hgamma).2 j).2 nu |>.2.1

end SpontaneousStochasticity.Viscous
