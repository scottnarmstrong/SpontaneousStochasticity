module

public import SpontaneousStochasticity.PathResults.Interfaces.Elliptic
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Deductions.Weighted.Killed
import SpontaneousStochasticity.Deductions.Weighted.Local
import SpontaneousStochasticity.Deductions.Weighted.Whole
import SpontaneousStochasticity.PathResults.Weighted.Main
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # Weighted energy identities for viscous resolvents -/

public section

namespace SpontaneousStochasticity.Deductions.Weighted

open Homogenization MeasureTheory Resolvent PathResults

/-- Lemma 8.6. A killed adjoint weight at twice the discount gives the
Dirichlet energy identity and the whole-space dissipation inequality. -/
theorem weightedEnergy (hLaws : viscousLawsStmt)
    (hInvariant : Interfaces.Invariance.dissInvarianceIiStmt)
    (hResolvent : Interfaces.Energyform.dissResolventStmt) : weightedEnergyStmt := by
  intro d hd γ hg j ν lam hlam z r hr Q k η hη hpos
  let : NeZero d := ⟨by omega⟩
  have hQ : IsOpenBoundedConvexDomain Q := killed_openCube_domain z r
  have hk : ∀ x, matTranspose (k x) = -k x := killed_anchoredStream_skew hg j
  have hkc : Continuous k := killed_anchoredStream_continuous hg j
  obtain ⟨W, hW⟩ := PathResults.Weighted.exists_weight hd z hr ν.property
    (show 0 ≤ 2 * lam by positivity) (transpose_neg_stream hk) hkc.neg hη
  exact ⟨W, hW, killed_formula hQ ν.property hlam hk hkc hη hpos hW,
    whole_formula hLaws hInvariant hResolvent hd hlam hQ hη hpos hW⟩

end SpontaneousStochasticity.Deductions.Weighted
