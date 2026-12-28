module

public import SpontaneousStochasticity.Deductions.Assembly
public import SpontaneousStochasticity.Deductions.Iterations.Main
public import SpontaneousStochasticity.Deductions.Depth.Main
public import SpontaneousStochasticity.PathResults.Assembly.Exits
public import SpontaneousStochasticity.Scale.KilledResolvent
public import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
public import SpontaneousStochasticity.Deductions.Covariance.Main
public import SpontaneousStochasticity.Deductions.Results.Viscous
public import SpontaneousStochasticity.Deductions.Results.Rates

/-! # Operator convergence and covariance -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open PathResults UniformRates

/-- Proposition 2.5: uniform rates and measurability. -/
theorem rates : rateStmt ∧ supremaMeasurableStmt := ⟨Results.uniformRate, UniformRates.suprema⟩

/-- Proposition 7.3: lattice operator limits. -/
theorem lattice : latticeStmt := by
  intro d cstar hd hc
  let : NeZero d := ⟨by omega⟩
  obtain ⟨κ, hκ⟩ := rates.1 d cstar hd hc
  obtain ⟨g, hg, hcap, h⟩ := closedCubeRate d cstar hd hc κ hκ
  exact ⟨κ, hκ, ⟨g, hg, hcap⟩, fun γ hγ => h γ hγ.1 hγ.2⟩

/-- Proposition 7.3: finite products of resolvents. -/
theorem iterates : iteratesStmt := Iterations.iterates

/-- The operator event also satisfies the finite matrix rate. -/
theorem iteratesRate : iteratesRateStmt := Iterations.iteratesRate

/-- The common closed-cube event. -/
theorem closedEvent : Interfaces.Closed.closedCubeEventExistsStmt := by
  intro d cstar hd hc
  let : NeZero d := ⟨by omega⟩
  obtain ⟨κ, hκ, g, h⟩ := lattice d cstar hd hc
  refine ⟨g.1, g.2.1, g.2.2, ?_⟩
  intro γ hg hs P hP
  obtain ⟨E, hm, hp, he, hj⟩ := h γ ⟨hg, hs⟩ P hP
  have hk := hκ.1
  exact ⟨E, iterates d hd γ _ (κ / (4 * (d : ℝ))) (by positivity) P E hm hp he hj⟩

/-- Proposition 3.10: discounted and undiscounted exit estimates. -/
theorem cubeExits : cubeExitsStmt := PathResults.cubeExits

/-- Lemma 7.1: covariance of the killed resolvent. -/
theorem killedScaling : Covariance.killedScalingStmt := Scale.killedResolventRep_triadic

/-- Lemma 7.9: translation covariance. -/
theorem viscousPathLaw_translate : type_of% (@SpontaneousStochasticity.Viscous.viscousPathLaw_translate) :=
  Covariance.viscousPathLaw_translate viscousLaws killedScaling

/-- Lemma 7.9: dilation covariance. -/
theorem viscousPathLaw_dilate : type_of% (@SpontaneousStochasticity.Viscous.viscousPathLaw_dilate) :=
  Covariance.viscousPathLaw_dilate viscousLaws killedScaling

/-- Proposition 8.2(a): dilation invariance of the common event. -/
theorem limitCovarianceA : Interfaces.Event.limitCovarianceAStmt := Covariance.limitCovarianceAStmt_holds

/-- Proposition 8.2(b): dilation of the limit family. -/
theorem limitCovarianceB : Interfaces.Event.limitCovarianceBStmt :=
  Covariance.limitCovarianceBStmt_holds viscousLaws killedScaling

/-- Proposition 8.2(c): translation of the limit family. -/
theorem limitCovarianceC : Interfaces.Event.limitCovarianceCStmt :=
  Covariance.limitCovarianceCStmt_holds viscousLaws killedScaling

end SpontaneousStochasticity.Deductions.Results
