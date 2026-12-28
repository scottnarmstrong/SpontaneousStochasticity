module

public import SpontaneousStochasticity.Deductions.Spreading.Retained
public import SpontaneousStochasticity.Interfaces.Scalar
public import SpontaneousStochasticity.Statements.Defs.ScalarDissipation
import SpontaneousStochasticity.DissipationTheorem.ViscousEnergy
public import SpontaneousStochasticity.Statements.Defs.HasPathEnergyLoss
import SpontaneousStochasticity.DissipationTheorem.PathFamilies
import SpontaneousStochasticity.DissipationTheorem.AnnealedBound
import SpontaneousStochasticity.Model.OmegaReg.Properties
import SpontaneousStochasticity.Scalar.Variance

/-! # Annealed loss for the viscous and inviscid reversed scalars -/

public section

namespace SpontaneousStochasticity.Deductions.Spreading

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MarkovProcess.Semigroup
  MeasureTheory Set
open DissipationTheorem PathResults
open scoped NNReal

private theorem dissipation_loss_eq_orbit {d : ℕ} (L : Vec d → PathLaw d) (T : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) (u : ℝ≥0 → _)
    (hu : IsL2PathOrbit L ⊤ f u) (loss : ℝ) (h : HasPathEnergyLoss L T f loss) :
    loss = ‖f‖ ^ 2 - ‖u T‖ ^ 2 := by
  obtain ⟨v, hv, hloss⟩ := h
  exact hloss.trans (by rw [Scalar.scalar_pathOrbit_unique hv hu])

private theorem dissipation_integrate_loss {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {energy loss : Ω → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hE : Integrable energy μ)
    (hEbound : (∫ j, energy j ∂μ) ≤ 1 / 4 * K)
    (hloss : ∀ j, loss j = K - energy j) :
    Integrable loss μ ∧ (1 / 2 : ℝ) * K ≤ ∫ j, loss j ∂μ := by
  rw [show loss = fun j => K - energy j from funext hloss]
  refine ⟨(integrable_const K).sub hE, ?_⟩
  rw [integral_sub (integrable_const K) hE, integral_const, probReal_univ, one_smul]
  linarith only [hEbound, hK]

/-- The expected loss is bounded below for both signs at the observation
time, by subtracting the retained energy from the deterministic initial energy. -/
theorem half_energy
    (h_gauss : gaussianApproximationStmt)
    (h_autocorr : Interfaces.Autocorr.autocorrelationStmt)
    (h_scalar : Interfaces.Scalar.scalarStmt)
    (h_energy : Interfaces.Scalar.dissipationIStmt)
    (h_semigroups : Interfaces.Invariance.ideasCurrentsSemigroupsStmt)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ a : {r : ℝ // 3 ≤ r}, ∀ (cstar : ℝ) (hcstar : 0 < cstar),
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
        ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      let viscous := Viscous.livePathLawFor hd hg
      let H := Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∀ (ell : ℝ) (hell : 0 < ell) (nu : {v : ℝ // 0 < v}),
        nu.1 ≤ Real.rpow ell gamma →
      ∀ f : H, (∃ z : Vec d, ∀ᵐ x ∂volume,
          ell < ‖WithLp.toLp 2 (x - z)‖ → f x = 0) →
      let T := halfEnergyTime ⟨gamma, hgamma.1⟩ ⟨cstar, hcstar⟩
        ⟨a.1, lt_of_lt_of_le (by norm_num) a.2⟩ ⟨ell, hell⟩
      ∃ (positiveLoss : OmegaReg d gamma → ℝ) (limitLoss : A → ℝ),
        (∀ j, HasPathEnergyLoss (viscous j nu) T f (positiveLoss j)) ∧
        (∀ j, HasPathEnergyLoss (L j) T f (limitLoss j)) ∧
        (∀ (flow rev : OmegaReg d gamma), rev.1 = ShellField.negateSequence flow.1 →
          ∀ theta grad, IsViscousScalar hg flow nu f theta grad →
            scalarDissipation nu T grad = positiveLoss rev) ∧
        ∀ mu : Measure (ShellSequence d),
          (mu = P.toMeasure ∨ mu = P.toMeasure.map ShellField.negateSequence) →
          let muReg := mu.comap (Subtype.val : OmegaReg d gamma → ShellSequence d)
          let muA := mu.comap (Subtype.val : A → ShellSequence d)
          Integrable positiveLoss muReg ∧ Integrable limitLoss muA ∧
          (1 / 2 : ℝ) * ‖f‖ ^ 2 ≤ (∫ j, positiveLoss j ∂muReg) ∧
          (1 / 2 : ℝ) * ‖f‖ ^ 2 ≤ (∫ j, limitLoss j ∂muA) := by
  obtain ⟨a, ha⟩ := retained_energy h_gauss h_autocorr d hd
  refine ⟨a, ?_⟩
  intro cstar hcstar
  obtain ⟨g₀, hg₀⟩ := ha cstar hcstar
  refine ⟨g₀, ?_⟩
  intro gamma hgamma P hP hg viscous H A hAreg L hL ell hell nu hnu f hs T
  have hReg := Model.omegaReg_properties P hP
  obtain ⟨Sν, hSν⟩ := Classical.skolem.mp
    (fun j => ((h_semigroups d hd gamma hg).1 j nu).exists)
  obtain ⟨S, hS⟩ := Classical.skolem.mp
    (fun j => ((h_semigroups d hd gamma hg).2 P A hAreg L hL j).exists)
  let lossν (j : OmegaReg d gamma) := ‖f‖ ^ 2 - ‖Sν j T f‖ ^ 2
  let loss (j : A) := ‖f‖ ^ 2 - ‖S j T f‖ ^ 2
  have hlν (j) : HasPathEnergyLoss (viscous j nu) T f (lossν j) :=
    ⟨fun t => Sν j t f, (hSν j f).1, rfl⟩
  have hl (j) : HasPathEnergyLoss (L j) T f (loss j) :=
    ⟨fun t => S j t f, (hS j f).1, rfl⟩
  refine ⟨lossν, loss, hlν, hl, ?_, ?_⟩
  · intro flow rev hr theta grad htheta
    have ho := ((h_scalar d hd gamma hg).1 flow rev hr f nu).2 theta grad htheta
    exact (dissipation_scalar_energy_cond h_energy hd hg flow rev hr nu T htheta).trans
      (dissipation_loss_eq_orbit (viscous rev nu) T f theta ho _ (hlν rev)).symm
  · intro mu hmu
    have hmuP := dissipation_signMeasure_eq hP hmu
    subst mu
    have h := hg₀ gamma hgamma P hP A hAreg L hL ell hell nu hnu f hs P.toMeasure (Or.inl rfl)
    obtain ⟨hIntν, hboundν⟩ := h.1 Sν hSν
    obtain ⟨hInt, hbound⟩ := h.2 S hS
    let : IsProbabilityMeasure
        (P.toMeasure.comap (Subtype.val : OmegaReg d gamma → ShellSequence d)) :=
      dissipation_probability_comap P hReg.1 hReg.2.1
    let : IsProbabilityMeasure (P.toMeasure.comap (Subtype.val : A → ShellSequence d)) :=
      dissipation_probability_comap P hL.2.1 hL.2.2.1
    have hν := dissipation_integrate_loss (sq_nonneg ‖f‖) hIntν hboundν (fun j =>
      dissipation_loss_eq_orbit (viscous j nu) T f _ (hSν j f).1 _ (hlν j))
    have hstar := dissipation_integrate_loss (sq_nonneg ‖f‖) hInt hbound (fun j =>
      dissipation_loss_eq_orbit (L j) T f _ (hS j f).1 _ (hl j))
    exact ⟨hν.1, hstar.1, hν.2, hstar.2⟩

end SpontaneousStochasticity.Deductions.Spreading
