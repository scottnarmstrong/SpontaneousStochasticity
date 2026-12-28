module

public import SpontaneousStochasticity.Deductions.Spreading.HalfEnergy
public import SpontaneousStochasticity.Deductions.Spreading.Positive
import SpontaneousStochasticity.Deductions.Spreading.Scalar
import SpontaneousStochasticity.DissipationTheorem.ViscousEnergy
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Deductions.Chain.Viscous

/-! # Anomalous dissipation for both stream signs -/

public section

namespace SpontaneousStochasticity.Deductions.Spreading

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess
  MarkovProcess.Semigroup MeasureTheory
open DissipationTheorem PathResults
open scoped NNReal Topology

/-- Theorem 1.4. Rigidity of the integrated scalar orbit gives strict loss,
and the Gaussian small-ball estimate gives the annealed loss at the support scale. -/
theorem anomalousDissipation
    (h_gauss : gaussianApproximationStmt)
    (h_rigidity : rigidityInput)
    (h_invariance : Interfaces.Invariance.dissInvarianceIiStmt)
    (h_dissipation : Interfaces.Scalar.dissipationStmt)
    (h_autocorr : Interfaces.Autocorr.autocorrelationStmt)
    (hv : viscousLawsStmt) (d : ℕ) (_hd : 2 ≤ d) :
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
              (1 / 2 : ℝ) * ‖theta0‖ ^ 2 ≤ (∫ j, limitLoss j ∂muA) := by
  have h_energy := h_dissipation.1
  have h_limit := h_dissipation.2
  have h_semigroups := h_invariance.2
  have h_scalar := scalar_of_energy h_energy h_semigroups
  obtain ⟨a, ha⟩ := half_energy h_gauss h_autocorr h_scalar
    h_energy h_semigroups d _hd
  refine ⟨a, ?_⟩
  intro cstar hcstar
  obtain ⟨gH, hH⟩ := ha cstar hcstar
  obtain ⟨gR, hcontr⟩ := positive_loss h_rigidity h_scalar h_energy h_limit
    h_semigroups d _hd cstar hcstar
  refine ⟨⟨min gH.1 gR.1, lt_min gH.2.1 gR.2.1, (min_le_left _ _).trans gH.2.2⟩, ?_⟩
  intro gamma hgamma P hP hg viscous hV A hAreg L hL H
  have he : viscous = Viscous.livePathLawFor _hd hg := by
    funext j ν
    exact Chain.identify _hd hg j ν hv (hV j ν)
  subst viscous
  refine ⟨?_, ?_, ?_⟩
  · intro flow rev hr nu f
    obtain ⟨hExists, hOrbit⟩ := (h_scalar d _hd gamma hg).1 flow rev hr f nu
    refine ⟨hExists, fun theta grad htheta => ⟨hOrbit theta grad htheta, ?_⟩⟩
    exact fun T => dissipation_scalar_energy_cond h_energy _hd hg flow rev hr nu T htheta
  · obtain ⟨B, hBA, hsign, hm, hfull, hpos⟩ :=
      hcontr gamma ⟨hgamma.1, hgamma.2.trans (min_le_right _ _)⟩ P hP A hAreg L hL
    refine ⟨B, hBA, hsign, hm, hfull, ?_⟩
    intro j hj flow rev hsignFlow hr f hf T hT
    obtain ⟨S, hS, _⟩ := (h_semigroups d _hd gamma hg).2 P A hAreg L hL rev
    let thetaStar := fun t => S t f
    have hθ : IsL2PathOrbit (L rev) ⊤ f thetaStar := (hS f).1
    obtain ⟨hsq, hv, hloss⟩ :=
      (h_limit d _hd gamma hg P A hAreg L hL rev f T hT thetaStar hθ).2 f
        (Lp.stronglyMeasurable f).measurable Filter.EventuallyEq.rfl
    refine ⟨thetaStar, hθ, ?_, hsq, hv, hloss,
      hpos j hj flow rev hsignFlow hr f hf T hT thetaStar hθ⟩
    intro thetaNu gradNu hSν rightZero
    let flowReg : OmegaReg d gamma := ⟨flow.1, hAreg flow.2⟩
    let revReg : OmegaReg d gamma := ⟨rev.1, hAreg rev.2⟩
    have hOrbit (nu : {v : ℝ // 0 < v}) :=
      ((h_scalar d _hd gamma hg).1 flowReg revReg hr f nu).2
        (thetaNu nu) (gradNu nu) (hSν nu)
    have hconv := (h_limit d _hd gamma hg P A hAreg L hL rev f T hT thetaStar hθ).1 thetaNu hOrbit
    refine ⟨hconv, ?_⟩
    have hgap := (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub (hconv.norm.pow 2)
    exact hgap.congr fun nu =>
      (dissipation_scalar_energy_cond h_energy _hd hg flowReg revReg hr nu T (hSν nu)).symm
  · exact hH gamma ⟨hgamma.1, hgamma.2.trans (min_le_left _ _)⟩ P hP A hAreg L hL

end SpontaneousStochasticity.Deductions.Spreading
