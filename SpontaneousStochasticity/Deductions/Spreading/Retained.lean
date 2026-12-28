module

public import SpontaneousStochasticity.Deductions.Spreading.Rates
public import SpontaneousStochasticity.Interfaces.Autocorr
public import SpontaneousStochasticity.Statements.Defs.HalfEnergyTime
import SpontaneousStochasticity.DissipationTheorem.AnnealedBound
import SpontaneousStochasticity.SpreadingTheorem.Threshold
import SpontaneousStochasticity.Gauss.Asymptotics
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
import SpontaneousStochasticity.Model.OmegaReg.Properties
import SpontaneousStochasticity.Shell.Actions

/-! # The expected retained energies at the observation time -/

public section

namespace SpontaneousStochasticity.Deductions.Spreading

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MarkovProcess.Semigroup
  MeasureTheory Set
open Gauss PathResults SpreadingTheorem DissipationTheorem
open scoped ENNReal NNReal

/-- On the common smallness range the retained energy at the observation
time is at most a quarter of the initial energy, by Proposition 2.10
at the power order and the two-particle autocorrelation identity. -/
theorem retained_energy
    (h_gauss : gaussianApproximationStmt)
    (h_autocorr : Interfaces.Autocorr.autocorrelationStmt)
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
      ∀ mu : Measure (ShellSequence d),
        (mu = P.toMeasure ∨ mu = P.toMeasure.map ShellField.negateSequence) →
      let bound := fun {A : Set (ShellSequence d)} (L : A → Vec d → PathLaw d) =>
        ∀ S : A → StronglyContinuousContractionSemigroup H,
          (∀ j, Interfaces.Invariance.isWholeSpacePathSemigroup (L j) (S j)) →
          let muA := mu.comap (Subtype.val : A → ShellSequence d)
          let E := fun j : A => ‖S j T f‖ ^ 2
          Integrable E muA ∧ (∫ j, E j ∂muA) ≤ (1 / 4 : ℝ) * ‖f‖ ^ 2
      bound (fun j => viscous j nu) ∧ bound L := by
  obtain ⟨Cd, hCdpos, hCd⟩ := h_gauss d hd
  obtain ⟨a, ha⟩ := dissipation_chooseObservationRadius d hd Cd
  refine ⟨a, ?_⟩
  intro cstar hcstar
  obtain ⟨gG, U, hU, hG⟩ := hCd cstar hcstar
  obtain ⟨gA, hA⟩ := h_autocorr d hd cstar hcstar
  let C := 2 * U + 2
  obtain ⟨go, hgo, _, ho⟩ := order_threshold
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨gb, hgb, hball⟩ := spreading_power_small (C := C)
    (show 0 < (d : ℝ) / (4 * (d + 1)) by positivity) (show (0 : ℝ) < 1 / 16 by norm_num)
  let g := min gG.1 (min gA.1 (min go gb))
  have hgG : g ≤ gG.1 := min_le_left _ _
  have hgA : g ≤ gA.1 := (min_le_right _ _).trans (min_le_left _ _)
  have hgo' : g ≤ go := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgb' : g ≤ gb := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨g, lt_min gG.2.1 (lt_min gA.2.1 (lt_min hgo hgb)), hgG.trans gG.2.2⟩, ?_⟩
  intro gamma hgamma P hP hg viscous H A hAreg L hL ell hell nu hnu f hs T mu hmu bound
  have hp := ho gamma hg.1 (hgamma.2.trans hgo')
  have hp1 := (gaussianLogScale_ge_one gamma).trans hp
  have hsmall := hball gamma hg.1 (hgamma.2.trans hgb')
  let a' : {r : ℝ // 0 < r} := ⟨a.1, lt_of_lt_of_le (by norm_num) a.2⟩
  let ell' : {r : ℝ // 0 < r} := ⟨ell, hell⟩
  obtain ⟨hT, hR⟩ := dissipation_observationScale hg hcstar a' ell'
  obtain ⟨m, hm, hnum⟩ := dissipation_observationViscosity hg hcstar a' ell' a.2 nu hnu
  let p := sharpOrder gamma
  obtain ⟨hpos, hlim⟩ :=
    hG gamma ⟨hgamma.1, hgamma.2.trans hgG⟩ P hP T hT m hm p hp1
  obtain ⟨F, hFreg, hFmeas, hFprob, hFbound⟩ := hpos nu hnum
  obtain ⟨G, hGA, hGmeas, hGprob, hGbound⟩ := hlim A hAreg L hL
  let b := Cd * (2 / a.1) ^ d + C * gamma ^ ((d : ℝ) / (4 * (d + 1)))
  let ε := Real.exp (-p)
  have hεγ : ε ≤ gamma :=
    (Real.exp_le_exp.mpr (neg_le_neg hp)).trans (log_failure hg.1)
  have hε : ε < 1 := hεγ.trans_lt (hg.2.trans_lt (by norm_num))
  have hquarter : b + ε ≤ (1 / 4 : ℝ) := by
    dsimp only [b]
    linarith only [ha, hsmall, hεγ, hg.2]
  have hb : 0 ≤ b := by
    exact add_nonneg (mul_nonneg hCdpos.le (pow_nonneg (div_nonneg (by norm_num) a'.2.le) _))
      (mul_nonneg (by dsimp [C]; positivity) (Real.rpow_nonneg hg.1.le _))
  have hmass {μ : ProbabilityMeasure (Vec d)}
      (h : gaussianBounds Cd U (gaussianError gamma p) μ) (y : Vec d) :
      μ.toMeasure.real {z | euclideanDist z y ≤ 2 / a.1} ≤ b := by
    have H := (sharp_bounds hg.1 hU hp h).2 (2 / a.1) (div_pos (by norm_num) a'.2) y
    rw [← Real.rpow_mul hg.1.le,
      show (1 / 4 : ℝ) * (d / ((d : ℝ) + 1)) = d / (4 * ((d : ℝ) + 1)) by rw [← div_div]; ring] at H
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq (ENNReal.toReal_ofReal hb)
  have hmuP : mu = P.toMeasure := by
    rcases hmu with he | he
    · exact he
    · exact he.trans (SpontaneousStochasticity.Shell.measurePreserving_negate hP).map_eq
  subst mu
  obtain ⟨hRegmeas, hRegfull, _⟩ := Model.omegaReg_properties P hP
  obtain ⟨hAcν, hAcL⟩ := hA gamma ⟨hgamma.1, hgamma.2.trans hgA⟩ P hP f T hT P.toMeasure (Or.inl rfl)
  constructor
  · intro S hS
    obtain ⟨hInt, hPair, heq⟩ := hAcν nu S hS
    refine ⟨hInt, heq.le.trans ?_⟩
    refine (dissipation_annealed_retained_of_ball P hRegmeas hRegfull hFmeas hFreg
      hε hFprob hg hcstar a' ell' (fun j => viscous j nu) f hs T hT hR ?_ hPair).trans
      (mul_le_mul_of_nonneg_right hquarter (sq_nonneg _))
    exact fun j hj y => hmass (hFbound j.1 hj) y
  · intro S hS
    obtain ⟨hInt, hPair, heq⟩ := hAcL A hAreg L hL S hS
    refine ⟨hInt, heq.le.trans ?_⟩
    refine (dissipation_annealed_retained_of_ball P hL.2.1 hL.2.2.1 hGmeas hGA
      hε hGprob hg hcstar a' ell' L f hs T hT hR ?_ hPair).trans
      (mul_le_mul_of_nonneg_right hquarter (sq_nonneg _))
    exact fun j hj y => hmass (hGbound j.1 hj) y

end SpontaneousStochasticity.Deductions.Spreading
