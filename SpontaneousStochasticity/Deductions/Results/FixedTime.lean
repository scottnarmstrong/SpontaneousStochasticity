module

public import SpontaneousStochasticity.Deductions.Results.Autocorrelation
public import SpontaneousStochasticity.Deductions.Results.Thresholds
public import SpontaneousStochasticity.Deductions.Results.TailUpper
public import SpontaneousStochasticity.Deductions.Results.TailLower
public import SpontaneousStochasticity.Deductions.Results.Stationary
public import SpontaneousStochasticity.Deductions.Intervals.Main
public import SpontaneousStochasticity.Deductions.Scaling.Main
public import SpontaneousStochasticity.Deductions.Chain.Main
public import SpontaneousStochasticity.Deductions.Signal.Main
public import SpontaneousStochasticity.Deductions.Deviation.Main
public import SpontaneousStochasticity.Deductions.Spreading.Main
public import SpontaneousStochasticity.Deductions.Marginals.Main
public import SpontaneousStochasticity.PathResults.Assembly.FixedTime
public import SpontaneousStochasticity.TranslationSpectral.ShellConsequences
public import SpontaneousStochasticity.Deductions.Averaging.Main
public import SpontaneousStochasticity.PathResults.HeatImages.Main
public import SpontaneousStochasticity.PathResults.GreenOperator.Main
public import SpontaneousStochasticity.PathResults.Pointwise.Main
public import SpontaneousStochasticity.PathResults.Pairing.Main
public import SpontaneousStochasticity.PathResults.Prescribed.Main
public import SpontaneousStochasticity.PathResults.GreenVariation.Main
public import SpontaneousStochasticity.PathResults.LocalizedResponse.Main

/-! # Fixed-time estimates -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open PathResults Homogenization MeasureTheory MarkovProcess
open scoped ENNReal NNReal

/-- Lemma 9.1: Dirichlet heat kernel. -/
theorem dirichletHeat : dirichletHeatStmt := HeatImages.dirichletHeat

/-- Lemma 9.1: pointwise comparison with heat. -/
theorem pointwiseHeat : pointwiseComparisonStmt := Pointwise.pointwiseComparison greenOperator dirichletHeat

/-- Lemma 9.1: comparison of killed semigroups. -/
theorem heatComparison : semigroupComparisonStmt := PathResults.Pairing.semigroupComparison greenOperator dirichletHeat pointwiseHeat

/-- Lemma 9.5: crossing at a prescribed time. -/
theorem prescribedCrossing : prescribedStepStmt := Prescribed.prescribedStep greenOperator dirichletHeat pointwiseHeat

/-- Lemma 9.6: probability of a prefix of comparison events. -/
theorem prefixProbability : prefixStmt := Chain.«prefix»

/-- Proposition 2.11: lower tails by deterministic-time steps. -/
theorem tailsIv : Interfaces.Chain.tailsIvStmt := Chain.tailsIv prescribedCrossing viscousLaws

/-- Theorem 1.3 follows from the prescribed-time lower bound of Proposition 2.11
and the upper estimates of Lemma 9.4. -/
theorem tails : Interfaces.Tailroot.tailsStmt := by
  intro d hd cstar hcstar
  obtain ⟨gU, c, CU, hc, hCU, hUpper⟩ := tailsUpper d hd cstar hcstar
  obtain ⟨gL, CL, _, hLower⟩ := tailsLower tailsIv d hd cstar hcstar
  let g : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32} :=
    ⟨min gU.1 gL.1, lt_min gU.2.1 gL.2.1, (min_le_left _ _).trans gU.2.2⟩
  let C := max CU CL
  refine ⟨g, c, C, hc, hCU.trans_le (le_max_left _ _), ?_⟩
  intro gamma hgamma P hP hg viscous hvis A hAr L hL q
  have hgU : 0 < gamma ∧ gamma ≤ gU.1 := ⟨hgamma.1, hgamma.2.trans (min_le_left _ _)⟩
  have hgL : 0 < gamma ∧ gamma ≤ gL.1 := ⟨hgamma.1, hgamma.2.trans (min_le_right _ _)⟩
  have hsel : Interfaces.Event.selectedOnEvent hd hg hAr L :=
    fun j => LimitSelection.isSelectedPathLaw_of_isInviscidLimitFamily hd hg hvis hL j
  have hMeas := Event.selected_measurable viscousLaws hd hg hAr L hsel
  obtain ⟨hUp, Bq, hBA, _, hBmeas, hBfull, hQuenched⟩ :=
    hUpper gamma hgU P hP viscous hvis A hAr L hL hMeas
  refine ⟨hMeas, ⟨?_, ⟨Bq, hBA, hBmeas, hBfull, hQuenched⟩⟩⟩
  intro t ht e he r hr probability
  have hLo := hLower gamma hgL P hP viscous hvis A hAr L hL hMeas t ht e he r hr
  have hq : 0 ≤ r ^ q := Real.rpow_nonneg (zero_le_one.trans hr) _
  constructor
  · refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans hLo
    exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _)) hq
  · exact (hUp t ht e he r hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))

/-- Proposition 2.10: normalized Gaussian approximation. -/
theorem unitGaussian : unitGaussianStmt :=
  Intervals.unitGaussian diffusiveScales pointwiseHeat dirichletHeat viscousLaws

/-- Proposition 2.10: approximation at all scales and in the limit. -/
theorem gaussianApproximation : gaussianApproximationStmt :=
  Scaling.gaussianApproximation unitGaussian @viscousPathLaw_dilate @shellLaw

/-- Lemma 9.7: velocity moment and spectral lower bound. -/
theorem shellVelocity : shellVelocityStmt := PathResults.shellVelocity

/-- Proposition 2.12: the spectral signal. -/
theorem signalBound : signalStmt :=
  Signal.signal shellVelocity @TranslationSpectral.shellSpectralApply_convolution

/-- Lemma 9.8: Green operator response. -/
theorem greenChange : greenVariationStmt := GreenVariation.greenVariation greenInCubes greenOperator

/-- Lemma 9.8: localized response. -/
theorem localizedResponse : localizedResponseStmt :=
  LocalizedResponse.localizedResponse greenOperator dirichletHeat heatComparison
    diffusiveScales greenChange

/-- Lemma 9.8: free response after averaging. -/
theorem flipResponse : flipResponseStmt := Averaging.flipResponse dirichletHeat localizedResponse

/-- Proposition 2.12: deviation from every Gaussian law. -/
theorem deviation : deviationStmt :=
  Deviation.deviation signalBound flipResponse gaussianApproximation
    @viscousPathLaw_translate @viscousPathLaw_dilate

/-- Theorem 1.2: spreading at a fixed time. -/
theorem spreading : Sharp.spreadingAtFixedTimeStmt :=
  Spreading.spreadingAtFixedTime gaussianApproximation deviation viscousLaws

/-- The selected one-time laws are non-Gaussian. -/
theorem nonGaussian : nonGaussianStmt := Marginals.nonGaussian tails polarEvent

end SpontaneousStochasticity.Deductions.Results
