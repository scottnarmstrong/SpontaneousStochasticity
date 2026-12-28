module

public import SpontaneousStochasticity.Deductions.Results.Exits
public import SpontaneousStochasticity.Deductions.Thresholds.Main
public import SpontaneousStochasticity.TailsTheorem.Carrier
public import SpontaneousStochasticity.Chain.Annealed
public import SpontaneousStochasticity.Deductions.Event.Selection
public import SpontaneousStochasticity.LimitSelection.InviscidFamily

public import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.TailsTheorem.Carrier
import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Goodexit.ExitAtScale
import SpontaneousStochasticity.Goodexit.FiniteCube
import SpontaneousStochasticity.Goodexit.OneCube
import SpontaneousStochasticity.Goodexit.ExitProbability
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
import Mathlib.Topology.Algebra.Order.Field
import SpontaneousStochasticity.Event.SelectedProperties
import SpontaneousStochasticity.Event.Threshold
import SpontaneousStochasticity.Chain.Annealed

/-! # Annealed triadic dilation of the fixed-time marginal -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open Homogenization MarkovProcess MeasureTheory Set TailsTheorem
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal NNReal

private theorem tails_dilate_subtype_preserving {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {B : Set (ShellSequence d)} (hB : MeasurableSet B) (hfull : P.toMeasure B = 1)
    (m : ℤ) (hInv : Shell.dilate gamma m ⁻¹' B = B) :
    let dilate (j : B) : B := ⟨Shell.dilate gamma m j.1,
      show j.1 ∈ Shell.dilate gamma m ⁻¹' B from hInv.symm ▸ j.2⟩
    MeasurePreserving dilate (P.toMeasure.comap ((↑) : B → ShellSequence d))
      (P.toMeasure.comap ((↑) : B → ShellSequence d)) := by
  intro dilate
  have hd : Measurable (Shell.dilate (d := d) gamma m) := Shell.measurable_dilate gamma m
  have hm : Measurable dilate := (hd.comp measurable_subtype_coe).subtype_mk
  refine ⟨hm, (MeasurableEmbedding.subtype_coe hB).map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hm]
  change ((P.toMeasure.comap ((↑) : B → ShellSequence d)).map
    (Shell.dilate gamma m ∘ Subtype.val)) = _
  rw [← Measure.map_map hd measurable_subtype_coe, tails_full_subtype_map P hB hfull,
    (Shell.measurePreserving_dilate hP m).map_eq]

private theorem tails_dilate_subtype_embedding {d : ℕ} {gamma : ℝ}
    {B : Set (ShellSequence d)} (m : ℤ) (hInv : Shell.dilate gamma m ⁻¹' B = B) :
    let dilate (j : B) : B := ⟨Shell.dilate gamma m j.1,
      show j.1 ∈ Shell.dilate gamma m ⁻¹' B from hInv.symm ▸ j.2⟩
    MeasurableEmbedding dilate := by
  intro dilate
  let inv (j : B) : B := ⟨Shell.dilate gamma (-m) j.1, by
    have h : Shell.dilate gamma m (Shell.dilate gamma (-m) j.1) ∈ B := by
      simpa only [Shell.dilate_dilate, add_neg_cancel, Shell.dilate_zero] using j.2
    exact (Set.ext_iff.mp hInv (Shell.dilate gamma (-m) j.1)).mp h⟩
  have hleft (j : B) : inv (dilate j) = j := by
    apply Subtype.ext
    simp only [inv, dilate, Shell.dilate_dilate, neg_add_cancel, Shell.dilate_zero]
  have hright (j : B) : dilate (inv j) = j := by
    apply Subtype.ext
    simp only [inv, dilate, Shell.dilate_dilate, add_neg_cancel, Shell.dilate_zero]
  exact (show B ≃ᵐ B from
    { toEquiv := ⟨dilate, inv, hleft, hright⟩
      measurable_toFun := ((Shell.measurable_dilate gamma m).comp measurable_subtype_coe).subtype_mk
      measurable_invFun := ((Shell.measurable_dilate gamma (-m)).comp measurable_subtype_coe).subtype_mk
    }).measurableEmbedding

/-- Average the sample covariance on the dilation-invariant full carrier. -/
theorem tailsIi : Interfaces.Tailroot.tailsIiStmt := by
  intro d hd cstar hcstar
  obtain ⟨c, C, delta, Creg, C₀, ep, g₀, hc, hC, _, hcenter⟩ :=
    centeredExit d hd cstar hcstar
  obtain ⟨a, _, hevent⟩ := limitEvent d hd cstar hcstar c C hc hC
  refine ⟨g₀, ?_⟩
  intro gamma hgamma P hP hg viscous hvis A hAr L hL hMeas avg m t _ht
  let S := Interfaces.Event.centeredDyadicExitThreshold P hP delta Creg C₀ ep
  have hcenter' := hcenter gamma hgamma P hP
  choose D hD using fun m l => (hcenter' m l).2.2
  obtain ⟨hB, hfull, _, hInv, hsub, _⟩ :=
    hevent gamma hg P hP A hL.2.1 hL.2.2.1 delta Creg C₀ ep
      (fun m l => (hcenter' m l).1) (fun m l => (hcenter' m l).2.1) D hD
  let B := Interfaces.Event.omegaStar gamma a A S D
  have hBA : B ⊆ A := fun _ hj => (hsub hj).1
  let LB (j : B) := L (Set.inclusion hBA j)
  have hMeasB : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry LB) :=
    hMeas.comp (((measurable_inclusion hBA).comp measurable_fst).prodMk measurable_snd)
  have he := canonicalFamily_eq hd hg hvis
  subst viscous
  have hsel : Interfaces.Event.selectedOnEvent hd hg (hBA.trans hAr) LB :=
    fun j => LimitSelection.isSelectedPathLaw_of_isInviscidLimitFamily hd hg
      (fun j ν => ((viscousLaws.2 d hd gamma hg ν).2 j).1) hL (Set.inclusion hBA j)
  have hAvg : avg = annealedPathLaw P hB hfull LB hMeasB :=
    tails_annealed_restrict P hBA hL.2.1 hL.2.2.1 hB hfull hMeas hMeasB
  let s : ℝ := (3 : ℝ) ^ m
  have hs : s ≠ 0 := zpow_ne_zero _ (by norm_num)
  let clock := Real.toNNReal ((3 : ℝ) ^ ((2 - gamma) * (m : ℝ)))
  have hclock : clock * t = Real.toNNReal (Real.rpow 3 ((2 - gamma) * (m : ℝ)) * t) := by
    let a : ℝ := Real.rpow 3 ((2 - gamma) * (m : ℝ))
    change a.toNNReal * t = (a * (t : ℝ)).toNNReal
    have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
    rw [Real.toNNReal_mul ha, Real.toNNReal_coe]
  let f (w : ContinuousPath (Vec d)) := w (clock * t)
  let g (w : ContinuousPath (Vec d)) := s • w t
  have hf : Measurable f := (ContinuousPath.continuous_eval _).measurable
  have hg' : Measurable g := (continuous_const (y := s).smul (ContinuousPath.continuous_eval t)).measurable
  change avg.toMeasure.map (fun w => w (Real.toNNReal
    (Real.rpow 3 ((2 - gamma) * (m : ℝ)) * (t : ℝ)))) = avg.toMeasure.map g
  rw [← hclock]
  change avg.toMeasure.map f = avg.toMeasure.map g
  rw [hAvg]
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply hf hU, Measure.map_apply hg' hU,
    Chain.chain_annealed_apply P hB hfull hMeasB (hf hU),
    Chain.chain_annealed_apply P hB hfull hMeasB (hg' hU)]
  let dB (j : B) : B := ⟨Shell.dilate gamma m j.1,
    show j.1 ∈ Shell.dilate gamma m ⁻¹' B from (hInv m).symm ▸ j.2⟩
  have hpres := tails_dilate_subtype_preserving hP hB hfull m (hInv m)
  have hemb := tails_dilate_subtype_embedding m (hInv m)
  rw [← hpres.lintegral_comp_emb hemb (fun j : B => (LB j 0).toMeasure (g ⁻¹' U))]
  apply lintegral_congr
  intro j
  change (LB j 0).toMeasure (f ⁻¹' U) = (LB (dB j) 0).toMeasure (g ⁻¹' U)
  obtain ⟨hm, hcov⟩ := limitCovarianceB hd gamma a hg A S D
    (hBA.trans hAr) LB hsel j m 0
  rw [smul_zero] at hcov
  have hcov' : (LB j 0).toMeasure.map (Scale.affinePullbackPath 0 s clock) =
      (LB (dB j) 0).toMeasure := congrArg ProbabilityMeasure.toMeasure hcov
  rw [← hcov', Measure.map_apply (Scale.continuous_affinePullbackPath 0 s clock).measurable (hg' hU)]
  congr 1
  ext w
  change w (clock * t) ∈ U ↔ s • (s⁻¹ • (w (clock * t) - 0)) ∈ U
  rw [sub_zero, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- Lemma 9.4 and Proposition 7.10 and Lemma 7.11 with a common threshold. -/
theorem thresholds : thresholdsStmt :=
  Thresholds.thresholds cubeExits greenInCubes viscousLaws tailsIi

/-- Lemma 9.3 projected from the common threshold and diffuse estimates. -/
theorem diffusiveScales : PathResults.diffusiveCubesStmt := by
  intro d hd c hc
  obtain ⟨g, p, b, C, A, H, hb, hC, hA, hH, h⟩ :=
    commonThresholds d hd c hc
  refine ⟨g, p, A, H, b, C, hA, hH, hb, hC, ?_⟩
  intro γ hγ P hP
  obtain ⟨hx, hv, hdif⟩ := h γ hγ P hP
  exact ⟨hx, fun ν m z => (hv ν m z).2.2.2.1, hdif⟩

end SpontaneousStochasticity.Deductions.Results
