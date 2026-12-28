module

public import SpontaneousStochasticity.CutoffRegularity.LiteralTests
public import Algsuperdiff.Section4.Provider.Regularity.RootAssemblyParameters
public import Algsuperdiff.Section4.Provider.Regularity.RootClauseBFinalRegime
import Algsuperdiff.Section4.Provider.Regularity.RootClauseBFloorRecut
import Algsuperdiff.Section4.Provider.Holder.OscillationFamily
import Algsuperdiff.Section4.Provider.Regularity.RootClauseABoundaryShellEndpoint
import Algsuperdiff.Section4.Provider.Regularity.RootClauseBFinalAssembly

/-! # The regularity step on windows that pass the literal tests

The interior estimate comes from the proof of the interior step. For zero
boundary values the boundary estimate has no boundary-data term.
-/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Homogenization MeasureTheory
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity Algsuperdiff.Section4.Provider.Holder
open Algsuperdiff.Section4.Provider.ExcessDecay

variable {d : ℕ}

private theorem finiteGrid_regime_le {M : ABKModel d} {C Cmax : ℝ} (hC : 0 < C)
    (hmax : C ≤ Cmax) (h : M.gamma ≤ Cmax⁻¹ * Disorder.cstar M ^ (10 : ℕ)) :
    M.gamma ≤ C⁻¹ * Disorder.cstar M ^ (10 : ℕ) :=
  h.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hC hmax)
    (pow_nonneg ((Disorder.cstar_characterization M).1).le _))

private theorem finiteGrid_dataG_le {M : ABKModel d} {Cdel Kg : ℝ}
    (hgamma : M.gamma < 1 / 2) (hquarter : M.gamma ≤ 1 / 4)
    (hC : 0 ≤ Cdel) (hKg : 0 ≤ Kg) (m : ℤ) :
    edFinalDataG M Cdel (Kg * stepFourGagliardoConst d stepOneS) m + 0 ≤
      (rootClauseBOscWUniform Cdel * stepFourGagliardoConst d stepOneS) *
        ((Annealed.sigmaBar M m : ℝ)⁻¹ * Real.rpow 3 ((m : ℝ) / 2) * Kg) := by
  rw [edFinalDataG_eq_dataOsc_scaled, add_zero, edFinalDataOscG, ← mul_assoc
    ((Annealed.sigmaBar M m : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · exact mul_le_mul_of_nonneg_right (edFinalDataOscW_le_uniform hgamma hquarter hC)
      (stepFourGagliardoConst_nonneg _ _)
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Annealed.sigmaBar M m).2.le)
      (Real.rpow_nonneg (by norm_num) _)) hKg

private theorem finiteGrid_merge_data {C D R A B X : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : X ≤ C * R * A + C * R * (D * B)) :
    X ≤ (C * max 1 D) * R * (A + B) := by
  calc
    X ≤ C * R * (A + D * B) := hX.trans_eq (by ring)
    _ ≤ C * R * (max 1 D * (A + B)) :=
      mul_le_mul_of_nonneg_left (bracket_pull_weight hA hB) (mul_nonneg hC hR)
    _ = _ := by ring

/-- Step 6 at the origin, at any common tolerance above the numerical floors.
The constants and floors precede the model and the admissible exponent. -/
theorem finiteCutoff_grid_of_literalWindows (d : ℕ) [NeZero d] :
    ∃ (C1Floor K : ℝ) (kC : ℕ), 2 ≤ C1Floor ∧ 1 ≤ K ∧ 11 ≤ kC ∧
      ∀ (C1 : ℝ), C1Floor ≤ C1 → ∀ (cstar Crg : ℝ), 0 < cstar → 0 < Crg →
        ∃ gamma0 : ℝ, 0 < gamma0 ∧
          ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ gamma0 →
            ∀ alpha : ℝ, 0 < alpha → alpha ≤ 1 - Crg * Real.sqrt M.gamma → ∀ m : ℤ,
              ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure,
                ∀ n : ℤ, (14 : ℤ) ≤ m - n →
                  LiteralScaleWindows M (stepOneDelta C1 alpha) n m ω →
                  ∀ L : ℤ, m ≤ L →
                    ∀ (u h : H1Function (openCubeSet (originCube d m)))
                      (g : Vec d → Vec d) (Kg Kh : ℝ), 0 ≤ Kg →
                      IsDirichletSolutionOn (Cutoff.coefficientCutoff M.nu L ω).toCoeffField
                        (originCube d m) u h g →
                      HolderSeminormBoundOn (openCubeSet (originCube d m)) (1 / 2) Kg g →
                      HolderSeminormBoundOn (openCubeSet (originCube d m)) (1 / 2) Kh h.grad →
                      ∀ v : Fin d → ℤ, v ∈ latticeCubeSet d n m →
                        (triadicLatticePoint n v ∈ openCubeSet (originCube d (m - 1)) ∨ h = 0) →
                        ∀ k : ℤ, n ≤ k → k ≤ m →
                          let osc j := (3 : ℝ) ^ (-j) *
                            normalizedL2On (stepThreeWindow (triadicLatticePoint n v) m j)
                              (fun x => u.toFun x - volumeAverage
                                (stepThreeWindow (triadicLatticePoint n v) m j) u.toFun)
                          osc k ≤ K * Real.rpow 3 ((1 - alpha) * ((m : ℝ) - n) / 2) *
                            (osc m + (Annealed.sigmaBar M m : ℝ)⁻¹ *
                              Real.rpow 3 ((m : ℝ) / 2) * Kg) := by
  obtain ⟨C, Cann, Cit, Ci, Cdel, ki, hC, hCann, hCi, hCdel, hki, hi⟩ :=
    exists_rootClauseBOsc_floor d (NeZero.ne d)
  obtain ⟨CbStep, Ccap, Cannb, Cb, Cfl, Cbt, CbOsc, kb, hCbStep, hCcap, hCannb, _,
    hCfl, hCbOsc, hkb, hb⟩ := exists_rootClauseBOsc_boundary_floor d (NeZero.ne d)
  obtain ⟨Cind, hCind, _, hind⟩ :=
    Algsuperdiff.Section4.Provider.GoodEvents.exists_allScalesInductionState_ge d 0
  let floor (f it : ℝ) (k : ℕ) :=
    max (4 * it * ((k : ℝ) + 1) / Real.log 3) (stepOneC1Delta0 f 1 k)
  let fi := max 1 (rootClauseBFundCedos d C Cann ki)
  let F := max (max 2 (2 * (d : ℝ) + 2)) (max (floor fi Cit ki) (floor Cfl Cbt (kb + 1)))
  let Di := rootClauseBOscWUniform Cdel * stepFourGagliardoConst d stepOneS
  let Db := oscillationDataConst d Cb CbStep kb
  let Ki := Ci * max 1 Di
  let Kb := CbOsc * max 1 Db
  let K := max 1 (max Ki Kb)
  refine ⟨F, K, max ki (kb + 1), (le_max_left _ _).trans (le_max_left _ _),
    le_max_left _ _, hki.trans (le_max_left _ _), ?_⟩
  intro C1 hF cstar Crg hcs hCrg
  have hbase := (le_max_left _ _ : max 2 (2 * (d : ℝ) + 2) ≤ F).trans hF
  have hC1two := (le_max_left _ _ : (2 : ℝ) ≤ max 2 (2 * (d : ℝ) + 2)).trans hbase
  have hfi : floor fi Cit ki ≤ C1 := (le_max_left _ _).trans ((le_max_right _ _).trans hF)
  have hfb : floor Cfl Cbt (kb + 1) ≤ C1 := (le_max_right _ _).trans ((le_max_right _ _).trans hF)
  obtain ⟨edosI, hedosI, heqI⟩ := exists_cedos_stepOneC1_eq d Cit ki (le_max_left _ _) hbase
    ((le_max_left _ _).trans hfi) ((le_max_right _ _).trans hfi)
  obtain ⟨edosB, hedosB, heqB⟩ := exists_cedos_stepOneC1_eq d Cbt (kb + 1) hCfl hbase
    ((le_max_left _ _).trans hfb) ((le_max_right _ _).trans hfb)
  let Cmax := max C (max CbStep Ccap)
  let Amax := max Cann Cannb
  obtain ⟨gamma0, hγ0, hreg⟩ := exists_rootClauseBGammaFacts d
    (C := Cmax) (Cann := Amax) (Cind := Cind) (C1 := C1) (Crg := Crg)
    hcs (hC.trans_le (le_max_left _ _)) (hCann.trans_le (le_max_left _ _))
    (by linarith only [hCind]) (by linarith only [hC1two]) hCrg
  refine ⟨gamma0, hγ0, ?_⟩
  intro M hM hγ alpha hα hαCrg m
  have hfact := hreg M hM hγ
  have hsmall := hfact.smallEp alpha hα hαCrg
  have hα1 : alpha < 1 := by
    have := mul_pos hCrg (Real.sqrt_pos.mpr M.shellPrefix.gamma_pos)
    linarith only [this, hαCrg]
  have hδ := stepOneDelta_mem hC1two hα hα1
  obtain ⟨Ecap, _, _, hstate⟩ := hind M hfact.regimeInd
  have hiM := hi edosI ((le_max_right _ _).trans hedosI) M m Ecap (hstate m) hfact.ltHalf
    (finiteGrid_regime_le hC (le_max_left _ _) hfact.regimeC)
    (finiteGrid_regime_le hCann (le_max_left _ _) hfact.regimeAnn) hfact.le256
  have hfree : M.gamma * |Real.log M.gamma| ^ (2 : ℕ) ≤
      Real.rpow (stepOneS / 8) (3 / 2 : ℝ) * Disorder.cstar M ^ (2 : ℕ) *
        (C⁻¹ * stepOneS ^ (4 : ℕ)) := by
    refine hfact.smallFree.trans ?_
    have hpos : 0 ≤ stepOneS := stepOneS_pos.le
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ hC (le_max_left _ _)) (pow_nonneg hpos _))
      (mul_nonneg (Real.rpow_nonneg (div_nonneg hpos (by norm_num)) _) (sq_nonneg _))
  have hiω := hiM hfree alpha hα hα1 (by rwa [heqI]) m le_rfl
  have hbω := hb edosB hedosB M m Ecap (hstate m) hfact.ltHalf
    (finiteGrid_regime_le hCbStep ((le_max_left _ _).trans (le_max_right _ _)) hfact.regimeC)
    (finiteGrid_regime_le hCcap ((le_max_right _ _).trans (le_max_right _ _)) hfact.regimeC)
    (finiteGrid_regime_le hCannb (le_max_right _ _) hfact.regimeAnn) hfact.le256
    alpha hα hα1 (by rwa [heqB]) m le_rfl
  rw [heqI] at hiω
  rw [heqB] at hbω
  filter_upwards [hiω, hbω, literalScaleWindows_ae_eq M (stepOneDelta C1 alpha)]
    with ω hiω hbω he n hn hwin L hL u h g Kg Kh hKg hsol hg hh v hv hz k hnk hkm
  let z := triadicLatticePoint n v
  let R := Real.rpow 3 ((1 - alpha) * ((m : ℝ) - n) / 2)
  let B := (Annealed.sigmaBar M m : ℝ)⁻¹ * Real.rpow 3 ((m : ℝ) / 2) * Kg
  let osc j := (3 : ℝ) ^ (-j) * normalizedL2On (stepThreeWindow z m j)
    (fun x => u.toFun x - volumeAverage (stepThreeWindow z m j) u.toFun)
  change osc k ≤ K * R * (osc m + B)
  have hR : 0 ≤ R := Real.rpow_nonneg (by norm_num) _
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (inv_nonneg.mpr (Annealed.sigmaBar M m).2.le)
    (Real.rpow_nonneg (by norm_num) _)) hKg
  have hA : 0 ≤ osc m :=
    mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)
  have hpow : Real.rpow 3 (1 / 2 * stepSixExponent alpha n m) = R := by
    congr 1
    unfold stepSixExponent
    ring
  have hpay := rootWindowPayload_of_goodScaleWindows hδ hn (he n m ▸ hwin)
  have merge {Cosc D : ℝ} (hCosc : 0 ≤ Cosc) (hK : Cosc * max 1 D ≤ K)
      (h0 : osc k ≤ Cosc * R * osc m + Cosc * R * (D * B)) :
      osc k ≤ K * R * (osc m + B) :=
    (finiteGrid_merge_data hCosc hR hA hB h0).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hR) (add_nonneg hA hB))
  rcases hz with hz | rfl
  · have hh0 := holderHalf_const_nonneg hh
    have h0 := hiω L n v hL hn hv hz hpay u h g Kg Kh hKg hh0 hsol hg hh k m hnk hkm le_rfl
    rw [hpow] at h0
    exact merge hCi ((le_max_left _ _).trans (le_max_right _ _))
      (h0.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (finiteGrid_dataG_le hfact.ltHalf hfact.leQuarter hCdel hKg m) (mul_nonneg hCi hR))))
  · have h0 := hbω L n v hL hn hv hpay u 0 g Kg 0 hKg le_rfl hsol hg
      (holderSeminormBoundOn_zeroH1_grad (1 / 2)) (norm_zeroH1_grad_le m)
      hasGradientOn_zeroH1 k m hnk hkm le_rfl
    rw [hpow, edBoundaryDataHPrinted_zero, add_zero] at h0
    exact merge hCbOsc ((le_max_right _ _).trans (le_max_right _ _))
      (h0.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (edFinalDataG_le_oscillationDataConst d hfact.ltHalf hfact.leQuarter
          Cb hCbStep.le hKg kb m) (mul_nonneg hCbOsc hR))))

end SpontaneousStochasticity.CutoffRegularity
