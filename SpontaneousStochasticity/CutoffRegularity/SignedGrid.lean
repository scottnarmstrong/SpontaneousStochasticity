module

public import SpontaneousStochasticity.CutoffRegularity.TranslatedData
public import SpontaneousStochasticity.CutoffRegularity.SignedEvent
import SpontaneousStochasticity.CutoffRegularity.FiniteGrid
import SpontaneousStochasticity.CutoffRegularity.EquationData

/-! # The translated grid estimate at the common literal depth

The event is chosen before the cutoff, the loading, the trace and the
solution. The grid estimate applies to the actual signed finite stream.
-/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity
open SpontaneousStochasticity.Classical SpontaneousStochasticity.Holdercut
open SpontaneousStochasticity.Gridholder Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Both shifted depths pay for the minimum window length in Steps 6 and 7. -/
theorem literalCutoffDepth_window_length (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (kC : ℕ) (hkC : 11 ≤ kC) (m n : ℤ)
    (y : Vec d) (j : ShellSequence d) (hj : j ∈ literalCutoffDepthEvent hP nu C1 alpha m y)
    (hn : n ≤ m - (literalCutoffDepth hP nu C1 alpha kC m y j : ℤ)) :
    (14 : ℤ) ≤ m - n := by
  have hd := literal_signed_minimalScaleX_le_cutoffDepth hP nu C1 alpha kC m y j hj true
  have hN : literalCutoffDepth hP nu C1 alpha kC m y j ≤ (m - n).toNat := by omega
  exact fourteen_le_window _ hkC _ (hd.trans (Nat.cast_le.mpr hN))

/-- The probability-one grid estimate of Proposition 3.11, Step 2. The same depth works for both
signs and every finite cutoff. The order of constants permits the later tolerance to be chosen above
the numerical floor. -/
theorem literalCutoff_grid (d : ℕ) [NeZero d] :
    ∃ (C1Floor K : ℝ) (kFloor : ℕ), 2 ≤ C1Floor ∧ 1 ≤ K ∧ 11 ≤ kFloor ∧
      ∀ (C1 : ℝ), C1Floor ≤ C1 → ∀ (cstar Crg : ℝ), 0 < cstar → 0 < Crg →
        ∃ gamma0 : ℝ, 0 < gamma0 ∧
          ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
            (hP : ShellLaw d gamma cstar P), gamma ≤ gamma0 →
            ∀ (nu : {v : ℝ // 0 < v}) (alpha : ℝ), 0 < alpha →
              alpha ≤ 1 - Crg * Real.sqrt gamma → ∀ (kC : ℕ), kFloor ≤ kC →
              ∀ (m : ℤ) (y : Vec d),
                P.toMeasure (literalCutoffDepthEvent hP nu C1 alpha m y) = 1 →
                ∀ᵐ j ∂P.toMeasure,
                  ∃ hj : j ∈ OmegaReg d gamma,
                    ∀ sign : Bool, ∀ L : ℤ, m ≤ L →
                      HoldercutGridBound m y nu (effectiveDiffusivity P hP m nu) alpha
                        (literalCutoffDepth hP nu C1 alpha kC m y j) K
                        (fun x => (if sign then (1 : ℝ) else -1) •
                          Cutoff.cutoff L (Gauge.cutoffSampleOfOmegaReg
                            (CoarseObservables.cutoffABKModel P hP nu).shellPrefix.gamma_pos
                            ⟨j, hj⟩) x) := by
  obtain ⟨F, K0, kFloor, hF, hK0, hkFloor, hG⟩ := finiteCutoff_grid_of_literalWindows d
  let D := Real.sqrt (Real.sqrt d)
  let K := K0 * max 1 D
  refine ⟨F, K, kFloor, hF, ?_, hkFloor, ?_⟩
  · exact (mul_le_mul hK0 (le_max_left _ _) zero_le_one (zero_le_one.trans hK0)).trans_eq' (one_mul _)
  intro C1 hC1 cstar Crg hcs hCrg
  obtain ⟨gamma0, hγ0, hG⟩ := hG C1 hC1 cstar Crg hcs hCrg
  refine ⟨gamma0, hγ0, ?_⟩
  intro gamma P hP hγ nu alpha hα hα1 kC hkC m y hE
  let M := CoarseObservables.cutoffABKModel P hP nu
  have hγM : M.gamma ≤ gamma0 := hγ
  have hαM : alpha ≤ 1 - Crg * Real.sqrt M.gamma := hα1
  have hGc := hG M (CoarseObservables.cutoffABKModel_cstar P hP nu)
    hγM alpha hα hαM m
  filter_upwards [ae_literalCutoffDepth_signed hP nu C1 alpha m y hE hGc] with j hj
  obtain ⟨hj, hpoint⟩ := hj
  have hjreg := cutoff_mem_omegaReg_of_signed_translate
    (literal_signed_translate_mem_omegaReg hP nu C1 alpha m y j hj true)
  refine ⟨hjreg, ?_⟩
  intro sign L hL g hg h u hsmooth ht hsol n hn z hz hzQ hregion k hnk hkm
  let ω := Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos ⟨j, hjreg⟩
  let ω' := if sign then Cutoff.translateCutoffSample y ω
    else Cutoff.negateCutoffSample (Cutoff.translateCutoffSample y ω)
  have he : Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos
      ⟨if sign then ShellField.translateSequence y j
        else ShellField.negateSequence (ShellField.translateSequence y j),
        literal_signed_translate_mem_omegaReg hP nu C1 alpha m y j hj sign⟩ = ω' := by
    cases sign <;> exact Subtype.ext rfl
  have hwin := literalCutoffDepth_windows hP nu C1 alpha kC (hkFloor.trans hkC) m n y j hj hn sign
  change LiteralScaleWindows M (stepOneDelta C1 alpha) n m _ at hwin
  rw [he] at hwin
  have hlen := literalCutoffDepth_window_length hP nu C1 alpha kC (hkFloor.trans hkC) m n y j hj hn
  let U := cutoffOriginPullback y m u
  let H := cutoffOriginPullback y m h
  let G := fun x => g (x + y)
  have hgO : holdercutDataSeminorm (openCubeSet (originCube d m)) G < ∞ :=
    (cutoff_dataSeminorm_pullback y m g).trans_lt hg
  have hsolO : IsDirichletSolutionOn (Cutoff.coefficientCutoff M.nu L ω').toCoeffField
      (originCube d m) U H G :=
    (cutoff_dirichlet_origin_iff nu L m y ω sign 0 (by simp [matTranspose]) u h g ht).mp
      (by simpa only [sub_zero] using hsol)
  obtain ⟨V, B, Kb, hval, _, hzero, _, hweak, hbh, _, _⟩ :=
    cutoff_smooth_dirichlet_representatives (cutoff_smooth_pullback hsmooth) hsolO
  have hzero' : h.toFun = 0 → B = 0 := by
    intro hz
    refine (hzero (funext fun x => ?_)).1
    rw [cutoffOriginPullback_toFun, hz]
    rfl
  obtain ⟨v, rfl⟩ := (gridholder_mem_lattice_iff_exists_index y z n).mp hz
  let z0 := triadicLatticePoint n v
  have hv : v ∈ latticeCubeSet d n m :=
    (cutoff_add_mem_openCube_iff y z0 m).1 (by simpa only [add_comm z0 y] using hzQ)
  have hv' : z0 ∈ openCubeSet (originCube d (m - 1)) ∨ B = 0 :=
    hregion.imp (fun hi => (cutoff_add_mem_openCube_iff y z0 (m - 1)).1
      (by simpa only [add_comm z0 y] using hi)) hzero'
  have hp := hpoint sign
  dsimp only at hp
  rw [he] at hp
  have hbound := hp n hlen hwin L hL V B G _ Kb
    (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg) hweak
    (cutoff_halfHolder_of_euclidean hgO) hbh v hv hv' k hnk hkm
  rw [hval] at hbound
  have hum : U.toFun = fun x => u.toFun (x + y) := funext (cutoffOriginPullback_toFun y m u)
  rw [hum, ← gridholder_oscillation_translate_stepThreeWindow,
    ← gridholder_oscillation_translate_stepThreeWindow, cutoff_dataSeminorm_pullback] at hbound
  rw [CoarseObservables.effectiveDiffusivity_eq_sigmaBar]
  let R := Real.rpow 3 ((1 - alpha) * ((m : ℝ) - n) / 2)
  let A := (3 : ℝ) ^ (-m) * normalizedCubeOscillation
    (truncatedOpenCube y (y + z0) (3 ^ m) (3 ^ m)) u.toFun
  let Fg := (Annealed.sigmaBar M m : ℝ)⁻¹ * Real.rpow 3 ((m : ℝ) / 2) *
    (holdercutDataSeminorm (openCube y (3 ^ m)) g).toReal
  have hA : 0 ≤ A := mul_nonneg (zpow_nonneg (by norm_num) _) (by
    unfold normalizedCubeOscillation
    exact normalizedL2On_nonneg _ _)
  have hFg : 0 ≤ Fg := mul_nonneg (mul_nonneg (inv_nonneg.mpr (Annealed.sigmaBar M m).2.le)
    (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg
  have hs : A + D * Fg ≤ max 1 D * (A + Fg) := bracket_pull_weight hA hFg
  have hh : K0 * R * (A + D * Fg) ≤ K * R * (A + Fg) := by
    calc
      _ ≤ K0 * R * (max 1 D * (A + Fg)) :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (zero_le_one.trans hK0)
          (Real.rpow_nonneg (by norm_num) _))
      _ = _ := by dsimp only [K]; ring
  have hrw : (Annealed.sigmaBar M m : ℝ)⁻¹ * Real.rpow 3 ((m : ℝ) / 2) *
      (D * (holdercutDataSeminorm (openCube y (3 ^ m)) g).toReal) = D * Fg := by
    dsimp only [Fg]
    ring
  rw [hrw] at hbound
  exact hbound.trans hh

end SpontaneousStochasticity.CutoffRegularity
