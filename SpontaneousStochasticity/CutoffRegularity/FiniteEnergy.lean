module

public import SpontaneousStochasticity.CutoffRegularity.LiteralTests
public import Algsuperdiff.Section4.Provider.Regularity.RootClauseBWellPlacedEndpoint

/-! # The finite-cutoff energy bound on tested windows

Combine the interior and boundary branches of ABK Step 7 at a common
tolerance, before any choice of random depth.
-/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity Homogenization MeasureTheory

private theorem finiteEnergy_commonTolerance (d : ℕ) [NeZero d] (cstar : ℝ) (hcs : 0 < cstar)
    (C1Floor : ℝ) :
    ∃ C1 Cest gamma0 : ℝ, 4 * (d + 1 : ℝ) ≤ C1 ∧ C1Floor ≤ C1 ∧ 0 ≤ Cest ∧ 0 < gamma0 ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ gamma0 →
        ∀ alpha : ℝ, 0 < alpha → alpha ≤ 1 - Real.sqrt M.gamma →
          RootDisplayClauseABoundaryC1Ae M C1 Cest alpha ∧
            RootDisplayClauseBAe M C1 Cest alpha := by
  obtain ⟨flA, itA, kA, hflA, _, hA⟩ :=
    exists_rootDisplayClauseABoundaryC1Ae_wellPlaced d (NeZero.ne d) cstar 1 hcs one_pos
  obtain ⟨flB, itB, estB, kB, hflB, hestB, _, hB⟩ :=
    clauseB_endpoint_as_clauseBAe_floor d (NeZero.ne d) cstar 1 hcs one_pos
  let floor (fl it : ℝ) (k : ℕ) :=
    max (4 * it * ((k : ℝ) + 1) / Real.log 3) (stepOneC1Delta0 fl 1 k)
  let C1 := max (max (4 * ((d : ℝ) + 1)) C1Floor)
    (max (floor flA itA kA) (floor flB itB kB))
  have hC1 : 4 * ((d : ℝ) + 1) ≤ C1 := (le_max_left _ _).trans (le_max_left _ _)
  have hfloor : C1Floor ≤ C1 := (le_max_right _ _).trans (le_max_left _ _)
  have hb : max 2 (2 * (d : ℝ) + 2) ≤ C1 := by
    have hd := Nat.cast_nonneg (α := ℝ) d
    exact max_le (by linarith only [hC1, hd]) (by linarith only [hC1, hd])
  have ha : floor flA itA kA ≤ C1 := (le_max_left _ _).trans (le_max_right _ _)
  have hc : floor flB itB kB ≤ C1 := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨edosA, hedosA, heqA⟩ := exists_cedos_stepOneC1_eq d itA kA hflA hb
    ((le_max_left _ _).trans ha) ((le_max_right _ _).trans ha)
  obtain ⟨edosB, hedosB, heqB⟩ := exists_cedos_stepOneC1_eq d itB kB hflB hb
    ((le_max_left _ _).trans hc) ((le_max_right _ _).trans hc)
  obtain ⟨estA, gA, hestA, hgA, hA'⟩ := hA edosA hedosA
  obtain ⟨gB, hgB, hB'⟩ := hB edosB hedosB
  refine ⟨C1, max estA estB, min gA gB, hC1, hfloor, hestA.trans (le_max_left _ _),
    lt_min hgA hgB, ?_⟩
  intro M hM hγ alpha hα hα1
  have ha := hA' M hM (hγ.trans (min_le_left _ _)) alpha hα (by simpa only [one_mul] using hα1)
  have hb := hB' M hM (hγ.trans (min_le_right _ _)) alpha hα (by simpa only [one_mul] using hα1)
  rw [heqA] at ha
  rw [heqB] at hb
  exact ⟨ha.mono_const (le_max_left _ _), hb.mono_const (le_max_right _ _)⟩

/-- The two Step 7 estimates on the actual finite-cutoff coefficients, for
all windows of length at least fourteen that pass the literal tests. The
interior estimate omits the boundary datum. -/
theorem finiteCutoff_energy_of_literalWindows (d : ℕ) [NeZero d] (cstar : ℝ) (hcs : 0 < cstar)
    (C1Floor : ℝ) :
    ∃ C1 C gamma0 : ℝ, 4 * (d + 1 : ℝ) ≤ C1 ∧ C1Floor ≤ C1 ∧ 0 ≤ C ∧ 0 < gamma0 ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ gamma0 →
        ∀ alpha : ℝ, 0 < alpha → alpha ≤ 1 - Real.sqrt M.gamma → ∀ m : ℤ,
          ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure,
            ∀ n : ℤ, (14 : ℤ) ≤ m - n →
              LiteralScaleWindows M (stepOneDelta C1 alpha) n m ω →
              ∀ L : ℤ, m ≤ L →
                ∀ (u h : H1Function (openCubeSet (originCube d m)))
                  (g : Vec d → Vec d) (Kg Kh : ℝ),
                  IsDirichletSolutionOn (Cutoff.coefficientCutoff M.nu L ω).toCoeffField
                    (originCube d m) u h g →
                  HolderSeminormBoundOn (openCubeSet (originCube d m)) (1 / 2) Kg g →
                  HolderSeminormBoundOn (openCubeSet (originCube d m)) (1 / 2) Kh h.grad →
                  (∀ y ∈ openCubeSet (originCube d m),
                    ‖h.grad y‖ ≤ Real.rpow 3 ((m : ℝ) / 2) * Kh) →
                  HasGradientOn (openCubeSet (originCube d m)) h.toFun h.grad →
                  ∀ x ∈ openCubeSet (originCube d m),
                    let W := ((fun y => x + y) '' openCubeSet (originCube d n)) ∩
                      openCubeSet (originCube d m)
                    let μ := normalizedVolumeMeasureOn
                    let grad := fun y => Real.sqrt (vecNormSq (u.grad y))
                    let e := ENNReal.ofReal (Real.sqrt M.nu)
                    let rhs := e * eLpNorm grad 2 (μ (openCubeSet (originCube d m))) +
                      ENNReal.ofReal
                        (Real.sqrt (Annealed.sigmaBar M m : ℝ)⁻¹ *
                          Real.rpow 3 ((m : ℝ) / 2) * Kg)
                    let H := ENNReal.ofReal
                      (Real.sqrt (Annealed.sigmaBar M m : ℝ) * Real.rpow 3 ((m : ℝ) / 2) * Kh)
                    let K := ENNReal.ofReal (C * Real.rpow 3 ((1 - alpha) * ((m : ℝ) - n)))
                    e * eLpNorm grad 2 (μ W) ≤ K * (rhs + H) ∧
                      (x ∈ openCubeSet (originCube d (m - 1)) → e * eLpNorm grad 2 (μ W) ≤ K * rhs) := by
  obtain ⟨C1, Cest, gamma0, hC1, hfloor, hCest, hγ, hreg⟩ :=
    finiteEnergy_commonTolerance d cstar hcs C1Floor
  refine ⟨C1, (3 : ℝ) ^ d * Cest, gamma0, hC1, hfloor, by positivity, hγ, ?_⟩
  intro M hM hgam alpha hα hα1 m
  have hδ : stepOneDelta C1 alpha ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
    have hd := Nat.cast_nonneg (α := ℝ) d
    have hs := Real.sqrt_pos.mpr M.shellPrefix.gamma_pos
    exact stepOneDelta_mem (by linarith only [hC1, hd]) hα (by linarith only [hα1, hs])
  obtain ⟨hA, hB⟩ := hreg M hM hgam alpha hα hα1
  filter_upwards [hA m, hB m, literalScaleWindows_ae_eq M (stepOneDelta C1 alpha)]
    with ω hAω hBω he n hlen hwin L hL u h g Kg Kh hsol hKg hKh hsup hgrad x hx
  have hn : n ≤ m := by omega
  have hp := rootWindowPayload_of_goodScaleWindows hδ hlen (he n m ▸ hwin)
  have hi := hBω n hn hp L hL u h g Kg Kh hsol hKg hKh x hx
  have ho := hAω n hn hp L hL u h g Kg Kh hsol hKg hKh hsup hgrad x hx
  refine rootEnergyDensityPair_of_realDisplays M.nu _
    hx hn hCest (memLp_two_sqrt_vecNormSq_grad u) ?_ hi
  by_cases hz : offGridCentre n x ∈ openCubeSet (originCube d (m - 1))
  · have hH : (0 : ℝ) ≤ Real.sqrt (Annealed.sigmaBar M m : ℝ) *
        Real.rpow 3 ((m : ℝ) / 2) * Kh := by
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.rpow_nonneg (by norm_num) _)) (holderHalf_const_nonneg hKh)
    have hK : 0 ≤ Cest * Real.rpow 3 ((1 - alpha) * ((m : ℝ) - n)) :=
      mul_nonneg hCest (Real.rpow_nonneg (by norm_num) _)
    exact (hi hz).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH) hK)
  · exact ho hz

end SpontaneousStochasticity.CutoffRegularity
