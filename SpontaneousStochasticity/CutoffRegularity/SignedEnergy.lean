module

public import SpontaneousStochasticity.CutoffRegularity.EnergyNorm
public import SpontaneousStochasticity.CutoffRegularity.SignedGrid
import SpontaneousStochasticity.CutoffRegularity.FiniteEnergy
import SpontaneousStochasticity.CutoffRegularity.EquationData
import Algsuperdiff.Section4.Provider.Regularity.RootAssemblyChain

/-! # The finite-cutoff energy estimate at the common literal depth -/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity Algsuperdiff.Section4.Provider.ExcessDecay
open SpontaneousStochasticity.Classical SpontaneousStochasticity.Holdercut
open SpontaneousStochasticity.Gridholder Algsuperdiff.Section5.Support
open scoped ENNReal

variable {d : ℕ}

private theorem finiteEnergy_real {m n : ℤ} {x : Vec d}
    (hx : x ∈ openCubeSet (originCube d m))
    (v : H1Function (openCubeSet (originCube d m))) {nu K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (h : let W := truncatedWindow x m n
         let Q := openCubeSet (originCube d m)
         let f := fun y => Real.sqrt (vecNormSq (v.grad y))
         ENNReal.ofReal (Real.sqrt nu) * eLpNorm f 2 (normalizedVolumeMeasureOn W) ≤
           ENNReal.ofReal K *
             (ENNReal.ofReal (Real.sqrt nu) * eLpNorm f 2 (normalizedVolumeMeasureOn Q) +
                 ENNReal.ofReal A)) :
    let W := truncatedWindow x m n
    let Q := openCubeSet (originCube d m)
    let f := fun y => Real.sqrt (vecNormSq (v.grad y))
    Real.sqrt nu * normalizedL2On W f ≤ K * (Real.sqrt nu * normalizedL2On Q f + A) := by
  let W := truncatedWindow x m n
  let Q := openCubeSet (originCube d m)
  let f := fun y => Real.sqrt (vecNormSq (v.grad y))
  have hfQ : MemLp f 2 (volume.restrict Q) := memLp_two_sqrt_vecNormSq_grad v
  have hfW : MemLp f 2 (volume.restrict W) := hfQ.mono_measure (Measure.restrict_mono
    Set.inter_subset_right le_rfl)
  change _ ≤ ENNReal.ofReal K * _ at h
  rw [eLpNormTwo_eq_ofReal_normalizedL2On (volume_truncatedWindow_pos n hx).ne'
      (volume_truncatedWindow_lt_top _ _ _).ne hfW,
    eLpNormTwo_eq_ofReal_normalizedL2On
      (Algsuperdiff.Section4.Provider.Regularity.volume_openCubeSet_originCube_ne_zero d m)
      (Algsuperdiff.Section4.Provider.Regularity.volume_openCubeSet_originCube_ne_top d m) hfQ,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg nu), ← ENNReal.ofReal_mul (Real.sqrt_nonneg nu),
    ← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg nu) (normalizedL2On_nonneg _ _)) hA,
    ← ENNReal.ofReal_mul hK] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg nu) (normalizedL2On_nonneg _ _)) hA))).1 h

private theorem finiteEnergy_merge_data {C D R A B X : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : X ≤ C * R * (A + D * B)) :
    X ≤ (C * max 1 D) * R * (A + B) := by
  calc
    X ≤ C * R * (A + D * B) := hX
    _ ≤ C * R * (max 1 D * (A + B)) :=
      mul_le_mul_of_nonneg_left (bracket_pull_weight hA hB) (mul_nonneg hC hR)
    _ = _ := by ring

/-- Step 7 for both signed translated streams, uniformly in the finite
cutoff and the smooth boundary datum, at every scale below the common depth. -/
theorem literalCutoff_finite_energy (d : ℕ) [NeZero d] (cstar : ℝ) (hcs : 0 < cstar)
    (C1Floor : ℝ) :
    ∃ C1 CE gamma0 : ℝ, 4 * (d + 1 : ℝ) ≤ C1 ∧ C1Floor ≤ C1 ∧ 0 ≤ CE ∧ 0 < gamma0 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P), gamma ≤ gamma0 →
        ∀ (nu : {v : ℝ // 0 < v}) (alpha : ℝ), 0 < alpha →
          alpha ≤ 1 - Real.sqrt gamma → ∀ (kC : ℕ), 11 ≤ kC → ∀ (m : ℤ) (y : Vec d),
            P.toMeasure (literalCutoffDepthEvent hP nu C1 alpha m y) = 1 →
            ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d gamma,
              ∀ sign : Bool, ∀ L : ℤ, m ≤ L →
                let Q := openCube y (3 ^ m)
                let s := (effectiveDiffusivity P hP m nu : ℝ)
                let b := fun x => (if sign then (1 : ℝ) else -1) •
                  Cutoff.cutoff L (Gauge.cutoffSampleOfOmegaReg
                    (CoarseObservables.cutoffABKModel P hP nu).shellPrefix.gamma_pos ⟨j, hj⟩) x
                ∀ (g : Vec d → Vec d), holdercutDataSeminorm Q g < ∞ →
                  ∀ (h u : H1Function Q), ContDiff ℝ (⊤ : ℕ∞) h.toFun →
                    HasZeroTraceDifferenceOn Q u h →
                    IsDivFormWeakSolutionOn (fun x => (nu : ℝ) • (1 : Mat d) + b x) Q u g →
                    ∀ x ∈ Q, (x ∈ openCube y (3 ^ (m - 1)) ∨ h.toFun = 0) →
                      ∀ n : ℤ, n ≤ m - (literalCutoffDepth hP nu C1 alpha kC m y j : ℤ) →
                        let f := fun w => Real.sqrt (vecNormSq (u.grad w))
                        Real.sqrt nu * normalizedL2On (truncatedOpenCube y x (3 ^ m) (3 ^ n)) f ≤
                          CE * (3 : ℝ) ^ ((1 - alpha) * ((m : ℝ) - n)) *
                            (Real.sqrt nu * normalizedL2On Q f +
                              (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) *
                                (holdercutDataSeminorm Q g).toReal) := by
  obtain ⟨C1, C0, gamma0, hC1, hF, hC0, hg0, hbase⟩ :=
    finiteCutoff_energy_of_literalWindows d cstar hcs C1Floor
  let D := Real.sqrt (Real.sqrt d)
  let CE := C0 * max 1 D
  refine ⟨C1, CE, gamma0, hC1, hF, mul_nonneg hC0 (zero_le_one.trans (le_max_left _ _)), hg0, ?_⟩
  intro gamma P hP hγ nu alpha hα hα1 kC hkC m y hE
  let M := CoarseObservables.cutoffABKModel P hP nu
  have hγM : M.gamma ≤ gamma0 := hγ
  have hαM : alpha ≤ 1 - Real.sqrt M.gamma := hα1
  have hEc := hbase M (CoarseObservables.cutoffABKModel_cstar P hP nu) hγM alpha hα hαM m
  filter_upwards [ae_literalCutoffDepth_signed hP nu C1 alpha m y hE hEc] with j hj
  obtain ⟨hj, hpoint⟩ := hj
  have hjreg := cutoff_mem_omegaReg_of_signed_translate
    (literal_signed_translate_mem_omegaReg hP nu C1 alpha m y j hj true)
  refine ⟨hjreg, ?_⟩
  intro sign L hL Q s b g hg h u hsmooth ht hsol x hx hregion n hn f
  let ω := Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos ⟨j, hjreg⟩
  let ω' := if sign then Cutoff.translateCutoffSample y ω
    else Cutoff.negateCutoffSample (Cutoff.translateCutoffSample y ω)
  have he : Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos
      ⟨if sign then ShellField.translateSequence y j
        else ShellField.negateSequence (ShellField.translateSequence y j),
        literal_signed_translate_mem_omegaReg hP nu C1 alpha m y j hj sign⟩ = ω' := by
    cases sign <;> exact Subtype.ext rfl
  have hwin := literalCutoffDepth_windows hP nu C1 alpha kC hkC m n y j hj hn sign
  change LiteralScaleWindows M (stepOneDelta C1 alpha) n m _ at hwin
  rw [he] at hwin
  have hlen := literalCutoffDepth_window_length hP nu C1 alpha kC hkC m n y j hj hn
  let U := cutoffOriginPullback y m u
  let H := cutoffOriginPullback y m h
  let G := fun z => g (z + y)
  let gO := holdercutDataSeminorm (openCubeSet (originCube d m)) G
  have hgO : gO < ∞ := (cutoff_dataSeminorm_pullback y m g).trans_lt hg
  have hsolO : IsDirichletSolutionOn (Cutoff.coefficientCutoff M.nu L ω').toCoeffField
      (originCube d m) U H G :=
    (cutoff_dirichlet_origin_iff nu L m y ω sign 0 (by simp [matTranspose]) u h g ht).mp
      (by simpa only [sub_zero] using hsol)
  obtain ⟨V, B, Kb, _, hgrad, hzero, _, hweak, hbh, hsup, hclass⟩ :=
    cutoff_smooth_dirichlet_representatives (cutoff_smooth_pullback hsmooth) hsolO
  let x0 := x - y
  have hx0 : x0 ∈ openCubeSet (originCube d m) :=
    (cutoff_add_mem_openCube_iff y x0 m).1 (by simpa only [x0, sub_add_cancel] using hx)
  have hp := hpoint sign
  dsimp only at hp
  rw [he] at hp
  have hbound := hp n hlen hwin L hL V B G (D * gO.toReal) Kb hweak
    (cutoff_halfHolder_of_euclidean hgO) hbh hsup hclass x0 hx0
  let R := Real.rpow 3 ((1 - alpha) * ((m : ℝ) - n))
  let A := Real.sqrt (Annealed.sigmaBar M m : ℝ)⁻¹ * Real.rpow 3 ((m : ℝ) / 2) * (D * gO.toReal)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by norm_num) _))
    (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
  have hR : 0 ≤ R := Real.rpow_nonneg (by norm_num) _
  have hE0 : ENNReal.ofReal (Real.sqrt M.nu) *
      eLpNorm (fun w => Real.sqrt (vecNormSq (V.grad w))) 2
        (normalizedVolumeMeasureOn (truncatedWindow x0 m n)) ≤
      ENNReal.ofReal (C0 * R) * (ENNReal.ofReal (Real.sqrt M.nu) *
        eLpNorm (fun w => Real.sqrt (vecNormSq (V.grad w))) 2
          (normalizedVolumeMeasureOn (openCubeSet (originCube d m))) + ENNReal.ofReal A) := by
    rcases hregion with hin | hz
    · exact hbound.2 ((cutoff_add_mem_openCube_iff y x0 (m - 1)).1
        (by simpa only [x0, sub_add_cancel] using hin))
    · have hdat : H.toFun = 0 := by
        funext z
        rw [cutoffOriginPullback_toFun, hz]
        rfl
      have hh := hbound.1
      rw [(hzero hdat).2, mul_zero, ENNReal.ofReal_zero, add_zero] at hh
      exact hh
  have hreal := finiteEnergy_real hx0 V (mul_nonneg hC0 hR) hA hE0
  dsimp only at hreal
  rw [cutoff_normalized_gradient_eq_of_ae (W := truncatedWindow x0 m n) Set.inter_subset_right hgrad,
    cutoff_normalized_gradient_eq_of_ae (Set.Subset.rfl) hgrad,
    ← cutoff_normalized_gradient_pullback u, ← cutoff_normalized_gradient_pullback u] at hreal
  have hwindow : translateSet y (truncatedWindow x0 m n) =
      truncatedOpenCube y x (3 ^ m) (3 ^ n) := by
    change translateSet y (stepThreeWindow x0 m n) = _
    rw [gridholder_translate_stepThreeWindow, add_comm y x0]
    simp only [x0, sub_add_cancel]
  have hparent : translateSet y (openCubeSet (originCube d m)) = Q :=
    (cubeSetAt_eq_translateSet y m).symm.trans (gridholder_cubeSetAt_eq_openCube y m)
  rw [hwindow, hparent] at hreal
  let Fg := (Real.sqrt s)⁻¹ * Real.rpow 3 ((m : ℝ) / 2) * (holdercutDataSeminorm Q g).toReal
  have hFg : 0 ≤ Fg := mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg
  have heq : A = D * Fg := by
    dsimp only [A, Fg, gO, s, Q]
    rw [CoarseObservables.effectiveDiffusivity_eq_sigmaBar, Real.sqrt_inv,
      cutoff_dataSeminorm_pullback]
    ring
  rw [heq] at hreal
  exact finiteEnergy_merge_data hC0 hR
    (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)) hFg hreal

end SpontaneousStochasticity.CutoffRegularity
