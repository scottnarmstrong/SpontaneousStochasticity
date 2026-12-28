module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
public import SpontaneousStochasticity.Interfaces.Fixed
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import SpontaneousStochasticity.Deductions.Slopes.Subsequence
import SpontaneousStochasticity.BlockExpansion.FluxTest.Joint
import SpontaneousStochasticity.Fixed.StationaryCorrector
import SpontaneousStochasticity.Flux.LocalFields
import SpontaneousStochasticity.Flux.Rescaling
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section4.Provider.Regularity.StepSevenEndEmbedding
import Homogenization.Book.Ch01.Theorems.NormScaling
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The sublinear subsequence in the physical cube norms -/

public section

namespace SpontaneousStochasticity.Deductions.Slopes

open Filter MeasureTheory Homogenization Grad BlockExpansion
open Interfaces.Fixed Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Pointwise Topology

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- There is a testing exponent strictly between the Sobolev threshold
and two, with conjugate exponent at least two. -/
theorem exists_testing_exponent (hd : 2 ≤ d) :
    ∃ p : ℝ, 1 < p ∧ 2 * (d : ℝ) / ((d : ℝ) + 2) < p ∧ p < 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (d : ℝ) + 2 := by linarith
  have h1 : 1 ≤ 2 * (d : ℝ) / ((d : ℝ) + 2) :=
    (le_div_iff₀ hpos).mpr (by linarith)
  have h2 : 2 * (d : ℝ) / ((d : ℝ) + 2) < 2 :=
    (div_lt_iff₀ hpos).mpr (by linarith)
  let p := (2 * (d : ℝ) / ((d : ℝ) + 2) + 2) / 2
  exact ⟨p, by dsimp only [p]; linarith, by dsimp only [p]; linarith,
    by dsimp only [p]; linarith⟩

private theorem memLp_corrector_dilate {F : ShellGradientL2 P} {ω : ShellSequence d}
    {w : Vec d → ℝ} (hw : isFixedCutoffCorrector F ω w) {R : ℝ} (hR : 0 < R) :
    MemLp w 2 (volumeMeasureOn (openCube 0 R)) := by
  rw [← Flux.flux_dilate_eq_openCube hR]
  exact (Flux.fluxPotentialOnDilate hw hR).memL2

private theorem scaled_oscillation_eq {F : ShellGradientL2 P} {ω : ShellSequence d}
    {w : Vec d → ℝ} (hw : isFixedCutoffCorrector F ω w) (j : ℤ) :
    let R : ℝ := (3 : ℝ) ^ j
    let Q := openCube (0 : Vec d) 1
    let f := fun x => R⁻¹ * (w (R • x) - integralAverage (openCube 0 R) w)
    (eLpNorm f 2 (volumeMeasureOn Q)).toReal =
      oscillationScaled j (openCube 0 R) w := by
  intro R Q f
  have hR : 0 < R := zpow_pos (by norm_num) _
  let : IsProbabilityMeasure (volumeMeasureOn Q) := BlockExpansion.FluxTest.unit_prob
  let v := Flux.fluxPotentialOnDilate hw hR
  let v₀ := Flux.fluxCenteredPotential hR v
  have hf : v₀.toH1Function.toFun = f := by
    funext x
    exact (Flux.fluxCenteredPotential_apply hR v x).trans
      (by
        change R⁻¹ * (w (R • x) - integralAverage (R • Q) w) = f x
        rw [Flux.flux_dilate_eq_openCube hR])
  have hm : MemLp f 2 (volumeMeasureOn Q) := hf ▸ v₀.toH1Function.memL2
  have hvol : (volume Q).toReal = 1 := by
    rw [Classical.volume_openCube_side _ zero_lt_one]
    simp
  rw [← div_one (eLpNorm f 2 (volumeMeasureOn Q)).toReal, ← Real.sqrt_one, ← hvol,
    ← normalizedL2On_eq_toReal_eLpNorm_div hm]
  change normalizedL2On Q f =
    (3 : ℝ) ^ (-j) * Classical.normalizedCubeOscillation (openCube 0 R) w
  rw [zpow_neg]
  have hnorm : normalizedL2On Q
      (fun x => w (R • x) - volumeAverage (openCube 0 R) w) =
        Classical.normalizedCubeOscillation (openCube 0 R) w := by
    unfold normalizedL2On Classical.normalizedCubeOscillation
    congr 1
    rw [← Flux.flux_dilate_eq_openCube hR]
    exact (Book.Ch01.volumeAverage_smul_set_comp_smul_of_pos hR Q
      (fun x => (w x - volumeAverage (R • Q) w) ^ 2)).symm
  change normalizedL2On Q (fun x => R⁻¹ *
    (w (R • x) - volumeAverage (openCube 0 R) w)) = _
  rw [normalizedL2On_const_mul, abs_of_nonneg (inv_nonneg.mpr hR.le), hnorm]

private theorem physical_oscillation_tendsto {F : ShellGradientL2 P} {ω : ShellSequence d}
    {w : Vec d → ℝ} (hw : isFixedCutoffCorrector F ω w) {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (j : ℕ → ℤ)
    (ht : Tendsto (fun n => centeredSize p ((3 : ℝ) ^ j n) w) atTop (𝓝 0)) :
    Tendsto (fun n => oscillationScaled (j n) (openCube 0 ((3 : ℝ) ^ j n)) w) atTop (𝓝 0) := by
  let Q := openCube (0 : Vec d) 1
  let : IsProbabilityMeasure (volumeMeasureOn Q) := BlockExpansion.FluxTest.unit_prob
  have hexp : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 1)) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith))
  have hlim := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  rw [ENNReal.toReal_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
    (normalizedL2On_nonneg _ _)) ?_ hlim
  filter_upwards [ht.eventually_lt_const (show (0 : ℝ≥0∞) < 1 by norm_num)] with n hn
  rw [← scaled_oscillation_eq hw (j n)]
  exact ENNReal.toReal_mono (hn.trans_le le_top).ne
    (eLpNorm_le_eLpNorm_of_exponent_le hexp)

private theorem translate_oscillation_tendsto {F : ShellGradientL2 P} {ω : ShellSequence d}
    {w : Vec d → ℝ} (hw : isFixedCutoffCorrector F ω w) (z : Vec d) (j : ℕ → ℤ)
    (hR : Tendsto (fun n => (3 : ℝ) ^ j n) atTop atTop)
    (ht : Tendsto (fun n => oscillationScaled (j n + 1) (openCube 0 ((3 : ℝ) ^ (j n + 1))) w)
      atTop (𝓝 0)) :
    Tendsto (fun n => oscillationScaled (j n) (openCube z ((3 : ℝ) ^ j n)) w) atTop (𝓝 0) := by
  let K := 3 * Real.sqrt ((3 : ℝ) ^ d)
  have hlim := ht.const_mul K
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
    (normalizedL2On_nonneg _ _)) ?_ hlim
  filter_upwards [tendsto_atTop.1 hR (dist z 0)] with n hn
  let R : ℝ := (3 : ℝ) ^ j n
  let U := openCube z R
  let V := openCube (0 : Vec d) (3 * R)
  have hR₀ : 0 < R := zpow_pos (by norm_num) _
  have hR₁ : 0 < 3 * R := by positivity
  have hUV : U ⊆ V := by
    change openCube z R ⊆ openCube 0 (3 * R)
    rw [Classical.openCube_eq_supBall z hR₀, Classical.openCube_eq_supBall _ hR₁]
    intro x hx
    apply Metric.mem_ball.mpr
    have hh := (dist_triangle x z 0).trans_lt
      (add_lt_add_of_lt_of_le (Metric.mem_ball.mp hx) (show dist z 0 ≤ R from hn))
    linarith only [hh]
  let hU := Resolvent.killed_openCube_domain z R
  let hV := Resolvent.killed_openCube_domain (0 : Vec d) (3 * R)
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  let : IsFiniteMeasure (volumeMeasureOn V) := hV.isFiniteMeasure_restrict_volume
  have hvolU := Classical.volume_openCube_side z hR₀
  have hvolV := Classical.volume_openCube_side (0 : Vec d) hR₁
  have hvolUr : (volume U).toReal = R ^ d := by
    rw [hvolU, ENNReal.toReal_ofReal (by positivity)]
  have hvolVr : (volume V).toReal = (3 * R) ^ d := by
    rw [hvolV, ENNReal.toReal_ofReal (by positivity)]
  have hratio : (volume V).toReal / (volume U).toReal = (3 : ℝ) ^ d := by
    rw [hvolUr, hvolVr, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hR₀.ne')]
  have hm := memLp_corrector_dilate hw hR₁
  have hmU := hm.mono_measure (Measure.restrict_mono hUV le_rfl)
  have h := Algsuperdiff.Section4.Provider.Regularity.normalizedL2On_sub_average_le_of_subset
    hUV hU.isOpen.measurableSet (hvolUr.symm ▸ pow_pos hR₀ _) (hvolU.trans_ne ENNReal.ofReal_ne_top)
    (hvolVr.symm ▸ pow_pos hR₁ _) (hmU.integrable one_le_two) hmU.integrable_sq
    (hm.sub (memLp_const (volumeAverage V w))).integrable_sq
  rw [hratio] at h
  have hside : (3 : ℝ) ^ (j n + 1) = 3 * R := by rw [zpow_add_one₀ (by norm_num)]; exact mul_comm _ _
  have hscale : (3 : ℝ) ^ (-j n) = 3 * (3 : ℝ) ^ (-(j n + 1)) := by
    rw [show -(j n + 1) = -j n - 1 by omega, zpow_sub_one₀ (by norm_num)]
    ring
  change (3 : ℝ) ^ (-j n) * Classical.normalizedCubeOscillation U w ≤
    K * ((3 : ℝ) ^ (-(j n + 1)) * Classical.normalizedCubeOscillation (openCube 0 _) w)
  rw [hside, hscale]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp only [K, V, Classical.normalizedCubeOscillation]; ring)

/-- Use the mean-square limit of Lemma 4.1 on a common deterministic
subsequence for the gradients and residue classes. The origin cube one
scale larger also controls every fixed translated center. -/
theorem exists_physical_subsequence {ι : Type*} [Fintype ι] (htest : fluxTestStmt)
    (hP : ShellLaw d γ cstar P) (r : ℤ) {b : ℕ} (hb : 0 < b)
    (F : ι → ShellGradientL2 P)
    (hF : ∀ i, F i ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ᵐ ω ∂P.toMeasure, ∀ i w,
      isFixedCutoffCorrector (F i) ω w →
      ∀ (z : Vec d) (ρ : Fin b),
        let j (n : ℕ) : ℤ := r + ((b * N n + (ρ : ℕ) : ℕ) : ℤ)
        Tendsto (fun n => oscillationScaled (j n) (openCube z ((3 : ℝ) ^ j n)) w) atTop (𝓝 0) := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  obtain ⟨p, hp₁, hp, hp₂⟩ := exists_testing_exponent hd
  have ht i := (htest d hd γ cstar P hP p hp hp₂).1 (F i) (hF i)
  choose u hu using fun i => (ht i).1
  have hm i := (ht i).2 (u i) (hu i)
  let j (ρ : Fin b) (n : ℕ) : ℤ := r + ((b * n + (ρ : ℕ) : ℕ) : ℤ)
  have hj (ρ : Fin b) : Tendsto (j ρ) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k - r).toNat] with n hn
    have hn' := Nat.le_mul_of_pos_left n hb
    dsimp only [j]
    omega
  have hR (ρ : Fin b) : Tendsto (fun n => (3 : ℝ) ^ j ρ n) atTop atTop :=
    ((tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
      (tendsto_intCast_atTop_atTop.comp (hj ρ))).congr
        (fun n => Real.rpow_intCast _ _)
  have hR' (ρ : Fin b) : Tendsto (fun n => (3 : ℝ) ^ (j ρ n + 1)) atTop atTop := by
    simpa only [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm] using
      (hR ρ).atTop_mul_const (by norm_num : (0 : ℝ) < 3)
  let f (i : ι × Fin b) (n : ℕ) (ω : ShellSequence d) :=
    centeredSize p ((3 : ℝ) ^ (j i.2 n + 1)) (u i.1 ω)
  obtain ⟨N, hN, hsub⟩ := exists_ae_summable_subsequence P.toMeasure f
    (fun i n => ((hm i.1).1 _ (by positivity)).1) (fun i => (hm i.1).2.comp (hR' i.2))
  refine ⟨N, hN, ?_⟩
  have hul : ∀ᵐ ω ∂P.toMeasure, ∀ i, isFixedCutoffCorrector (F i) ω (u i ω) :=
    ae_all_iff.2 fun i => (hu i).2
  filter_upwards [hsub, hul] with ω hω hulu
  intro i w hw z ρ
  have hsize := tendsto_zero_of_summable_squares (hω (i, ρ))
  have horigin := physical_oscillation_tendsto (hulu i) hp₁ hp₂ (fun n => j ρ (N n) + 1) hsize
  have htransfer : Tendsto (fun n =>
      oscillationScaled (j ρ (N n) + 1) (openCube 0 ((3 : ℝ) ^ (j ρ (N n) + 1))) w) atTop (𝓝 0) :=
    horigin.congr fun n => by
      change (3 : ℝ) ^ (-(j ρ (N n) + 1)) * Classical.normalizedCubeOscillation _ (u i ω) =
        (3 : ℝ) ^ (-(j ρ (N n) + 1)) * Classical.normalizedCubeOscillation _ w
      rw [Fixed.fixed_stationary_oscillation_congr (hulu i) hw]
  exact translate_oscillation_tendsto hw z (fun n => j ρ (N n)) ((hR ρ).comp hN.tendsto_atTop)
    htransfer

end SpontaneousStochasticity.Deductions.Slopes
