module

public import SpontaneousStochasticity.Grad.StationaryVolumeAverage
public import SpontaneousStochasticity.Statements.Defs.OpenCube
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Besov.Localization
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Averaging the base-cube moment bound over translated tiles -/

public section

namespace SpontaneousStochasticity.Fixed

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open scoped ENNReal

private theorem fixed_shell_realization_add {d : ℕ} (f : ShellSequence d → ℝ)
    (ω : ShellSequence d) (x z : Vec d) :
    Grad.shellRealization f ω (x + z) =
      Grad.shellRealization f (ShellField.translateSequence z ω) x := by
  apply congrArg f
  funext k
  apply ShellField.ext
  intro y
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc]

private theorem fixed_shell_average_translate {d : ℕ} (f : ShellSequence d → ℝ)
    (ω : ShellSequence d) (j : ℤ) (z : Vec d) :
    volumeAverage (openCube z ((3 : ℝ) ^ j)) (Grad.shellRealization f ω) =
      volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ j))
        (Grad.shellRealization f (ShellField.translateSequence z ω)) := by
  rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube,
    ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, translateSet_zero,
    Book.Ch01.volumeAverage_translateSet_eq_comp_addRight]
  simp only [fixed_shell_realization_add]

private theorem fixed_shell_cube_average_open {d : ℕ} (Q : TriadicCube d) (f : Vec d → ℝ) :
    cubeAverage Q f = volumeAverage (openCubeSet Q) f := by
  unfold cubeAverage volumeAverage
  rw [volume_openCubeSet_toReal, setIntegral_cubeSet_eq_setIntegral_openCubeSet]

private theorem fixed_average_moment_of_tiles {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Finset ι) (hT : T.Nonempty) (Y : ι → Ω → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ≥0∞} (hC : ∀ i ∈ T, eLpNorm (Y i) p μ ≤ C) :
    eLpNorm (fun ω => (T.card : ℝ)⁻¹ * ∑ i ∈ T, Y i ω) p μ ≤ C := by
  let G := ∑ i ∈ T, Y i
  have he : (fun ω => (T.card : ℝ)⁻¹ * ∑ i ∈ T, Y i ω) = (T.card : ℝ)⁻¹ • G := by
    funext ω
    simp only [G, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hcard : (T.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hT.card_ne_zero
  have hcardtop : (T.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hn : ‖(T.card : ℝ)⁻¹‖ₑ = (T.card : ℝ≥0∞)⁻¹ := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos
      (by exact_mod_cast hT.card_pos), ENNReal.ofReal_natCast]
  rw [he, eLpNorm_const_smul, hn]
  calc
    _ ≤ (T.card : ℝ≥0∞)⁻¹ * ∑ i ∈ T, eLpNorm (Y i) p μ :=
      mul_le_mul_right (eLpNorm_sum_le hp) _
    _ ≤ (T.card : ℝ≥0∞)⁻¹ * ((T.card : ℝ≥0∞) * C) := by
      apply mul_le_mul_right
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hC
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hcard hcardtop, one_mul]

/-- A moment bound at the cutoff carries to every larger scale, with no
factor depending on the number of tiles. The observable is integrable
on the shell law and realized under its stationary translations. -/
theorem fixed_stationary_average_moment_of_base {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {f : ShellSequence d → ℝ} (hf : Integrable f P.toMeasure)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℤ) {C : ℝ≥0∞}
    (hbase : eLpNorm (fun ω => volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ r))
      (Grad.shellRealization f ω)) p P.toMeasure ≤ C)
    (z : Vec d) (n : ℤ) (hrn : r ≤ n) :
    eLpNorm (fun ω => volumeAverage (openCube z ((3 : ℝ) ^ n))
      (Grad.shellRealization f ω)) p P.toMeasure ≤ C := by
  let Q := originCube d n
  let k := (n - r).toNat
  let T := descendantsAtDepth Q k
  let Y (R : TriadicCube d) (ω : ShellSequence d) :=
    volumeAverage (openCubeSet R) (Grad.shellRealization f ω)
  have horigin (j : ℤ) : openCube (0 : Vec d) ((3 : ℝ) ^ j) = openCubeSet (originCube d j) := by
    rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, translateSet_zero]
  have hcenter (R : TriadicCube d) :
      Y R = (fun ω => volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ R.scale))
        (Grad.shellRealization f ω)) ∘ ShellField.translateSequence (triadicCubeShift R) := by
    funext ω
    dsimp only [Y, Function.comp_apply]
    rw [← ZeroTraceNegativeNorm.openCube_eq_openCubeSet_triadic R, cubeScaleFactor]
    exact fixed_shell_average_translate f ω R.scale (triadicCubeShift R)
  have hT (R : TriadicCube d) (hR : R ∈ T) : eLpNorm (Y R) p P.toMeasure ≤ C := by
    have hs : R.scale = r := by
      rw [scale_eq_sub_of_mem_descendantsAtDepth hR]
      change n - (k : ℤ) = r
      dsimp only [k]
      omega
    rw [hcenter, hs, eLpNorm_comp_measurePreserving _
      (Ergodic.shellLaw_measurePreserving_translate hP (triadicCubeShift R))]
    · exact hbase
    · rw [horigin]
      exact (Grad.shell_integrable_volumeAverage hP hf (originCube d r)).aestronglyMeasurable
  have hsum : ∀ᵐ ω ∂P.toMeasure, Y Q ω = (T.card : ℝ)⁻¹ * ∑ R ∈ T, Y R ω := by
    let U := volumeMeasureOn (openCubeSet Q)
    let : IsFiniteMeasure U := (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
    have hm := memLp_one_iff_integrable.mp
      (Grad.memLp_shellRealization (memLp_one_iff_integrable.mpr hf) hP U)
    filter_upwards [hm.prod_right_ae] with ω hi
    let F := Grad.shellRealization f ω
    have hiQ : IntegrableOn F (cubeSet Q) :=
      (integrableOn_cubeSet_iff_integrableOn_openCubeSet).2 hi
    simpa only [Y, ← fixed_shell_cube_average_open, T, descendantsAverage] using
      cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q k F hiQ
  rw [eLpNorm_congr_ae (Filter.Eventually.of_forall fun ω => fixed_shell_average_translate f ω n z),
    show (fun ω => volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ n))
          (Grad.shellRealization f (ShellField.translateSequence z ω))) =
        Y Q ∘ ShellField.translateSequence z by simp only [Y, Q, horigin, Function.comp_def],
    eLpNorm_comp_measurePreserving _ (Ergodic.shellLaw_measurePreserving_translate hP z),
    eLpNorm_congr_ae hsum]
  · exact fixed_average_moment_of_tiles P.toMeasure T (descendantsAtDepth_nonempty _ _) Y hp hT
  · exact (Grad.shell_integrable_volumeAverage hP hf Q).aestronglyMeasurable

end SpontaneousStochasticity.Fixed
