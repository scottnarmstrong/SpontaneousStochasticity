module

public import SpontaneousStochasticity.PathResults.Interfaces.Response
import SpontaneousStochasticity.Sharp.Elliptic.FlipLaw
import SpontaneousStochasticity.Sharp.Flip.HeatEnvelope
import SpontaneousStochasticity.Sharp.Flip.Tails
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # The regular pair and the spatially averaged characteristic values -/

public section

namespace SpontaneousStochasticity.PathResults.FreeResponse

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

open ProbabilityTheory Filter

/-- Both samples are regular with probability one. Restricting to these
samples preserves the original law under the inclusion. -/
theorem regular_pair {c : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ c P) :
    MeasurableSet (regularPair d γ) ∧ P.toMeasure (regularPair d γ) = 1 ∧
    MeasurePreserving ((↑) : regularPair d γ → ShellSequence d)
      (P.toMeasure.comap ((↑) : regularPair d γ → ShellSequence d)) P.toMeasure := by
  have hf := Elliptic.measurePreserving_flipZero hP
  have hm := Model.omegaReg_measurableSet (d := d) γ
  have hs : MeasurableSet (regularPair d γ) := hm.inter (hm.preimage hf.measurable)
  have ha : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d γ := (mem_ae_iff_prob_eq_one hm).2 (Model.omegaReg_measure_eq_one P hP)
  have hb : ∀ᵐ j ∂P.toMeasure, j ∈ regularPair d γ :=
    ha.and (hf.quasiMeasurePreserving.ae ha)
  exact ⟨hs, (mem_ae_iff_prob_eq_one hs).1 hb, measurable_subtype_coe,
    (map_comap_subtype_coe hs _).trans (Measure.restrict_eq_self_of_ae_mem hb)⟩

private theorem measurable_char (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (i : Fin d) (n R : ℝ) (t : ℝ≥0) (ν : Ioi (0 : ℝ)) :
    Measurable (fun p : OmegaReg d γ × Vec d =>
      characteristic i n R t (livePathLawFor hd hg p.1 ν) p.2) := by
  let : MeasurableSpace (PathLaw d) := borel _
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  let L (p : OmegaReg d γ × Vec d) := livePathLawFor hd hg p.1 ν p.2
  have hL : Measurable (fun p => (L p).toMeasure) := by
    have hgen : (inferInstance : MeasurableSpace (ContinuousPath (Vec d))) =
        MeasurableSpace.generateFrom {s | IsOpen s} := BorelSpace.measurable_eq
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen isPiSystem_isOpen
    intro G hG
    have hl : LowerSemicontinuous (fun P : PathLaw d => P.toMeasure G) :=
      lowerSemicontinuous_iff_le_liminf.mpr fun P =>
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hG
    exact hl.measurable.comp (measurable_uncurry_viscousPathLaw hd hg ν)
  let K : Kernel (OmegaReg d γ × Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun p => (L p).toMeasure, hL⟩
  let : IsMarkovKernel K := ⟨fun p => (L p).2⟩
  have he : Measurable (fun p : (OmegaReg d γ × Vec d) × ContinuousPath (Vec d) =>
      p.2 t i) := (measurable_pi_apply i).comp
        ((ContinuousPath.continuous_eval t).measurable.comp measurable_snd)
  have hm : Measurable (fun p : (OmegaReg d γ × Vec d) × ContinuousPath (Vec d) =>
      Complex.exp (Complex.I * ↑(n * (p.2 t i - p.1.2 i) / R))) := by
    have hx : Measurable (fun p : (OmegaReg d γ × Vec d) × ContinuousPath (Vec d) =>
        p.1.2 i) := (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_const.mul (he.sub hx)).div_const R).complex_ofReal)
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable

theorem norm_phase (u : ℝ) : ‖Complex.exp (Complex.I * (u : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem char_bound (i : Fin d) (n R : ℝ) (t : ℝ≥0)
    (L : Vec d → PathLaw d) (x : Vec d) : ‖characteristic i n R t L x‖ ≤ 1 := by
  unfold characteristic
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_phase, integral_const, probReal_univ, one_smul, le_refl]

/-- The spatial response is measurable in the pair, with absolute integral
bounded by two at every regular pair. -/
theorem response_data {c : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ c P) (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (i : Fin d) (n R : ℝ) (hR : 0 < R) (t : ℝ≥0) (ν : Ioi (0 : ℝ)) :
    let Z := responseData hd hg i n R t ν
    Measurable (fun j => ∫ x, Z j x) ∧ (∀ j, Integrable (Z j)) ∧
    ∀ j, ‖∫ x, Z j x‖ ≤ 2 := by
  intro Z
  have hm : Measurable (Function.uncurry Z) := by
    have h := measurable_char hd hg i n R t ν
    have hv : Measurable (fun p : regularPair d γ × Vec d => p.1.1) :=
      measurable_subtype_coe.comp measurable_fst
    have hf := (Elliptic.measurePreserving_flipZero hP).measurable.comp hv
    exact ((Flip.density_measurable (R^2)).comp measurable_snd).complex_ofReal.mul
      ((h.comp ((hv.subtype_mk (p := fun j => j ∈ OmegaReg d γ)
        (h := fun p => p.1.2.1)).prodMk measurable_snd)).sub
        (h.comp ((hf.subtype_mk (p := fun j => j ∈ OmegaReg d γ)
          (h := fun p => p.1.2.2)).prodMk measurable_snd)))
  have hb (j : regularPair d γ) (x : Vec d) : ‖Z j x‖ ≤ Flip.density (R^2) x * 2 := by
    dsimp only [Z, responseData]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Flip.density_nonneg _ _)]
    apply mul_le_mul_of_nonneg_left _ (Flip.density_nonneg _ _)
    exact (norm_sub_le ..).trans ((add_le_add (char_bound ..) (char_bound ..)).trans
      (by norm_num))
  have hi := (Flip.density_integrable (d := d) (R^2)).mul_const (2 : ℝ)
  have hz (j : regularPair d γ) : Integrable (Z j) :=
    hi.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (hb j))
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable, hz, fun j => ?_⟩
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono (hz j).norm hi (hb j)).trans_eq (by
    rw [integral_mul_const, Flip.density_integral_one _ (by positivity), one_mul])

end

end SpontaneousStochasticity.PathResults.FreeResponse
