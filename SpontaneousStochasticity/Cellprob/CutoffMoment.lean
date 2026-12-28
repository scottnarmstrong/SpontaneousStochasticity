module

public import Algsuperdiff.Section4.Support.ErrorAtoms
public import SpontaneousStochasticity.CoarseObservables.Model
public import SpontaneousStochasticity.Gauge.Cutoff
import Algsuperdiff.Frozen.Section4.BoundsMathcalEaL
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The finite-cutoff part of the recentered error estimate -/

public section

namespace SpontaneousStochasticity.Cellprob

open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Homogenization MeasureTheory
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

/-- The canonical cutoff law is the image of the shell law on its conull
regularity subtype, at every viscosity. -/
theorem cellprob_cutoffSample_measurePreserving {d : ℕ} {gamma cstar : ℝ}
    (hg : 0 < gamma) (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) :
    MeasurePreserving (Gauge.cutoffSampleOfOmegaReg hg)
      (Measure.comap Subtype.val P.toMeasure)
      (cutoffSampleLaw (cutoffABKModel P hP nu)).toMeasure := by
  let f := Gauge.cutoffSampleOfOmegaReg (d := d) hg
  let mu : Measure (OmegaReg d gamma) := Measure.comap Subtype.val P.toMeasure
  have hf : Measurable f := measurable_subtype_coe.subtype_mk
  refine ⟨hf, ?_⟩
  let v : CutoffSample d → ShellSequence d := Subtype.val
  have hv := MeasurableEmbedding.subtype_coe (measurableSet_lowerTailGoodSet d)
  have he : v ∘ f = Subtype.val := rfl
  have hmap : Measure.map v (Measure.map f mu) = P.toMeasure := by
    have hv' : Measurable v := hv.measurable
    rw [Measure.map_map hv' hf, he]
    change Measure.map Subtype.val (Measure.comap Subtype.val P.toMeasure) = P.toMeasure
    rw [map_comap_subtype_coe (Model.omegaReg_measurableSet gamma)]
    exact Measure.restrict_eq_self_of_ae_mem
      ((mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).2
        (Model.omegaReg_measure_eq_one P hP))
  have hap := congrArg (Measure.comap v)
    (hmap.trans (map_cutoffSampleLaw_val (cutoffABKModel P hP nu)).symm)
  exact (hv.comap_map _).symm.trans (hap.trans (hv.comap_map _))

private theorem cutoffErrors_ae_eq_diagonal_sup {d : ℕ} [NeZero d] (A : ABKModel d) (m : ℤ) :
    (fun omega => ⨆ L : {L : ℤ // m ≤ L},
      ENNReal.ofReal (fluxCorrectedError A L.1 m (1 / 4) omega)) =ᵐ[(cutoffSampleLaw A).toMeasure]
      fluxCorrectedTwoScaleErrorObservableSup A m m ⟨1 / 4, by norm_num⟩ := by
  have he : ∀ L : {L : ℤ // m ≤ L}, ∀ᵐ omega ∂(cutoffSampleLaw A).toMeasure,
      fluxCorrectedError A L.1 m (1 / 4) omega =
        fluxCorrectedErrorRepresentative A L.1 m ⟨1 / 4, by norm_num⟩ omega :=
    fun L => fluxCorrectedError_ae_eq_representative A L.1 m ⟨1 / 4, by norm_num⟩
  filter_upwards [ae_all_iff.2 he] with omega hw
  refine iSup_congr fun L => congrArg ENNReal.ofReal ((hw L).trans ?_)
  rfl

/-- ABK Lemma 4.14 on the diagonal (m=n), for the literal error and on
the regular shell space. The cutoff supremum is inside the moment. -/
theorem cellprob_recenteredCutoff_error_moment (d : ℕ) [NeZero d]
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m : ℤ),
          let A := cutoffABKModel P hP nu
          (∫⁻ j : OmegaReg d gamma,
            (⨆ L : {L : ℤ // m ≤ L}, ENNReal.ofReal
              (fluxCorrectedError A L.1 m (1 / 4) (Gauge.cutoffSampleOfOmegaReg
                (show 0 < gamma from A.shellPrefix.gamma_pos) j))) ^ (8 * (d : ℝ))
                ∂Measure.comap Subtype.val P.toMeasure) ≤
            ENNReal.ofReal (C * Real.sqrt gamma) ^ (8 * (d : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := Algsuperdiff.Frozen.Section4.bounds_mathcal_E_aL d cstar hcstar
  let g₁ := (C⁻¹) ^ (10 : ℕ)
  let g₂ := (1 / (4 * C ^ 2)) ^ (2 : ℕ)
  let g₃ := (32 * C * (d : ℝ))⁻¹
  let g₀ := min (1 / 32 : ℝ) (min g₁ (min g₂ g₃))
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hg₀ : 0 < g₀ := by dsimp [g₀, g₁, g₂, g₃]; positivity
  refine ⟨g₀, C * Real.sqrt (8 * d) * 4, hg₀, min_le_left _ _, by positivity, ?_⟩
  intro gamma hg hgamma P hP nu m A
  have h₁ : gamma ≤ g₁ := hgamma.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₂ : gamma ≤ g₂ := hgamma.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h₃ : gamma ≤ g₃ := hgamma.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs : C ^ 2 * Real.sqrt gamma ≤ 1 / 4 := by
    have h := Real.sqrt_le_sqrt h₂
    dsimp only [g₂] at h
    rw [Real.sqrt_sq (by positivity)] at h
    calc
      _ ≤ C ^ 2 * (1 / (4 * C ^ 2)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by field_simp
  have hp : (8 : ℝ) * d ≤ C⁻¹ * gamma⁻¹ * (1 / 4) := by
    have hg₃ : 0 < g₃ := by dsimp [g₃]; positivity
    have h := (inv_le_inv₀ hg₃ hg).2 h₃
    rw [show (g₃ : ℝ)⁻¹ = 32 * C * d by simp only [g₃, inv_inv]] at h
    calc
      _ = C⁻¹ * (32 * C * d) * (1 / 4) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hC.le)) (by norm_num)
  let s : {s : ℝ // 0 < s} := ⟨1 / 4, by norm_num⟩
  have hraw := hbound A (cutoffABKModel_cstar P hP nu) h₁ m m le_rfl
    (le_add_of_nonneg_right (inv_nonneg.mpr hg.le))
    s.1 ⟨hs, le_rfl⟩ s.2 (8 * (d : ℝ))
    ⟨by norm_num [s]; exact le_of_eq (by ring), hp⟩
  have hm := cellprob_cutoffSample_measurePreserving hg P hP nu
  have ho := measurable_fluxCorrectedTwoScaleErrorObservableSup A (m := m) (n := m) le_rfl s
  calc
    _ = ∫⁻ omega, fluxCorrectedTwoScaleErrorObservableSup A m m s omega ^ (8 * (d : ℝ))
        ∂(cutoffSampleLaw A).toMeasure := by
      change _ = ∫⁻ omega, fluxCorrectedTwoScaleErrorObservableSup A m m s omega ^ (8 * (d : ℝ))
        ∂(cutoffSampleLaw (cutoffABKModel P hP nu)).toMeasure
      rw [← hm.map_eq, lintegral_map (ho.pow_const (8 * (d : ℝ))) hm.measurable]
      apply lintegral_congr_ae
      filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp (cutoffErrors_ae_eq_diagonal_sup A m)]
        with j hj
      exact congrArg (fun x : ℝ≥0∞ => x ^ (8 * (d : ℝ))) hj
    _ ≤ _ := by
      convert hraw using 1
      dsimp only [s, A, cutoffABKModel]
      simp only [sub_self, mul_zero, Real.sqrt_zero, add_zero]
      norm_num

end SpontaneousStochasticity.Cellprob
