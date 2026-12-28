module

public import Algsuperdiff.Section4.Provider.Regularity.RootAssemblyParameters
import Algsuperdiff.Section4.Provider.Regularity.RootClauseBFinalRegime
import Algsuperdiff.Section4.Provider.Regularity.StepFourBoundaryJoinDatumSplitErrorWeighted
import Algsuperdiff.Frozen.Section4.MinimalScaleSeparation

/-! # The constant selection

The ABK numerical data are obtained before the realized model. The integer
and upper tolerance bounds of Step 1 use explicit formulas.
-/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Algsuperdiff.Section4.Provider.Regularity

/-- Numerical data of the first step, before selecting either the model or the Hölder
exponent. The index floor from the proof can be included in the one-step index
threshold since its estimates hold at every larger index. -/
theorem cutoff_stepOne_numerical (d : ℕ) [NeZero d] (kFloor : ℕ) :
    ∃ (k0 kC : ℕ) (Cex Cm δ0 : ℝ),
      kFloor ≤ k0 ∧ 11 ≤ k0 ∧
      kC = max k0 ⌈4 * Real.logb 3 (2 * Cex)⌉₊ ∧
      0 < Cex ∧ 0 < Cm ∧ 0 < δ0 ∧
      δ0 ≤ Cex⁻¹ * stepOneS ^ (6 : ℕ) ∧
      Cex * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (kC : ℝ)) * stepOneS ^ (-(3 : ℝ)) *
        Real.sqrt δ0 ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ (-(kC : ℝ) / 4) := by
  obtain ⟨C, _, _, hC, _, _, k0, _, _⟩ :=
    excessDecay_stepFour_slot_allCentres_datumSplit_errorWeighted d (NeZero.ne d)
  obtain ⟨Cm, hCm, _⟩ := Algsuperdiff.Frozen.Section4.minimal_scale_separation d
  let k₀ := max k0 (max kFloor 11)
  let kC := max k₀ ⌈4 * Real.logb 3 (2 * C)⌉₊
  let B := C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (kC : ℝ)) * stepOneS ^ (-(3 : ℝ))
  let T := (1 / 2 : ℝ) * (3 : ℝ) ^ (-(kC : ℝ) / 4)
  have hB : 0 < B := mul_pos
    (mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _))
    (Real.rpow_pos_of_pos stepOneS_pos _)
  have hT : 0 < T := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hD : 0 < T / B := div_pos hT hB
  let δ0 := min (C⁻¹ * stepOneS ^ (6 : ℕ)) ((T / B) ^ 2)
  refine ⟨k₀, kC, C, Cm, δ0, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), rfl, hC, hCm,
    lt_min (mul_pos (inv_pos.mpr hC) (pow_pos stepOneS_pos _)) (sq_pos_of_pos hD),
    min_le_left _ _, ?_⟩
  have hd := Real.sqrt_le_sqrt (min_le_right (C⁻¹ * stepOneS ^ (6 : ℕ)) ((T / B) ^ 2))
  rw [Real.sqrt_sq hD.le] at hd
  calc
    B * Real.sqrt δ0 ≤ B * (T / B) := mul_le_mul_of_nonneg_left hd hB.le
    _ = T := mul_div_cancel₀ _ hB.ne'

/-- The dimensional coefficient of the lower tolerance requirement of Step 1. -/
@[expose] noncomputable def cutoffStepOneAlphaCoeff (Cm : ℝ) : ℝ :=
  (Real.sqrt ((Cm⁻¹) ^ (10 : ℕ) * stepOneSEighth ^ (9 : ℕ)))⁻¹

/-- The final disorder threshold supplies the minimal-scale and logarithmic
gates of Step 1. The lower tolerance bound is read from the exponent range. -/
theorem cutoff_stepOne_admitted {Cm cstar C1 Creg δ0 : ℝ}
    (hCm : 0 < Cm) (hcs : 0 < cstar) (hC1 : 2 ≤ C1)
    (hδ0 : 0 < δ0) (hfloor : δ0⁻¹ ≤ C1) (hCreg : 1 ≤ Creg)
    (hreg : cutoffStepOneAlphaCoeff Cm * C1 / cstar ≤ Creg) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      ∀ gamma alpha : ℝ, 0 < gamma → gamma ≤ gamma0 →
        0 < alpha → alpha ≤ 1 - Creg * Real.sqrt gamma →
          let δ := stepOneDelta C1 alpha
          δ ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ δ ≤ δ0 ∧
          (Creg / C1) * Real.sqrt gamma ≤ δ ∧
          cutoffStepOneAlphaCoeff Cm * cstar⁻¹ * Real.sqrt gamma ≤ δ ∧
          gamma ≤ (Cm⁻¹) ^ (10 : ℕ) *
            min (cstar ^ (10 : ℕ)) (δ ^ (2 : ℕ) * cstar ^ (2 : ℕ) * stepOneSEighth ^ (9 : ℕ)) ∧
          8 * gamma ≤ stepOneSEighth ∧
          gamma * |Real.log gamma| ^ (2 : ℕ) ≤
            Real.rpow stepOneSEighth (3 / 2 : ℝ) * cstar ^ (2 : ℕ) * stepOneEp δ := by
  have hC1p : 0 < C1 := by linarith only [hC1]
  have hCp : 0 < Creg := zero_lt_one.trans_le hCreg
  let B := rootClauseBGateEp cstar C1 Creg
  have hB : 0 < B := rootClauseBGateEp_pos hcs hC1p hCp
  let D := (4 * Creg)⁻¹
  have hD : 0 < D := inv_pos.mpr (mul_pos (by norm_num) hCp)
  let g0 := min (1 / 256 : ℝ) (min ((Cm⁻¹) ^ (10 : ℕ) * cstar ^ (10 : ℕ))
    (min ((B / 64) ^ (2 : ℕ)) (D ^ (2 : ℕ))))
  have hg0 : 0 < g0 := lt_min (by norm_num)
    (lt_min (mul_pos (pow_pos (inv_pos.mpr hCm) _) (pow_pos hcs _))
      (lt_min (sq_pos_of_pos (div_pos hB (by norm_num))) (sq_pos_of_pos hD)))
  have hcap : Creg * Real.sqrt g0 ≤ 1 / 4 := by
    have hg : g0 ≤ D ^ (2 : ℕ) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh := Real.sqrt_le_sqrt hg
    rw [Real.sqrt_sq hD.le] at hh
    refine (mul_le_mul_of_nonneg_left hh hCp.le).trans_eq ?_
    dsimp only [D]
    field_simp
  refine ⟨g0, hg0, hcap, ?_⟩
  intro gamma alpha hg hgamma hα hα1 δ
  have hgam256 : gamma ≤ 1 / 256 := hgamma.trans (min_le_left _ _)
  have hgam1 : gamma ≤ 1 := by linarith only [hgam256]
  have hαlt : alpha < 1 := by
    have := mul_pos hCp (Real.sqrt_pos.mpr hg)
    linarith only [this, hα1]
  have hδ := stepOneDelta_mem hC1 hα hαlt
  have hupper : δ ≤ δ0 := by
    calc
      δ ≤ C1⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith only [hα]) (inv_nonneg.mpr hC1p.le)
      _ = C1⁻¹ := mul_one _
      _ ≤ δ0⁻¹⁻¹ := inv_anti₀ (inv_pos.mpr hδ0) hfloor
      _ = δ0 := inv_inv _
  have hlower : (Creg / C1) * Real.sqrt gamma ≤ δ := by
    change _ ≤ C1⁻¹ * (1 - alpha)
    rw [div_eq_mul_inv, mul_comm Creg C1⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hα1]) (inv_nonneg.mpr hC1p.le)
  have hsep : cutoffStepOneAlphaCoeff Cm * cstar⁻¹ * Real.sqrt gamma ≤ δ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) hlower
    apply (le_div_iff₀ hC1p).mpr
    rw [div_eq_mul_inv] at hreg
    simpa only [mul_assoc, mul_comm cstar⁻¹ C1] using hreg
  have hfree : gamma ≤ Cm⁻¹ ^ (10 : ℕ) * cstar ^ (10 : ℕ) :=
    hgamma.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδgate : gamma ≤ Cm⁻¹ ^ (10 : ℕ) *
      (δ ^ (2 : ℕ) * cstar ^ (2 : ℕ) * stepOneSEighth ^ (9 : ℕ)) := by
    let A := Real.sqrt ((Cm⁻¹) ^ (10 : ℕ) * stepOneSEighth ^ (9 : ℕ))
    have hA0 : 0 ≤ (Cm⁻¹) ^ (10 : ℕ) * stepOneSEighth ^ (9 : ℕ) :=
      (mul_pos (pow_pos (inv_pos.mpr hCm) _) (pow_pos stepOneSEighth_pos _)).le
    have hA : 0 < A := Real.sqrt_pos.mpr
      (mul_pos (pow_pos (inv_pos.mpr hCm) _) (pow_pos stepOneSEighth_pos _))
    have hm := mul_le_mul_of_nonneg_left hsep (mul_nonneg hA.le hcs.le)
    change A * cstar * (A⁻¹ * cstar⁻¹ * Real.sqrt gamma) ≤ A * cstar * δ at hm
    have he : A * cstar * (A⁻¹ * cstar⁻¹ * Real.sqrt gamma) = Real.sqrt gamma := by
      field_simp
    rw [he] at hm
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
    rw [Real.sq_sqrt hg.le, mul_pow, mul_pow, show A ^ 2 =
      (Cm⁻¹) ^ (10 : ℕ) * stepOneSEighth ^ (9 : ℕ) from Real.sq_sqrt hA0] at hs
    convert hs using 1
    ring
  have hlog := gamma_log_sq_le_rpow_quarter hg hgam1 hB
    (hgamma.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have heps := stepOneEp_ge_rpow_quarter hC1p hCp hg hα1
  refine ⟨hδ, hupper, hlower, hsep, ?_, ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ (pow_nonneg (inv_nonneg.mpr hCm.le) _)]
    exact le_min hfree hδgate
  · rw [stepOneSEighth_eq]
    linarith only [hgam256]
  · refine hlog.trans ?_
    have hcoef : 0 ≤ Real.rpow stepOneSEighth (3 / 2 : ℝ) * cstar ^ (2 : ℕ) :=
      mul_nonneg (Real.rpow_nonneg stepOneSEighth_pos.le _) (sq_nonneg _)
    change (Real.rpow stepOneSEighth _ * cstar ^ (2 : ℕ) *
      (stepOneSEighth * Real.sqrt (C1⁻¹ * Creg))) * gamma ^ (1 / 4 : ℝ) ≤ _
    rw [mul_assoc (Real.rpow _ _ * _)]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using heps) hcoef

end SpontaneousStochasticity.CutoffRegularity
