module

public import SpontaneousStochasticity.Deductions.InterfacesSteps
public import SpontaneousStochasticity.Deductions.Defect.Decay
import all SpontaneousStochasticity.Deductions.InterfacesSteps
import SpontaneousStochasticity.Defect.Transpose
import SpontaneousStochasticity.Fixed.CutoffAdmission

/-! # Decay of the defect of the retained cutoff coefficient -/

public section

namespace SpontaneousStochasticity.Deductions.Defect

open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad Blocks
open Algsuperdiff.Frozen.Assumptions (ShellField)
open CoarseObservables (relativeCoarseEllipticity)
open SpontaneousStochasticity.Defect
open scoped ENNReal

private theorem all_gaps_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} {c C k : ℝ} (hc : 0 < c)
    (N : ℕ) (h : (N : ℝ) ≤ k →
      μ.real E ≤ C * Real.exp (-c * (3 : ℝ) ^ (c * k))) :
    μ E ≤ ENNReal.ofReal
      (max C (Real.exp (c * (3 : ℝ) ^ (c * (N : ℝ)))) * Real.exp (-c * (3 : ℝ) ^ (c * k))) := by
  rw [← ofReal_measureReal (measure_ne_top μ E)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hk : (N : ℝ) ≤ k
  · exact (h hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hpow : (3 : ℝ) ^ (c * k) ≤ (3 : ℝ) ^ (c * (N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (le_of_not_ge hk) hc.le)
    refine measureReal_le_one.trans ?_
    have h := mul_le_mul_of_nonneg_right (le_max_right C (Real.exp (c * (3 : ℝ) ^ (c * (N : ℝ)))))
      (Real.exp_pos (-c * (3 : ℝ) ^ (c * k))).le
    refine le_trans ?_ h
    rw [← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hpow hc.le]

/-- Proposition 4.8. The retained cutoff and its transpose have uniformly
bounded ellipticity moments, a decaying defect, and a stretched-exponential
exceptional probability on every translated cube above or at the cutoff. -/
theorem defect : defectStmt := by
  intro d _ _ cstar hcstar
  obtain ⟨A, hA, hadmission⟩ := Fixed.exists_fixed_cutoff_admission d cstar hcstar
  obtain ⟨c, α, B, hc, _, hα, hα', hB, Cp, hCp, N, hdecay⟩ :=
    fixedCutoff_decay_with_rate (d := d) hA (by norm_num : (1 : ℝ) ≤ 4)
  obtain ⟨γ₀, hg₀, hg₃₂, hclass⟩ := hadmission c hc
  let D (δ : ℝ) := max B (Real.exp (c * (3 : ℝ) ^ (c * (N δ : ℝ))))
  refine ⟨⟨γ₀, hg₀, hg₃₂⟩, ⟨α, hα, hα'⟩, Cp, fun _ => c, D, hCp,
    fun _ _ => ⟨hc, hB.trans_le (le_max_left _ _)⟩, ?_⟩
  intro γ hγ hsmall P hP r ν adjoint n hr z hκ a σ Z η k rate
  have H := hdecay hP hκ ν (hclass γ hγ hsmall P hP ν r).1 n hr z
  let μ := shellSkewCoeffLaw P ν hκ
  let s : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity μ,
    (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).1⟩
  have hs : s = σ := Subtype.ext (retainedCutoff_shellEffectiveConductivity_eq hP r ν)
  let F := fun ω => finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω)
  let Z₀ := fun (t : {v : ℝ // 0 < v}) ω =>
    relativeCoarseEllipticity (originCube d n) (F ω) (1 / 32) t
  let η₀ := fun t => Interfaces.Defect.fixedCutoffDefect (finiteRangeCoeffFamily hκ ν) t n z
  have hObs : Z = Z₀ σ ∧ η = η₀ σ := by
    cases adjoint
    · exact ⟨rfl, rfl⟩
    · constructor <;> funext ω
      · exact (finiteCutoff_sample_gauges_neg hκ ν (originCube d n) (1 / 32) σ
          (ShellField.translateSequence z ω)).1
      · exact (finiteCutoff_sample_gauges_neg hκ ν (originCube d n) (1 / 32) σ
          (ShellField.translateSequence z ω)).2
  have hmom := H.2.1
  have htail := H.2.2.1
  change (∀ p : ℝ, 1 ≤ p →
    eLpNorm (Z₀ s) (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (Cp p) ∧
    eLpNorm (η₀ s) (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (Cp p * rate)) at hmom
  change (∀ δ : ℝ, 0 < δ → r + (N δ : ℤ) ≤ n →
    P.toMeasure.real {ω | δ * rate < η₀ s ω} ≤
      B * Real.exp (-c * (3 : ℝ) ^ (c * k))) at htail
  rw [hs, ← hObs.1, ← hObs.2] at hmom
  rw [hs, ← hObs.2] at htail
  refine ⟨hmom, fun δ hδ => ?_⟩
  apply all_gaps_tail hc (N δ)
  intro hN
  apply htail δ hδ
  change (N δ : ℝ) ≤ ((n - r : ℤ) : ℝ) at hN
  have hN' : (N δ : ℤ) ≤ n - r := by exact_mod_cast hN
  omega

end SpontaneousStochasticity.Deductions.Defect
