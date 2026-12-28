module

public import SpontaneousStochasticity.Defect.AnnealedTrace
import SpontaneousStochasticity.Defect.TailConcentration
import Homogenization.Book.Ch04.Theorems.ConcentrationAEMeasurable

/-! # Concentration of the truncated defect on the intermediate tiles -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.IndependentSums MeasureTheory
open Grad

/-- The probability bound before selecting the intermediate scale.
The exponent uses the exact number of intermediate tiles and the square of
the deviation threshold. -/
theorem finiteCutoff_truncated_defect_tail {d : ℕ} [NeZero d] {M : ℝ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
        {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
        (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
        (ν : {v : ℝ // 0 < v}) (Q : TriadicCube d) (j : ℕ),
        r ≤ Q.scale - (j : ℤ) →
        ∀ {α : ℝ},
          let μ := shellSkewCoeffLaw P ν hκ
          let s := shellEffectiveConductivity μ
          let t := Q.scale - (j : ℤ)
          let D := fun R ω => min
            (Book.Ch02.normalizedBlockResponseMax R (finiteRangeCoeffFamily hκ ν ω) (scalarMatrix s))
            (2 * M)
          P.toMeasure.real {ω | 2 * (d : ℝ) * shellMeanDefect μ t + (3 : ℝ) ^ (-α * ((t - r : ℤ) : ℝ)) <
            descendantsAverage Q j (fun R => D R ω)} ≤
            Real.exp 1 * Real.exp (-c * (3 : ℝ) ^ ((d : ℝ) * (j : ℝ) - 2 * α * ((t - r : ℤ) : ℝ))) := by
  obtain ⟨B, hB, htail⟩ := finiteCutoff_colored_average_tail (d := d) (σ := 2)
    (by norm_num) le_rfl (show 0 < 2 * M by positivity)
  refine ⟨(B ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hB), ?_⟩
  intro γ cstar P hP κ r hκ ν Q j hr α μ s t D
  let T := descendantsAtDepth Q j
  let u := (3 : ℝ) ^ (-α * ((t - r : ℤ) : ℝ))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ht (R : TriadicCube d) (hR : R ∈ T) : R.scale = t :=
    scale_eq_sub_of_mem_descendantsAtDepth hR
  have hs : 0 < s := (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).1
  have hD (R : TriadicCube d) (ω : ShellSequence d) : 0 ≤ D R ω :=
    le_min (Book.Ch02.normalizedBlockResponseMax_nonneg R (finiteRangeCoeffFamily hκ ν ω) _)
      (by positivity)
  have hlocal (R : TriadicCube d) :
      ∃ Y : ShellSequence d → ℝ,
        @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet R)) _ Y ∧ D R =ᵐ[P.toMeasure] Y := by
    obtain ⟨Y, hY, he⟩ := finiteCutoff_exists_local_defect hκ ν R ⟨s, hs⟩
    exact ⟨fun ω => min (Y ω) (2 * M), hY.min measurable_const,
      he.mono (fun ω hw => congrArg (fun x : ℝ => min x (2 * M)) hw)⟩
  have hΓ (R : TriadicCube d) : IsBigO P.toMeasure (gammaSigma 2) (D R) (2 * M) := by
    apply IsBigO.of_abs_le (X := fun _ => 2 * M)
    · apply Book.Ch04.isBigO_gammaSigma_const_of_abs_le (by positivity)
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * M)]
    · intro ω
      rw [abs_of_nonneg (hD R ω), abs_of_nonneg (by positivity : 0 ≤ 2 * M)]
      exact min_le_right _ _
  have hm (R : TriadicCube d) (hR : R ∈ T) : ∫ ω, D R ω ∂P.toMeasure ≤
      2 * (d : ℝ) * shellMeanDefect μ t := by
    obtain ⟨hi, hmi⟩ := finiteCutoff_integral_cube_defect_le hP hκ ν R
    obtain ⟨Y, hY, he⟩ := hlocal R
    have hres : Measurable (fun (ω : ShellSequence d) (x : cubeSet R) => κ ω x.1) :=
      Measurable.of_eval (fun x => (measurable_pi_apply x.1).comp hκ.1)
    have hYm : Measurable Y := hY.mono hres.comap_le le_rfl
    have hc : Integrable (D R) P.toMeasure := (integrable_const (2 * M)).mono'
      (hYm.aestronglyMeasurable.congr he.symm) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hD R ω)]
        exact min_le_right _ _)
    rw [ht R hR] at hmi
    exact (integral_mono hc hi (fun _ => min_le_left _ _)).trans hmi
  have hprob := htail hκ hr T ht (descendantsAtDepth_nonempty Q j) D
    (fun R _ => hlocal R) (fun R _ => hΓ R) hu hm
  change _ ≤ _
  refine hprob.trans_eq ?_
  congr 2
  rw [Real.rpow_two, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hcard : (T.card : ℝ) = (3 : ℝ) ^ ((d : ℝ) * (j : ℝ)) := by
    dsimp only [T]
    rw [descendantsAtDepth_card, ← pow_mul, Nat.cast_pow, ← Real.rpow_natCast,
      Nat.cast_mul, Nat.cast_ofNat]
  have hu2 : u ^ 2 = (3 : ℝ) ^ (-2 * α * ((t - r : ℤ) : ℝ)) := by
    dsimp only [u]
    rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  rw [hcard, hu2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  have hsum : -2 * α * ((t - r : ℤ) : ℝ) + (d : ℝ) * (j : ℝ) =
      (d : ℝ) * (j : ℝ) - 2 * α * ((t - r : ℤ) : ℝ) := by ring
  rw [hsum, div_eq_mul_inv]
  ring

end SpontaneousStochasticity.Defect
