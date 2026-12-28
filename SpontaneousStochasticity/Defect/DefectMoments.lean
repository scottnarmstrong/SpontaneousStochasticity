module

public import SpontaneousStochasticity.Defect.DefectTail
import SpontaneousStochasticity.Defect.DefectMeasurable
import SpontaneousStochasticity.Defect.ExceptionalLp
import SpontaneousStochasticity.Defect.ExceptionalMoment
import SpontaneousStochasticity.Defect.TailPrefactor

/-! # Defect moments and the threshold in the exceptional-event statement -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization (Mat Vec TriadicCube scalarMatrix originCube)
open Homogenization.Book.Ch02 MeasureTheory Grad
open CoarseObservables (relativeCoarseEllipticity)
open scoped ENNReal

/-- The order-two error bound on the exceptional event gives the
L²ᵖ envelope from the Lᵖ ellipticity bound, with factor √2. -/
theorem finiteCutoff_defect_eLpNorm_twice_le {d : ℕ} [NeZero d]
    {P : ProbabilityMeasure (ShellSequence d)} {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (s₀ : {v : ℝ // 0 < v}) (Q : TriadicCube d) {p B : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (hZ : eLpNorm (fun ω => relativeCoarseEllipticity Q (finiteRangeCoeffFamily hκ ν ω)
      (1 / 48) s₀) (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (finiteRangeCoeffFamily hκ ν ω) (scalarMatrix s₀)) (ENNReal.ofReal (2 * p)) P.toMeasure ≤
      ENNReal.ofReal (Real.sqrt (2 * B)) := by
  let F := finiteRangeCoeffFamily hκ ν
  let Z := fun ω => relativeCoarseEllipticity Q (F ω) (1 / 48) s₀
  let η := fun ω => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) (F ω) (scalarMatrix s₀)
  have hZa := finiteCutoff_ellipticity_aestronglyMeasurable hκ ν Q (s := 1 / 48) (by norm_num) s₀
  have hηa := finiteCutoff_defect_aestronglyMeasurable hκ ν Q (s := 1 / 32) (by norm_num) s₀
  let W : ShellSequence d → ℝ := (2 : ℝ) • Z
  have hWa : AEStronglyMeasurable W P.toMeasure := hZa.const_smul _
  have hnorm (ω : ShellSequence d) : ‖η ω‖ ≤ ‖W ω‖ ^ (1 / 2 : ℝ) := by
    have hh := finiteCutoff_defect_sq_le_two_ellipticity Q (F ω) s₀ (s := 1 / 32) (by norm_num)
    have hZ' := finiteCutoff_ellipticity_antitone Q (F ω) s₀
      (t := 1 / 48) (s := 1 / 32) (by norm_num) (by norm_num)
    have hsq : η ω ^ 2 ≤ W ω := hh.trans (mul_le_mul_of_nonneg_left hZ' (by norm_num))
    have hW : 0 ≤ W ω := (sq_nonneg _).trans hsq
    have hηn : 0 ≤ η ω := finiteCutoff_defect_nonneg Q (F ω) (by norm_num) s₀
    rw [Real.norm_of_nonneg hηn, Real.norm_of_nonneg hW, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq hηn]
    exact Real.sqrt_le_sqrt hsq
  have hZ' : eLpNorm W (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (2 * B) := by
    change eLpNorm ((2 : ℝ) • Z) _ _ ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul' le_rfl hZ
  calc
    _ ≤ eLpNorm (fun ω => ‖W ω‖ ^ (1 / 2 : ℝ)) (ENNReal.ofReal (2 * p)) P.toMeasure :=
      eLpNorm_mono_real hηa hnorm
    _ = eLpNorm W (ENNReal.ofReal p) P.toMeasure ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_norm_rpow W hWa (by norm_num : 0 < (1 / 2 : ℝ)),
        ← ENNReal.ofReal_mul (by positivity), show (2 * p) * (1 / 2) = p by ring]
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      exact ENNReal.rpow_le_rpow hZ' (by norm_num)

/-- A sufficiently large gap makes the Step 3 bound smaller than the
prescribed multiple of the final lower rate. -/
theorem finiteCutoff_threshold_of_decay {D e δ : ℝ} (hD : 0 < D) (he : 0 < e) (hδ : 0 < δ) :
    ∃ nδ : ℕ, 4 ≤ nδ ∧ ∀ n : ℕ, nδ ≤ n →
      D * (3 : ℝ) ^ (-e * (n : ℝ)) ≤ δ * (3 : ℝ) ^ (-(e / 2) * (n : ℝ)) := by
  let b := (3 : ℝ) ^ (-(e / 2))
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hb₁ : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ hD) hb₁
  refine ⟨max 4 N, le_max_left _ _, ?_⟩
  intro n hn
  have hNn : N ≤ n := (le_max_right _ _).trans hn
  have hpow : b ^ n ≤ b ^ N := pow_le_pow_of_le_one hb hb₁.le hNn
  have hmain : D * b ^ n ≤ δ := by
    rw [mul_comm D]
    exact (le_div_iff₀ hD).mp (hpow.trans hN.le)
  have heq : b ^ n = (3 : ℝ) ^ (-(e / 2) * (n : ℝ)) :=
    (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3) _ _).symm
  rw [← heq]
  calc
    _ = (D * b ^ n) * b ^ n := by
      rw [heq, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right hmain (pow_nonneg hb n)

end SpontaneousStochasticity.Defect
