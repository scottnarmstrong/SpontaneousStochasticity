module

public import SpontaneousStochasticity.Composite.BlockTileMoments
import SpontaneousStochasticity.Blocks.Maxima
import Homogenization.Book.Ch04.Theorems.WidetildeTheta
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # The finite maximum of the base-tile majorants -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.BadEvents
open Homogenization Homogenization.Book Homogenization.Book.Ch02 MeasureTheory
open SpontaneousStochasticity.Blocks SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

private theorem max_moment_of_log_card {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Finset ι} (hT : T.Nonempty)
    {Y : ι → Ω → ℝ} (hY : ∀ i ∈ T, ∀ ω, 0 ≤ Y i ω) {p : ℝ} (hp : 1 ≤ p)
    {A : ℝ} (h : ∀ i ∈ T, eLpNorm (Y i) (ENNReal.ofReal (p + Real.log (T.card : ℝ))) μ ≤ ENNReal.ofReal A) :
    eLpNorm (fun ω => finsetSupReal T (fun i => Y i ω)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (Real.exp 1 * A) := by
  classical
  let r := ENNReal.ofReal (p + Real.log (T.card : ℝ))
  have hM (i : ι) (hi : i ∈ T) : AEMeasurable (ENNReal.ofReal ∘ Y i) μ := by
    have hm : MemLp (Y i) r μ := memLp_iff.mpr ((h i hi).trans_lt ENNReal.ofReal_lt_top)
    exact ENNReal.measurable_ofReal.comp_aemeasurable hm.aestronglyMeasurable.aemeasurable
  let Z := fun i => if hi : i ∈ T then (hM i hi).mk _ else fun _ => 0
  have hmZ (i : ι) (hi : i ∈ T) : Measurable (Z i) := by
    rw [show Z i = (hM i hi).mk (ENNReal.ofReal ∘ Y i) by simp only [Z, dite_eq_left hi]]
    exact (hM i hi).measurable_mk
  have heZ (i : ι) (hi : i ∈ T) : (ENNReal.ofReal ∘ Y i) =ᵐ[μ] Z i := by
    simpa only [Z, dite_eq_left hi] using (hM i hi).ae_eq_mk
  have he : (ENNReal.ofReal ∘ fun ω => finsetSupReal T (fun i => Y i ω)) =ᵐ[μ]
      fun ω => T.sup (fun i => Z i ω) := by
    filter_upwards [T.eventually_all.mpr heZ] with ω hω
    change ENNReal.ofReal (finsetSupReal T _) = _
    rw [Ch04.RestrictionLawCarrier.finsetSupReal_eq_sup' T hT]
    apply le_antisymm
    · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hT (fun i => Y i ω)
      rw [he, show ENNReal.ofReal (Y i ω) = Z i ω from hω i hi]
      exact Finset.le_sup (f := fun i => Z i ω) hi
    · apply Finset.sup_le
      intro i hi
      rw [← hω i hi]
      exact ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun i => Y i ω) hi)
  have hnn : ∀ ω, 0 ≤ finsetSupReal T (fun i => Y i ω) :=
    fun ω => finsetSupReal_nonneg T _ (fun i hi => hY i hi ω)
  rw [← eLpNorm_ofReal _ (Filter.Eventually.of_forall hnn), eLpNorm_congr_ae he]
  refine (eLpNorm_finset_sup_le_of_log_card hT hmZ hp).trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ?_ _
  apply Finset.sup_le
  intro i hi
  rw [← eLpNorm_congr_ae (heZ i hi), eLpNorm_ofReal _ (Filter.Eventually.of_forall (hY i hi))]
  exact h i hi

/-- The order-p bound is uniform over the number of tiles
(3^{dh}) in the source block. -/
theorem composite_block_max_majorant_moment {d : ℕ} (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
        (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) (Q : TriadicCube d)
        (h : ℕ), 1 ≤ h → (h : ℝ) * Real.sqrt γ ≤ 1 →
        ∀ (h₀ : ℤ), 0 ≤ h₀ → h₀ < (h : ℤ) → ∀ p : ℝ, 1 ≤ p →
          let m := Q.scale - (h : ℤ)
          let M := cutoffABKModel P hP ν
          let S := Annealed.sigmaBar M m
          let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m
          let B := fun ω : Cutoff.CutoffSample d =>
            ShellField.scale S.1⁻¹ (Provider.Stream.shellIncrement ω.1 (m + h₀) (m + (h : ℤ)))
          let F := fun W ω => blockDefectMajorant
            (blockDerivativeSize W.scale (cubeBasePoint W) (B ω))
            (S.1 * (lambdaSq W (1 / 512) (.finite 2) (a ω))⁻¹)
            (S.1⁻¹ * LambdaSq W (1 / 512) (.finite 2) (a ω))
            (skewSupNorm (openCubeSet W) (B ω))
          eLpNorm (fun ω => finsetSupReal (descendantsAtScale Q m) (fun W => F W ω))
            (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤ ENNReal.ofReal (C * p ^ 4) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γ₀, C, hg₀, hγ₃₂, hC, hbound⟩ := composite_block_tile_majorant_moment hd cstar hcstar
  refine ⟨γ₀, Real.exp 1 * C, hg₀, hγ₃₂, mul_pos (Real.exp_pos _) hC, ?_⟩
  intro γ hg hsmall P hP ν Q h hh hhs h₀ hh₀ hh₁ p hp m M S a B F
  let T := descendantsAtScale Q m
  have hm : m ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg h)
  have ht : T.Nonempty := descendantsAtScale_nonempty Q hm
  have hcard : T.card = 3 ^ (d * h) := by
    dsimp only [T]
    rw [descendantsAtScale_eq_descendantsAtDepth Q hm,
      show (Q.scale - m).toNat = h by dsimp only [m]; omega, descendantsAtDepth_card, pow_mul]
  have hlog : Real.log (T.card : ℝ) = (d : ℝ) * (h : ℝ) * Real.log 3 := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
  have hr : 1 ≤ p + Real.log (T.card : ℝ) := hp.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  rw [mul_assoc]
  refine max_moment_of_log_card ht (Y := F) ?_ hp ?_
  · intro W _ ω
    have hD := composite_blockDerivativeSize_nonneg W (B ω)
    have hL : 0 ≤ S.1 * (lambdaSq W (1 / 512) (.finite 2) (a ω))⁻¹ :=
      mul_nonneg S.2.le (inv_nonneg.mpr (lambdaSq_nonneg W (a ω) (by norm_num) (by norm_num)))
    have hU : 0 ≤ S.1⁻¹ * LambdaSq W (1 / 512) (.finite 2) (a ω) :=
      mul_nonneg (inv_nonneg.mpr S.2.le) (LambdaSq_nonneg W (a ω) (by norm_num) (by norm_num))
    dsimp only [F, blockDefectMajorant]
    positivity
  · intro W hW
    refine hbound γ hg hsmall P hP ν m h hh hhs h₀ hh₀ hh₁ p _ hp hr ?_ W
      (descendant_scale_eq_of_mem_descendantsAtScale hW)
    rw [← hlog]
    linarith only [hr]

end SpontaneousStochasticity.Composite
