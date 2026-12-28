module

public import SpontaneousStochasticity.Holderlocal.TileDepth
public import SpontaneousStochasticity.Interfaces.Common
import Mathlib.Analysis.SpecificLimits.Basic
import all SpontaneousStochasticity.Depth.Domination
import SpontaneousStochasticity.Depth.Measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # The depth moment at a supplied regularity constant -/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalEstimates

open Holderlocal

open Homogenization MeasureTheory Set CutoffRegularity
open scoped ENNReal BigOperators

private theorem lintegral_depth_power_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : Ω → ℕ∞} (hN : Measurable N) (hfinite : ∀ᵐ ω ∂μ, N ω ≠ ⊤)
    {Creg β : ℝ} (hC : 0 < Creg) (hβ : 128 * β * Real.log 3 ≤ Creg / 2)
    (htail : ∀ k : ℕ, μ {ω | (k : ℕ∞) ≤ N ω} ≤
      ENNReal.ofReal (Creg * Real.exp (-Creg * ((k : ℝ) - Creg)))) :
    ∫⁻ ω, (if N ω = ⊤ then ⊤ else ENNReal.ofReal ((3 : ℝ) ^ (β * ((N ω).toNat : ℝ)))) ^
        (128 : ℕ) ∂μ ≤
      ENNReal.ofReal (Creg * Real.exp (Creg ^ 2) / (1 - Real.exp (-Creg / 2))) := by
  let c (k : ℕ) := ENNReal.ofReal (Real.exp ((128 * β * Real.log 3) * (k : ℝ)))
  let H (k : ℕ) (ω : Ω) := {ω | (k : ℕ∞) ≤ N ω}.indicator (fun _ => c k) ω
  have hset (k : ℕ) : MeasurableSet {ω | (k : ℕ∞) ≤ N ω} :=
    hN (Set.to_countable {x : ℕ∞ | (k : ℕ∞) ≤ x}).measurableSet
  have hstep : ∀ᵐ ω ∂μ,
      (if N ω = ⊤ then ⊤ else ENNReal.ofReal ((3 : ℝ) ^ (β * ((N ω).toNat : ℝ)))) ^
          (128 : ℕ) ≤ ∑' k, H k ω := by
    filter_upwards [hfinite] with ω hω
    let k := (N ω).toNat
    have hk : (k : ℕ∞) = N ω := ENat.natCast_toNat hω
    rw [ite_eq_right hω]
    refine le_trans ?_ (ENNReal.le_tsum k)
    dsimp only [H]
    rw [Set.indicator_of_mem (show ω ∈ {w | (k : ℕ∞) ≤ N w} from hk.le),
      ← ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    apply Real.exp_le_exp.mpr
    exact le_of_eq (by dsimp only [k]; push_cast; ring)
  have hH (k : ℕ) : Measurable (H k) := measurable_const.indicator (hset k)
  have hc : 0 < 1 - Real.exp (-Creg / 2) := by
    have he := Real.exp_lt_one_iff.mpr (show -Creg / 2 < 0 by linarith)
    linarith
  calc
    _ ≤ ∫⁻ ω, ∑' k, H k ω ∂μ := lintegral_mono_ae hstep
    _ = ∑' k, c k * μ {ω | (k : ℕ∞) ≤ N ω} := by
      rw [lintegral_tsum (fun k => (hH k).aemeasurable)]
      exact tsum_congr fun k => lintegral_indicator_const (hset k) (c k)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (Creg * Real.exp (Creg ^ 2) * Real.exp (-Creg / 2) ^ k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      refine (mul_le_mul' le_rfl (htail k)).trans ?_
      dsimp only [c]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_nat_mul]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_left_comm, ← Real.exp_add, mul_assoc Creg, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
      have hk := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg k)
      linarith only [hk, show -Creg * ((k : ℝ) - Creg) = -Creg * k + Creg ^ 2 by ring]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one (Real.exp_nonneg _) (by linarith)).mul_left _),
        tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) (by linarith)]
      rfl

variable {d : ℕ} [NeZero d] {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The maximum depth factor in Lemma 4.13 has a bounded 128th moment.
We use the full exponent in the local depth test and reduce the disorder threshold. -/
theorem depth_moment (d : ℕ) [NeZero d] (cstar Creg : ℝ)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ (gamma0 C : ℝ), 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧ 0 < C ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P), gamma ≤ gamma0 →
        ∀ (m : ℤ) (z : Vec d) (nu : {v : ℝ // 0 < v}),
          (∀ᵐ ω ∂P.toMeasure, ∀ k : HolderTiles d m,
            localCutoffDepth hP nu (1 - Creg * Real.sqrt gamma) Creg m m
              (holderTileCenter z k) ω ≠ ⊤) ∧
          ∫⁻ ω, (holderTileDepthFactor hP nu Creg m z ω) ^ (128 : ℕ) ∂P.toMeasure ≤
            ENNReal.ofReal C := by
  obtain ⟨kC, C1, g, _, _, hCreg, hg, hg₃₂, hcap, hreg⟩ := hreg
  have hC : 0 < Creg := zero_lt_one.trans_le hCreg
  let t := (256 * Real.log 3)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  let gamma0 := min g (t ^ 2)
  have hg0 : 0 < gamma0 := lt_min hg (sq_pos_of_pos ht)
  let A := Creg * Real.exp (Creg ^ 2) / (1 - Real.exp (-Creg / 2))
  have hA : 0 < A := by
    apply div_pos (by positivity)
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  refine ⟨gamma0, (3 : ℝ) ^ (2 * d) * A, hg0,
    (min_le_left _ _).trans hg₃₂, ?_, by positivity, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hC.le).trans hcap
  intro gamma P hP hγ m z nu
  have hgpos : 0 < gamma := (CoarseObservables.cutoffABKModel P hP nu).shellPrefix.gamma_pos
  let β := Creg * Real.sqrt gamma
  have hsmall : gamma ≤ g := hγ.trans (min_le_left _ _)
  have hα : 0 < 1 - β := by
    have h := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hC.le).trans hcap
    change β ≤ 1 / 4 at h
    linarith
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hβ : 128 * β * Real.log 3 ≤ Creg / 2 := by
    have h := Real.sqrt_le_sqrt (hγ.trans (min_le_right g (t ^ 2)))
    rw [Real.sqrt_sq ht.le] at h
    dsimp [β]
    calc
      _ = (128 * Creg * Real.log 3) * Real.sqrt gamma := by ring
      _ ≤ (128 * Creg * Real.log 3) * t := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by dsimp [t]; field_simp; norm_num
  let N (k : HolderTiles d m) := localCutoffDepth hP nu (1 - β) Creg m m (holderTileCenter z k)
  have hexp (n : ℕ) : -((1 - (1 - β)) ^ 2 * ((n : ℝ) - Creg)) / (Creg * gamma) =
      -Creg * ((n : ℝ) - Creg) := by
    rw [show 1 - (1 - β) = β by ring]
    dsimp only [β]
    rw [mul_pow, Real.sq_sqrt hgpos.le]
    field_simp
  have hα₁ : 1 - β ≤ 1 := sub_le_self _ (mul_nonneg hC.le (Real.sqrt_nonneg _))
  let X (k : HolderTiles d m) := literalCutoffDepth hP nu C1 (1 - β) kC m (holderTileCenter z k)
  have htile (k : HolderTiles d m) :=
    hreg hP hsmall m (holderTileCenter z k) nu (1 - β) hα le_rfl
  have hdom (k : HolderTiles d m) : ∀ᵐ ω ∂P.toMeasure, N k ω ≤ (X k ω : ℕ∞) := by
    filter_upwards [(htile k).2.2.2.2.2] with ω hω
    obtain ⟨_, hω, htest⟩ := hω
    have hX : 0 < X k ω := by
      classical
      unfold X literalCutoffDepth
      dsimp only
      split <;> omega
    refine Depth.localCutoffDepth_le_of_global_tests hP nu hα₁ hC.le
      m m (holderTileCenter z k) hgpos ⟨ω, hω⟩ (X k ω) hX ?_
    intro Q V s sign g hg u hu
    exact htest sign (some m) (fun l hl => by
      have he : l = m := Option.some.inj (Option.mem_def.mp hl).symm
      exact he ▸ le_rfl) g hg u hu V (Or.inl rfl)
  have hmeas (k : HolderTiles d m) : Measurable (N k) :=
    (Depth.measurable_localCutoffDepth hP nu hα hα₁ hC.le m m (holderTileCenter z k)).mono
      (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hfin (k : HolderTiles d m) : ∀ᵐ ω ∂P.toMeasure, N k ω ≠ ⊤ :=
    (hdom k).mono (fun ω hω => ne_top_of_le_ne_top (ENat.natCast_ne_top _) hω)
  let F (k : HolderTiles d m) (ω : ShellSequence d) : ℝ≥0∞ :=
    if N k ω = ⊤ then ⊤ else ENNReal.ofReal ((3 : ℝ) ^ (β * ((N k ω).toNat : ℝ)))
  have hFm (k : HolderTiles d m) : Measurable (F k) :=
    (Measurable.of_discrete (f := fun n : ℕ∞ =>
      if n = ⊤ then ⊤ else ENNReal.ofReal ((3 : ℝ) ^ (β * (n.toNat : ℝ))))).comp (hmeas k)
  have hbound (k : HolderTiles d m) : ∫⁻ ω, F k ω ^ (128 : ℕ) ∂P.toMeasure ≤ ENNReal.ofReal A :=
    lintegral_depth_power_le (hmeas k) (hfin k) hC hβ (fun n => by
      have h := Depth.localCutoffDepth_tail_of_ae_le hP nu (1 - β) Creg m m
        (holderTileCenter z k) (X k) (hdom k) (htile k).2.2.2.2.1 n
      rw [hexp] at h
      exact h)
  refine ⟨ae_all_iff.mpr hfin, ?_⟩
  classical
  have hne : Nonempty (HolderTiles d m) := Fintype.card_pos_iff.mp
    (by rw [holderTiles_card]; positivity)
  calc
    _ ≤ ∫⁻ ω, ∑ k : HolderTiles d m, F k ω ^ (128 : ℕ) ∂P.toMeasure := by
      apply lintegral_mono
      intro ω
      change (⨆ k : HolderTiles d m, F k ω) ^ (128 : ℕ) ≤ _
      obtain ⟨k, hk⟩ := Finite.ciSup_mem (fun k : HolderTiles d m => F k ω)
      rw [← hk]
      exact Finset.single_le_sum (f := fun i : HolderTiles d m => F i ω ^ (128 : ℕ))
        (fun _ _ => zero_le) (Finset.mem_univ k)
    _ = ∑ k : HolderTiles d m, ∫⁻ ω, F k ω ^ (128 : ℕ) ∂P.toMeasure :=
      lintegral_finsetSum _ (fun k _ => (hFm k).pow_const _)
    _ ≤ ∑ _k : HolderTiles d m, ENNReal.ofReal A := Finset.sum_le_sum (fun k _ => hbound k)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, holderTiles_card, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity)]
      simp

end SpontaneousStochasticity.BlockExpansion.LocalEstimates
