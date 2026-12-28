module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.LocalPairing.Score
import SpontaneousStochasticity.BlockExpansion.LocalPairing.Objective
import SpontaneousStochasticity.Pairing.Law
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The law, uniform fourth moment and homogeneity of the local pairing -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open Homogenization MeasureTheory Pairing PairingScaling CoarseObservables
open Algsuperdiff.Section3
open scoped ENNReal

namespace LocalPairing

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem fourth_bound {K B : ℝ} (hK : 0 < K) (hB : 0 < B)
    {Z : ShellSequence d → ℝ} {X : ShellSequence d → ℝ≥0∞}
    (hZ : Moment P 16 B Z)
    (hx : ∀ᵐ ω ∂P.toMeasure, X ω ≤ ENNReal.ofReal K * ‖Z ω‖ₑ ^ 4) :
    (∫⁻ ω, X ω ^ 4 ∂P.toMeasure) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (K * B ^ 4) := by
  have hm := (memLp_iff.mpr (hZ.trans_lt ENNReal.ofReal_lt_top)).aestronglyMeasurable
  unfold Moment at hZ
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness) hm,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 16)] at hZ
  have hpow : ∀ᵐ ω ∂P.toMeasure, X ω ^ 4 ≤ ENNReal.ofReal K ^ 4 * ‖Z ω‖ₑ ^ (16 : ℝ) := by
    filter_upwards [hx] with ω h
    refine (pow_le_pow_left' h 4).trans_eq ?_
    rw [mul_pow, ← pow_mul, ← ENNReal.rpow_natCast]
    norm_num
  refine (ENNReal.rpow_le_rpow (lintegral_mono_ae hpow) (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4),
    ENNReal.ofReal_mul hK.le, ENNReal.ofReal_pow hB.le]
  have hroot (x : ℝ≥0∞) : (x ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hsplit (x : ℝ≥0∞) : x ^ (1 / 4 : ℝ) = (x ^ (1 / 16 : ℝ)) ^ (4 : ℕ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hroot, hsplit]
  exact mul_le_mul_right (pow_le_pow_left' hZ 4) _

/-- On one regular sample the homogeneity inequality holds for all finite
pairs, including those with zero size, and every compactly supported test. -/
private theorem scaling (hP : ShellLaw d γ cstar P) (hγ : 0 < γ) (R : ℝ)
    (hβ₀ : 0 ≤ R * Real.sqrt γ) (hβ : R * Real.sqrt γ < 1 / 2)
    (r : ℤ) (ν : Set.Ioi (0 : ℝ)) (z : Vec d) (ω : OmegaReg d γ) :
    let U := cube z (r + 1)
    let Q := cube z r
    let β := R * Real.sqrt γ
    let s := (effectiveDiffusivity P hP r ν : ℝ)
    ∀ (u v : H1Function U) (F G : Vec d → Vec d) (φ : Vec d → ℝ),
      PairAt (coeff ν r false ω.1) r β s u F → PairAt (coeff ν r true ω.1) r β s v G →
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      IntegrableOn (fun x => φ x * vecDot (u.grad x) (v.grad x)) Q ∧
      ENNReal.ofReal |ν.1 * volumeAverage Q (fun x => φ x * vecDot (u.grad x) (v.grad x))| ≤
        pairingTestSize r φ * ENNReal.ofReal s * holderPairNorm r β s U u.toFun F *
        holderPairNorm r β s U v.toFun G * localPairingRandomScore hP R r ν z ω.1 := by
  intro U Q β s u v F G φ hu hv hφ hc ht
  refine ⟨integrable_test u v hφ.continuous hc, ENNReal.ofReal_le_of_le_toReal ?_⟩
  let κ := Cutoff.cutoff r (Gauge.cutoffSampleOfOmegaReg hγ ω)
  have he (adj : Bool) : coeff ν r adj ω.1 =
      fun x => ν.1 • (1 : Mat d) + if adj then -κ x else κ x := by
    funext x
    unfold coeff signedSkew
    rw [Blocks.retainedShellSum_eq_abk_cutoff hγ ω]
  obtain ⟨hu, hF, hA, hf⟩ := hu
  obtain ⟨hv, hG, hB, hg⟩ := hv
  rw [he false] at hf
  rw [he true] at hg
  have hs : 0 < s := (effectiveDiffusivity P hP r ν).2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le, volumeAverage, ← mul_assoc]
  exact abs_cutoff_pairing_le hP R hβ₀ hβ ν r z ω u v F G φ hu hv hF hG hf hg hφ hc ht hA hB

end LocalPairing

open LocalPairing

/-- Lemma 4.16. The local pairing depends only on the lower shells in the
outer cube, translates with the sample, and has uniformly bounded fourth
moment norm. It bounds all forward and adjoint pairs by homogeneity. -/
theorem pairing (hfields : cutoffFieldsStmt) (hc : cutoffCaccioppoliStmt) : pairingStmt := by
  intro d cstar hcstar hd
  let : NeZero d := ⟨by omega⟩
  intro R hR
  obtain ⟨_, _, δ, _, _, hR₁, hδ, _, hRδ, _⟩ := hR
  have hR₀ : 0 ≤ R := zero_le_one.trans hR₁
  obtain ⟨A, ε, hA, hε, hε₀, hfields'⟩ := hfields d cstar hcstar hd
  obtain ⟨K, hK, hscore⟩ := score_bound hc hd
  let B := A * 3 ^ (d * 1) * 16 ^ 4
  have hB : 0 < B := by unfold B; positivity
  have hsmall : R * Real.sqrt (min ε δ) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right ε δ)) hR₀).trans hRδ
  refine ⟨K * B ^ 4, min ε δ, by positivity, lt_min hε hδ, (min_le_left _ _).trans hε₀,
    hsmall, ?_⟩
  intro γ hγ hγε P hP r ν z X U Q β s
  have hβ₀ : 0 ≤ β := mul_nonneg hR₀ (Real.sqrt_nonneg γ)
  have hβ : β ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγε) hR₀).trans hsmall
  have hβ' : β < 1 / 2 := hβ.trans_lt (by norm_num)
  obtain ⟨_, hm, ht, _⟩ := localPairing_law hP R hβ₀ hβ' r ν z
  have he := localPairingRandomScore_fourthMoment_eq hP R r ν z
  have hr : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).mpr
      (Model.omegaReg_measure_eq_one P hP)
  refine ⟨hm, ht, he, ?_, ?_⟩
  · have hZ := ((hfields' γ hγ (hγε.trans (min_le_left _ _)) P hP r ν z 16
      (by norm_num) false).2.2 1).1
    refine he.ge.trans (fourth_bound hK hB hZ ?_)
    filter_upwards [hr] with ω hω
    exact hscore γ cstar P hP hγ ν r z ⟨ω, hω⟩ R hβ₀ hβ
  · filter_upwards [hr] with ω hω
    exact ⟨localPairingRandomScore_lt_top hP R hβ₀ hβ' r ν z ω,
      scaling hP hγ R hβ₀ hβ' r ν z ⟨ω, hω⟩⟩

end SpontaneousStochasticity.BlockExpansion
