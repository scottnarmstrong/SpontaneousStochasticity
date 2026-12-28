module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import SpontaneousStochasticity.CurrentResults.Support.Coarse
import SpontaneousStochasticity.CurrentResults.Support.Pairing
import SpontaneousStochasticity.CurrentResults.Support.Maximum
import SpontaneousStochasticity.Cellprob.CellEvent

/-! # The limit of the support functions and the low-frequency estimate -/

public section

namespace SpontaneousStochasticity.CurrentResults.Support

open Filter Homogenization MeasureTheory Yaglom
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem quadratic_rate (R S : H →L[ℝ] H) (h : H) {A : ℝ} (hA : ‖R - S‖ ≤ A) :
    |inner ℝ h (R h) - inner ℝ h (S h)| ≤ A * ‖h‖ ^ 2 := by
  rw [← inner_sub_right, ← sub_apply]
  calc
    _ ≤ ‖h‖ * ‖(R - S) h‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖h‖ * (A * ‖h‖) := mul_le_mul_of_nonneg_left
      (((R - S).le_opNorm h).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

private theorem dyadic_tendsto {u : ℕ → ℕ} (hu : StrictMono u) :
    Tendsto (fun n => (2 : ℝ) ^ (-(u n : ℤ))) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => ((2 : ℝ)⁻¹) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [Function.comp_def, zpow_neg, zpow_natCast, inv_pow] using h.comp hu.tendsto_atTop

private theorem limit_bound (R : PosReal → H →L[ℝ] H) (S : H →L[ℝ] H)
    {C κ : ℝ} (hκ : 0 < κ)
    (hrate : ∀ ν : PosReal, ν.1 ≤ 1 → ‖R ν - S‖ ≤ C * ν.1 ^ κ)
    (h : H) {u : ℕ → ℕ} (hu : StrictMono u) {B : ℝ}
    (hb : ∀ n : ℕ, inner ℝ h (R ⟨(2 : ℝ) ^ (-(u n : ℤ)), by positivity⟩ h) ≤ B) :
    inner ℝ h (S h) ≤ B := by
  have ht := (((dyadic_tendsto hu).rpow_const_nhds_zero hκ).const_mul C).mul_const (‖h‖ ^ 2)
  rw [mul_zero, zero_mul] at ht
  have ht' := ht.const_add B
  rw [add_zero] at ht'
  apply ge_of_tendsto ht'
  refine Eventually.of_forall fun n => ?_
  let ν : PosReal := ⟨(2 : ℝ) ^ (-(u n : ℤ)), by positivity⟩
  have hν : ν.1 ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have he := (abs_le.mp (quadratic_rate (R ν) S h (hrate ν hν))).1
  change inner ℝ h (S h) ≤ B + C * ν.1 ^ κ * ‖h‖ ^ 2
  have hn : inner ℝ h (R ν h) ≤ B := hb n
  linarith only [hn, he]

variable {d : ℕ} [NeZero d] {γ : ℝ} {M : ℕ+} {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32}
  {k : OmegaReg d γ} {t : ℝ}

/-- Lemma 10.7. A subsequence with bounded cell factors bounds the limit
quadratic form. The resolvent rate transfers this bound to every unit trial. -/
theorem estimates_of_rate (hres : loadsResidualsStmt) (hd : 2 ≤ d)
    {K : ℕ → ℝ≥0∞} (hK : GoodFactors K) {D : ℝ} (hD : 0 ≤ D)
    (hcoarse : ∀ (i : ℕ) (ν : PosReal),
      (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ ν.1 → ν.1 ≤ (2 : ℝ) ^ (-(i : ℤ)) →
      ∀ p : DirichletTrial (triadicCube d M), trialCost hg k ⟨1, one_pos⟩ ν p ≤ 1 →
        HasSobolevNormLE t (extendedPotential p) (D * (K i).toReal))
    (S : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ] ScalarL2 (triadicCube d M : Set (Vec d)))
    {L κ : ℝ} (hκ : 0 < κ)
    (hrate : ∀ ν : PosReal, ν.1 ≤ 1 →
      let U := (triadicCube d M : Set (Vec d))
      let T : ScalarL2 U →L[ℝ] ScalarL2 U :=
        Smoothrate.smoothrateViscousOperator hg k 0 ((3 : ℝ) ^ M.val) ν ⟨1, one_pos⟩
      ‖T - S‖ ≤ L * ν.1 ^ κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℕ) (ν : PosReal),
      (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ ν.1 → ν.1 ≤ (2 : ℝ) ^ (-(i : ℤ)) →
      ∀ p : DirichletTrial (triadicCube d M), trialCost hg k ⟨1, one_pos⟩ ν p ≤ 1 →
        HasSobolevNormLE t (extendedPotential p) (C * (1 + (i : ℝ)) ^ 2) ∧
        ∀ (g : WholeL2 d) (A : ℝ), HasSobolevNormLE (-t) (⇑g) A →
          Integrable (fun x => g x * extendedPotential p x) ∧
          (∫ x, g x * extendedPotential p x) ^ 2 ≤ C * (A ^ 2 + ν.1 ^ κ * ‖g‖ ^ 2) := by
  let Q := triadicCube d M
  let U := (Q : Set (Vec d))
  let R (ν : PosReal) : ScalarL2 U →L[ℝ] ScalarL2 U :=
    Smoothrate.smoothrateViscousOperator hg k 0 ((3 : ℝ) ^ M.val) ν ⟨1, one_pos⟩
  have hs (ν : PosReal) (h : ScalarL2 U) :
      IsGreatest {x : ℝ | ∃ p : DirichletTrial Q, trialCost hg k ⟨1, one_pos⟩ ν p ≤ 1 ∧
        x = inner ℝ h (potential p) ^ 2} (inner ℝ h (R ν h)) :=
    trialSupport hres d hd γ hg k M ν h
  obtain ⟨F, hF, hf⟩ := quadratic_bound hK
  obtain ⟨B, u, hB, hu, hb⟩ := Cellprob.cellprob_bounded_dyadic_subsequence hK.2.1
  let C := max (D * F) (max ((D * B.toReal) ^ 2) L)
  have hC : 0 ≤ C := (mul_nonneg hD hF).trans (le_max_left ..)
  refine ⟨C, hC, fun i ν hlo hhi p hp => ⟨?_, ?_⟩⟩
  · apply increase_bound (hcoarse i ν hlo hhi p hp)
    apply (mul_le_mul_of_nonneg_left (hf i) hD).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)
  intro g A hg'
  obtain ⟨h, hn, hpair⟩ := exists_restriction Q g
  refine ⟨(hpair p).1, ?_⟩
  have hlim : inner ℝ h (S h) ≤ (D * B.toReal) ^ 2 * A ^ 2 := by
    apply limit_bound R S hκ hrate h hu
    intro n
    let μ : PosReal := ⟨(2 : ℝ) ^ (-(u n : ℤ)), by positivity⟩
    obtain ⟨q, hq, he⟩ := (hs μ h).1
    have hl : (2 : ℝ) ^ (-((u n : ℤ) + 1)) ≤ μ.1 :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hq' := increase_bound (hcoarse (u n) μ hl le_rfl q hq)
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hB.ne (hb n)) hD)
    change inner ℝ h (R μ h) ≤ _
    rw [he, ← (hpair q).2]
    exact pairing_sq_le_sobolev hg' hq'
  have hν : ν.1 ≤ 1 := hhi.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have he := (abs_le.mp (quadratic_rate (R ν) S h (hrate ν hν))).2
  have hν0 := ν.2
  have hBC : (D * B.toReal) ^ 2 ≤ C := (le_max_left _ L).trans (le_max_right ..)
  have hLC : L ≤ C := (le_max_right _ _).trans (le_max_right ..)
  rw [(hpair p).2]
  calc
    _ ≤ inner ℝ h (R ν h) := (hs ν h).2 ⟨p, hp, rfl⟩
    _ ≤ (D * B.toReal) ^ 2 * A ^ 2 + L * ν.1 ^ κ * ‖h‖ ^ 2 := by linarith only [he, hlim]
    _ ≤ C * A ^ 2 + C * ν.1 ^ κ * ‖g‖ ^ 2 := by gcongr
    _ = _ := by ring

end SpontaneousStochasticity.CurrentResults.Support
