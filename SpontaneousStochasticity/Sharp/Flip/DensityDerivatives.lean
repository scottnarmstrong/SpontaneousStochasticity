module

public import SpontaneousStochasticity.Sharp.Flip.Density
public import SpontaneousStochasticity.Sharp.Flip.Waves
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Uniform derivative budgets of the spatial Gaussian waves -/

public section

namespace SpontaneousStochasticity.Sharp.Flip

open Homogenization MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped ENNReal NNReal Topology

noncomputable section

/-- Smoothness and a common bound for the first four derivative orders and
the function itself. -/
@[expose] def boundedJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℝ) (f : E → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ (n : ℕ), n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ M

private theorem boundedJet_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) {f g : E → ℝ}
    (hf : boundedJet M f) (hg : boundedJet N g) :
    boundedJet (16 * M * N) (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun n hn x => ?_⟩
  apply (norm_iteratedFDeriv_mul_le hf.1 hg.1 (by exact_mod_cast le_top) (x := x)).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * M * N := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      gcongr
      · exact hf.2 _ (hj'.trans hn) _
      · exact hg.2 _ ((Nat.sub_le _ _).trans hn) _
    _ = (2 : ℝ) ^ n * M * N := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num
    _ ≤ _ := by gcongr; exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn).trans_eq (by norm_num)

private theorem monomial_gaussian_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |x| ^ n * Real.exp (-(1/4 : ℝ) * x ^ 2) ≤ B := by
  let f := fun x : ℝ => |x| ^ n * Real.exp (-(1/4 : ℝ) * x ^ 2)
  have hc : Continuous f := by fun_prop
  have ht : Tendsto f (cocompact ℝ) (𝓝 0) := by
    simpa only [f, Real.rpow_natCast] using
      tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1/4) (by norm_num) n
  have hK := ht.isCompact_insert_range_of_cocompact hc
  obtain ⟨B,hB⟩ := hK.bddAbove
  exact ⟨max 0 B, le_max_left _ _, fun x => (hB (mem_insert_of_mem _ (mem_range_self x))).trans
    (le_max_right _ _)⟩

private theorem polynomial_gaussian_bound (p : ℝ[X]) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |p.eval x * Real.exp (-(1/4 : ℝ) * x ^ 2)| ≤ B := by
  choose B hB hbound using monomial_gaussian_bound
  refine ⟨∑ n ∈ p.support, |p.coeff n| * B n, Finset.sum_nonneg (fun n _ => mul_nonneg (abs_nonneg _) (hB n)), ?_⟩
  intro x
  rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (Real.exp_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound n x) (abs_nonneg _)

private theorem gaussian_iteratedDeriv (n : ℕ) :
    ∃ p : ℝ[X], iteratedDeriv n (fun x : ℝ => Real.exp (-(1/4 : ℝ) * x ^ 2)) =
      fun x => p.eval x * Real.exp (-(1/4 : ℝ) * x ^ 2) := by
  induction n with
  | zero =>
    exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p.derivative - Polynomial.C (1/2 : ℝ) * Polynomial.X * p, ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext x
    have hq : HasDerivAt (fun x : ℝ => -(1/4 : ℝ) * x ^ 2) (-(1/2 : ℝ) * x) x := by
      convert ((hasDerivAt_id x).pow 2).const_mul (-(1/4 : ℝ)) using 1 <;> simp [id]; ring
    have hd : HasDerivAt (fun x => p.eval x * Real.exp (-(1/4 : ℝ) * x ^ 2))
        (p.derivative.eval x * Real.exp (-(1/4 : ℝ) * x ^ 2) +
          p.eval x * (Real.exp (-(1/4 : ℝ) * x ^ 2) * (-(1/2 : ℝ) * x))) x :=
      (p.hasDerivAt x).mul hq.exp
    rw [hd.deriv]
    simp
    ring

private theorem gaussian_scalar_boundedJet :
    ∃ B : ℝ, 0 < B ∧ boundedJet B (fun x : ℝ => gaussianPDFReal 0 2 x) := by
  have hEq : gaussianPDFReal 0 2 =
      fun x : ℝ => (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(1/4 : ℝ) * x ^ 2) := by
    funext x
    unfold gaussianPDFReal
    simp only [NNReal.coe_ofNat, sub_zero]
    rw [show 2 * Real.pi * 2 = 4 * Real.pi by ring]
    congr 1
    congr 1
    ring
  choose p hp using gaussian_iteratedDeriv
  choose B hB hbound using fun n => polynomial_gaussian_bound (p n)
  let A := 1 + ∑ n ∈ Finset.range 5, B n
  have hA : 0 < A := by dsimp [A]; linarith [Finset.sum_nonneg (s := Finset.range 5) (fun n _ => hB n)]
  let c := (Real.sqrt (4 * Real.pi))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * A, mul_pos hc hA, ?_⟩
  rw [hEq]
  refine ⟨by fun_prop, fun n hn x => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rw [iteratedDeriv_const_mul]
  · rw [hp, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc.le]
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact (hbound n x).trans (by
      have hh := Finset.single_le_sum (f := B) (fun n _ => hB n)
        (show n ∈ Finset.range 5 from Finset.mem_range.mpr (by omega))
      dsimp [A]
      linarith)
  · fun_prop

private theorem boundedJet_comp_coord {d : ℕ} (i : Fin d) {M : ℝ} (hM : 0 ≤ M)
    {f : ℝ → ℝ} (hf : boundedJet M f) :
    boundedJet M (fun x : Vec d => f (x i)) := by
  let c : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hc : ‖c‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simpa [c] using norm_le_pi_norm x i
  refine ⟨hf.1.comp c.contDiff, fun n hn x => ?_⟩
  change ‖iteratedFDeriv ℝ n (f ∘ c) x‖ ≤ M
  rw [c.iteratedFDeriv_comp_right (hf.1.of_le (by exact_mod_cast le_top :
    (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) x (i := n) le_rfl]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_mul (hf.2 n hn _) (pow_le_one₀ (norm_nonneg _) hc)
    (by positivity) hM).trans_eq (mul_one _)

private theorem boundedJet_prod {d : ℕ} (f : Fin d → Vec d → ℝ) (M : ℝ)
    (hM : 0 < M) (hf : ∀ i, boundedJet M (f i)) (S : Finset (Fin d)) :
    ∃ B : ℝ, 0 < B ∧ boundedJet B (fun x => ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, by norm_num, ?_⟩
    simp only [Finset.prod_empty]
    refine ⟨contDiff_const, fun n hn x => ?_⟩
    cases n
    · simp [norm_iteratedFDeriv_zero]
    · simp [iteratedFDeriv_succ_const]
  | insert i S hi ih =>
    obtain ⟨B,hB,hjet⟩ := ih
    refine ⟨16 * M * B, by positivity, ?_⟩
    simp only [Finset.prod_insert hi]
    exact boundedJet_mul hM.le hB.le (hf i) hjet

/-- The spatial Gaussian has a uniform bound on all derivatives up to
order four. -/
theorem density_boundedJet (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ boundedJet B (density (d := d) 1) := by
  obtain ⟨M,hM,hf⟩ := gaussian_scalar_boundedJet
  obtain ⟨B,hB,hjet⟩ := boundedJet_prod (fun i (x : Vec d) => gaussianPDFReal 0 2 (x i))
    M hM (fun i => boundedJet_comp_coord i hM.le hf) Finset.univ
  refine ⟨B,hB,?_⟩
  have he : density (d := d) 1 = fun x => ∏ i : Fin d, gaussianPDFReal 0 2 (x i) := by
    funext x
    simp [density]
  rw [he]
  exact hjet

/-- The Gaussian weight multiplied by either trigonometric component has
bounded amplitude and scaled derivative budget on the normalized range. -/
theorem weighted_wave_bounds (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : Fin d) (ω r : ℝ), |ω| ≤ 2 → 0 ≤ r → r ≤ 3 →
      (let f := fun x => density 1 x * cosineWave i ω x
       (∀ x, |f x| ≤ B) ∧ scaledDerivatives r B f) ∧
      (let f := fun x => density 1 x * sineWave i ω x
       (∀ x, |f x| ≤ B) ∧ scaledDerivatives r B f) := by
  obtain ⟨M,hM,hρ⟩ := density_boundedJet d
  let B := 81 * (16 * M * 16)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB, fun i ω r hω hr hr' => ?_⟩
  have hCos : boundedJet 16 (cosineWave i ω) := by
    refine ⟨by unfold cosineWave; fun_prop, fun n hn x => (cosine_deriv_bound i ω n x).trans ?_⟩
    exact (pow_le_pow_left₀ (abs_nonneg _) hω n).trans
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn).trans_eq (by norm_num))
  have hSin : boundedJet 16 (sineWave i ω) := by
    refine ⟨by unfold sineWave; fun_prop, fun n hn x => (sine_deriv_bound i ω n x).trans ?_⟩
    exact (pow_le_pow_left₀ (abs_nonneg _) hω n).trans
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn).trans_eq (by norm_num))
  have helper (f : Vec d → ℝ) (hf : boundedJet (16 * M * 16) f) :
      (∀ x, |f x| ≤ B) ∧ scaledDerivatives r B f := by
    refine ⟨fun x => ?_, ⟨hf.1,fun n _ hn x => ?_⟩⟩
    · have h := hf.2 0 (by norm_num) x
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h.trans (by dsimp [B]; linarith)
    · have hrn : r ^ n ≤ 81 := (pow_le_pow_left₀ hr hr' n).trans
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn).trans_eq (by norm_num))
      exact mul_le_mul hrn (hf.2 n hn x) (norm_nonneg _) (by positivity)
  exact ⟨helper _ (boundedJet_mul hM.le (by norm_num) hρ hCos),
    helper _ (boundedJet_mul hM.le (by norm_num) hρ hSin)⟩

end

end SpontaneousStochasticity.Sharp.Flip
