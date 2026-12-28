module

public import SpontaneousStochasticity.PathResults.Interfaces.Response
import SpontaneousStochasticity.Sharp.Flip.DensityDerivatives
import SpontaneousStochasticity.Sharp.Heat.LaplacianBounds
import SpontaneousStochasticity.Sharp.Heat.Cutoffs
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Uniform bounds for the two localized complex waves -/

public section

open SpontaneousStochasticity
open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal Topology
noncomputable section

namespace SpontaneousStochasticity.PathResults.LocalizedResponse

variable {d : ℕ}

open Flip

/-- Uniform initial bounds needed by the heat and bilinear estimates. -/
structure Test (Q : Set (Vec d)) (K : ℝ) (f : Wave d) : Prop where
  smooth : smoothTest Q f
  value : ∀ x, ‖f x‖ ≤ K
  grad : ∀ x, ‖fderiv ℝ f x‖ ≤ K
  first : ∀ x, ‖lap f x‖ ≤ K
  second : ∀ x, ‖lap (lap f) x‖ ≤ K

/-- The terminal wave. -/
@[expose] def terminal (χ : Vec d → ℝ) (i : Fin d) (n R : ℝ) : Wave d :=
  fun x => (χ x : ℂ) * Complex.exp (Complex.I * ↑(n*x i/R))

/-- The initial wave with the spatial probability density. -/
@[expose] def initial (χ : Vec d → ℝ) (i : Fin d) (n R : ℝ) : Wave d :=
  fun x => (↑(χ x * density (R^2) x) : ℂ) * Complex.exp (-Complex.I * ↑(n*x i/R))

private theorem jet_mul {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) {f g : Vec d → ℝ}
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
    _ ≤ _ := by
      gcongr
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn).trans_eq (by norm_num)

private theorem density_scale {R : ℝ} (hR : 0 < R) :
    density (d := d) (R^2) = R⁻¹ ^ d • (fun x => density 1 (R⁻¹ • x)) := by
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, density_eq _ (sq_pos_of_pos hR),
    density_eq 1 one_pos, euclideanNorm_smul, abs_of_pos (inv_pos.mpr hR), mul_one]
  rw [Real.sqrt_mul (show 0 ≤ 4 * Real.pi by positivity), Real.sqrt_sq hR.le,
    mul_inv_rev, mul_pow, mul_assoc]
  congr 3
  field_simp

private theorem density_jet {M R : ℝ} (h : boundedJet M (density (d := d) 1)) (hR : 1 ≤ R) :
    boundedJet M (density (d := d) (R^2)) := by
  have hp := zero_lt_one.trans_le hR
  rw [density_scale hp]
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => density 1 (R⁻¹ • x)) :=
    h.1.comp (by fun_prop)
  refine ⟨contDiff_const.smul hc, fun n hn x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (hc.of_le (by simp)).contDiffAt,
    iteratedFDeriv_comp_const_smul _ (h.1.of_le (by simp)), norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hi := inv_le_one_of_one_le₀ hR
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hi)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) hi)).trans (h.2 n hn _))

private theorem real_bounds {M : ℝ} {f : Vec d → ℝ} (hf : boundedJet M f) (x : Vec d) :
    |f x| ≤ M ∧ ‖fderiv ℝ f x‖ ≤ M ∧ |euclideanCoordLaplacian f x| ≤ d*M ∧
      |euclideanCoordLaplacian (euclideanCoordLaplacian f) x| ≤ d*(d*M) := by
  have h := Heat.laplacian_iterated_norm_le f hf.1
  have h' := Heat.laplacian_iterated_norm_le _ (contDiff_euclideanCoordLaplacian hf.1) 0 x
  have h0 := h 0 x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h' h0
  refine ⟨?_, ?_, h0.trans (mul_le_mul_of_nonneg_left (hf.2 2 (by decide) x) (by positivity)),
    h'.trans (mul_le_mul_of_nonneg_left ((h 2 x).trans
      (mul_le_mul_of_nonneg_left (hf.2 4 le_rfl x) (by positivity))) (by positivity))⟩
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hf.2 0 (by decide) x
  · simpa only [norm_iteratedFDeriv_one] using hf.2 1 (by decide) x

private theorem test_of_parts {M K : ℝ} {Q : Set (Vec d)} {f : Wave d}
    (hf : smoothTest Q f) (hr : boundedJet M (fun x => (f x).re))
    (hi : boundedJet M (fun x => (f x).im))
    (hK : 2*M ≤ K) (hK' : 2*(d*M) ≤ K) (hK'' : 2*(d*(d*M)) ≤ K) :
    Test Q K f := by
  have bd (z : ℂ) {a : ℝ} (h : |z.re| ≤ a) (h' : |z.im| ≤ a) (ha : 2*a ≤ K) :
      ‖z‖ ≤ K := (Complex.norm_le_abs_re_add_abs_im _).trans
        ((add_le_add h h').trans (by rwa [← two_mul]))
  refine ⟨hf, fun x => bd _ (real_bounds hr x).1 (real_bounds hi x).1 hK, fun x => ?_,
    fun x => ?_, fun x => ?_⟩
  · have hm := (norm_nonneg _).trans (real_bounds hr x).2.1
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hm, hK])
    intro y
    have H := (hf.1.differentiable (by simp) x).hasFDerivAt
    have e := (Complex.reCLM.hasFDerivAt.comp x H).fderiv
    have e' := (Complex.imCLM.hasFDerivAt.comp x H).fderiv
    have r := (real_bounds hr x).2.1
    have i := (real_bounds hi x).2.1
    change ‖fderiv ℝ (Complex.reCLM ∘ f) x‖ ≤ M at r
    change ‖fderiv ℝ (Complex.imCLM ∘ f) x‖ ≤ M at i
    rw [e] at r
    rw [e'] at i
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    exact (add_le_add (ContinuousLinearMap.le_of_opNorm_le _ r y)
      (ContinuousLinearMap.le_of_opNorm_le _ i y)).trans
        (by rw [← two_mul, ← mul_assoc]; gcongr)
  · apply bd _ _ _ hK' <;> simp [lap, (real_bounds hr x).2.2.1, (real_bounds hi x).2.2.1]
  · apply bd _ _ _ hK'' <;> simp [lap, (real_bounds hr x).2.2.2, (real_bounds hi x).2.2.2]

private theorem carrier_test {M K ω : ℝ} {Q : Set (Vec d)} (u : Vec d → ℝ)
    (hu : boundedJet M u) (hs : tsupport u ⊆ Q) (hc : HasCompactSupport u)
    (hM : 0 ≤ M) (i : Fin d) (hω : |ω| ≤ 2)
    (hK : 2*(16*M*16) ≤ K) (hK' : 2*(d*(16*M*16)) ≤ K)
    (hK'' : 2*(d*(d*(16*M*16))) ≤ K) :
    Test Q K (fun x => (u x : ℂ) * Complex.exp (Complex.I * ↑(ω*x i))) := by
  have b (n : ℕ) (hn : n ≤ 4) : |ω|^n ≤ 16 :=
    (pow_le_pow_left₀ (abs_nonneg _) hω n).trans
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn).trans_eq (by norm_num))
  have hcos : boundedJet 16 (cosineWave i ω) :=
    ⟨by unfold cosineWave; fun_prop, fun n hn x => (cosine_deriv_bound i ω n x).trans (b n hn)⟩
  have hsin : boundedJet 16 (sineWave i ω) :=
    ⟨by unfold sineWave; fun_prop, fun n hn x => (sine_deriv_bound i ω n x).trans (b n hn)⟩
  apply test_of_parts _ _ _ hK hK' hK''
  · have hsub : tsupport (fun x => (u x : ℂ) * Complex.exp (Complex.I * ↑(ω*x i))) ⊆
        tsupport u := by
      apply closure_mono
      intro x hx hzero
      exact hx (by simp [hzero])
    have hd := hu.1
    exact ⟨by
      change ContDiff ℝ (⊤ : ℕ∞) (fun x => Complex.ofRealCLM (u x) * Complex.exp
          (Complex.I * Complex.ofRealCLM (ω*x i)))
      fun_prop, hc.of_isClosed_subset isClosed_closure hsub, hsub.trans hs⟩
  · simpa [Complex.exp_re, cosineWave] using jet_mul hM (by norm_num) hu hcos
  · simpa [Complex.exp_im, sineWave] using jet_mul hM (by norm_num) hu hsin

/-- A single cutoff provides the initial and terminal tests with bounds
independent of the side, spreading length and frequency in Lemma 9.8. -/
theorem tests (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ l : ℝ, 1 ≤ l → ∀ R : ℝ, 1 ≤ R →
      ∀ i : Fin d, ∀ n ∈ ({1, 2} : Set ℝ), ∃ χ : Vec d → ℝ,
        interiorTest (openCube 0 l) χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ openCube 0 (l/3), χ x = 1) ∧ (∀ x, ‖fderiv ℝ χ x‖ ≤ K/l) ∧
        Test (openCube 0 l) K (terminal χ i n R) ∧
        Test (openCube 0 l) K (initial χ i n R) := by
  obtain ⟨A,hA,hcut⟩ := Heat.exists_scaled_cutoff (d := d) (1/3) 1 (by norm_num) (by norm_num)
  obtain ⟨B,hB,hρ⟩ := density_boundedJet d
  let M := (A+1) + 16*(A+1)*B
  have hm : 0 < M := by unfold M; positivity
  let N := 16*M*16
  let K := A + 2*N + 2*(d*N) + 2*(d*(d*N))
  have hn : 0 < N := by unfold N; positivity
  have h1 : 2*N ≤ K := by
    unfold K
    exact le_trans (le_add_of_nonneg_left hA.le)
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  have h2 : 2*(d*N) ≤ K := by
    unfold K
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have h3 : 2*(d*(d*N)) ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨K, by unfold K; positivity, fun l hl R hR i n hn' => ?_⟩
  have hl' := zero_lt_one.trans_le hl
  obtain ⟨χ,hχ,hone,h01,hd⟩ := hcut 0 l hl'
  rw [one_mul] at hχ
  rw [one_div, inv_mul_eq_div] at hone
  have hj : boundedJet (A+1) χ := by
    refine ⟨hd.1, fun k hk x => ?_⟩
    by_cases h : k = 0
    · rw [h, norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (h01 x).1]
      exact (h01 x).2.trans (le_add_of_nonneg_left hA.le)
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hl)).trans
      ((hd.2 k (by omega) hk x).trans (by linarith))
  have hu : boundedJet M χ :=
    ⟨hj.1, fun k hk x => (hj.2 k hk x).trans (le_add_of_nonneg_right (by positivity))⟩
  have hw := jet_mul (by positivity) hB.le hj (density_jet hρ hR)
  have hv : boundedJet M (fun x => χ x * density (R^2) x) :=
    ⟨hw.1, fun k hk x => (hw.2 k hk x).trans (le_add_of_nonneg_left (by positivity))⟩
  have hω : |n/R| ≤ 2 := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hR)]
    apply (div_le_iff₀ (zero_lt_one.trans_le hR)).mpr
    rcases hn' with rfl | hn'
    · norm_num; linarith
    · rw [Set.mem_singleton_iff] at hn'
      rw [hn']; norm_num; linarith
  refine ⟨χ,hχ,h01,hone,fun x => ?_,?_,?_⟩
  · rw [le_div_iff₀ hl', mul_comm, ← norm_iteratedFDeriv_one]
    have h := hd.2 1 le_rfl (by decide) x
    rw [pow_one] at h
    exact h.trans (by unfold K; linarith [show 0 ≤ (d:ℝ)*N by positivity,
      show 0 ≤ (d:ℝ)*(d*N) by positivity])
  · unfold terminal
    simpa only [div_mul_eq_mul_div] using
      carrier_test χ hu hχ.2.2 hχ.2.1 hm.le i hω h1 h2 h3
  · have hsub : tsupport (fun x => χ x * density (R^2) x) ⊆ tsupport χ :=
      tsupport_mul_subset_left
    unfold initial
    simpa only [neg_mul, div_mul_eq_mul_div, Complex.ofReal_neg, mul_neg] using
      carrier_test _ hv (hsub.trans hχ.2.2) (hχ.2.1.of_isClosed_subset isClosed_closure hsub)
        hm.le i (show |-(n/R)| ≤ 2 by rwa [abs_neg]) h1 h2 h3

end SpontaneousStochasticity.PathResults.LocalizedResponse

end
