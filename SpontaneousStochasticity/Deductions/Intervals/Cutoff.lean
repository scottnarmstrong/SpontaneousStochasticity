module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Heat.Smoothing
import SpontaneousStochasticity.Sharp.Heat.Cutoffs
import SpontaneousStochasticity.Sharp.Heat.ProductBounds
import SpontaneousStochasticity.Sharp.Heat.Geometry
import SpontaneousStochasticity.Sharp.Heat.LaplacianBounds
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Centered Gaussian tests in a diffusive cube -/

public section

namespace SpontaneousStochasticity.Deductions.Intervals

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp PathResults
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ}

open Sharp.Heat

-- The amplitude in the product rule is needed only at the evaluation point.
private theorem product_at (χ f : Vec d → ℝ) {r l A B M : ℝ}
    (hr : 0 < r) (hrl : r ≤ l) (hA : 1 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hχ : scaledDerivatives l A χ) (hχ0 : ∀ x, |χ x| ≤ 1)
    (hf : scaledDerivatives r M f)
    (n : ℕ) (hn : 1 ≤ n) (hn4 : n ≤ 4) (x : Vec d) (hf0 : |f x| ≤ B) :
    r ^ n * ‖iteratedFDeriv ℝ n (χ * f) x‖ ≤ 16 * A * (M + B * (r / l) ^ n) := by
  have hl : 0 < l := hr.trans_le hrl
  have ht0 : 0 ≤ r / l := div_nonneg hr.le hl.le
  have ht1 : r / l ≤ 1 := (div_le_one hl).mpr hrl
  have hχall (i : ℕ) (hi : i ≤ 4) :
      r ^ i * ‖iteratedFDeriv ℝ i χ x‖ ≤ A * (r / l) ^ i := by
    cases i with
    | zero =>
      simpa using (hχ0 x).trans hA
    | succ i => exact scaled_bound_of_le hr hrl χ hχ _ (by omega) hi x
  have hmain := norm_iteratedFDeriv_mul_le hχ.1 hf.1 x (by simp : (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))
  change ‖iteratedFDeriv ℝ n (χ * f) x‖ ≤ _ at hmain
  calc
    _ ≤ r ^ n * (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (n-i) f x‖) :=
      mul_le_mul_of_nonneg_left hmain (pow_nonneg hr.le _)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (r ^ i * ‖iteratedFDeriv ℝ i χ x‖) *
        (r ^ (n-i) * ‖iteratedFDeriv ℝ (n-i) f x‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hei : r ^ n = r ^ i * r ^ (n-i) := by
        rw [← pow_add, Nat.add_sub_of_le (by simpa using hi)]
      rw [hei]
      ring
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (A * (M + B * (r/l)^n)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := by simpa using hi
      have hchi := hχall i (hin.trans hn4)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      by_cases he : i = n
      · subst i
        rw [Nat.sub_self, pow_zero, one_mul, norm_iteratedFDeriv_zero]
        change (r ^ n * ‖iteratedFDeriv ℝ n χ x‖) * |f x| ≤ _
        calc
          _ ≤ (A * (r/l)^n) * B := mul_le_mul hchi hf0 (abs_nonneg _) (by positivity)
          _ ≤ A * (M + B * (r/l)^n) := by
            nlinarith [mul_nonneg (show 0 ≤ A by linarith) hM]
      · have hfi := hf.2 (n-i) (by omega) (by omega : n-i ≤ 4) x
        have hchip : r ^ i * ‖iteratedFDeriv ℝ i χ x‖ ≤ A :=
          hchi.trans (by simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ ht0 ht1) (show 0 ≤ A by linarith))
        calc
          _ ≤ A * M := mul_le_mul hchip hfi (by positivity) (by linarith)
          _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ A by linarith) (mul_nonneg hB (pow_nonneg ht0 n))]
    _ = (2 : ℝ)^n * (A * (M + B * (r/l)^n)) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num
    _ ≤ _ := by
      have hpow : (2 : ℝ)^n ≤ 16 := by
        calc
          _ ≤ (2 : ℝ)^4 := pow_le_pow_right₀ (by norm_num) hn4
          _ = 16 := by norm_num
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hpow
        (mul_nonneg (show 0 ≤ A by linarith) (add_nonneg hM (mul_nonneg hB (pow_nonneg ht0 n))))

private theorem lap_real (g : Vec d → ℝ) :
    lap (fun x => (g x : ℂ)) = fun x => (euclideanCoordLaplacian g x : ℂ) := by
  have hz (i : Fin d) : euclideanCoordDeriv i (fun _ => 0) = fun _ => 0 := by
    funext w
    simp [euclideanCoordDeriv]
  have hzero (x : Vec d) : euclideanCoordLaplacian (fun _ => 0) x = 0 := by
    simp [euclideanCoordLaplacian, euclideanCoordSecondDeriv, hz]
  funext x
  simp [lap, hzero]

private theorem lap_bounds {f : Vec d → ℝ} {M r : ℝ} (hr : 0 < r)
    (hf : scaledDerivatives r M f) (x : Vec d) :
    ‖lap (fun y => (f y : ℂ)) x‖ ≤ d * M / r^2 ∧
    ‖lap (lap (fun y => (f y : ℂ))) x‖ ≤ (d : ℝ)^2 * M / r^4 := by
  have h := laplacian_iterated_norm_le f hf.1 0 x
  have h' := laplacian_iterated_norm_le _ (contDiff_euclideanCoordLaplacian hf.1) 0 x
  rw [norm_iteratedFDeriv_zero] at h h'
  simp only [lap_real, Complex.norm_real]
  constructor
  · refine h.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    rw [mul_assoc, mul_comm _ (r^2)]
    exact
      mul_le_mul_of_nonneg_left (hf.2 2 (by decide) (by decide) x) (Nat.cast_nonneg d)
  · refine h'.trans ((mul_le_mul_of_nonneg_left
      (laplacian_iterated_norm_le f hf.1 2 x) (Nat.cast_nonneg d)).trans ?_)
    rw [le_div_iff₀ (by positivity), ← mul_assoc, ← sq, mul_assoc, mul_comm _ (r^4)]
    exact mul_le_mul_of_nonneg_left (hf.2 4 (by decide) le_rfl x) (sq_nonneg _)

private theorem centered {F : Vec d → ℝ} {r l M : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hM : 0 ≤ M) (hF : scaledDerivatives r (M*r) F) (z : Vec d) :
    scaledDerivatives r (M*r) (F - fun _ => F z) ∧
    ∀ x ∈ openCube z l, |F x - F z| ≤ M*l := by
  refine ⟨⟨hF.1.sub contDiff_const, ?_⟩, ?_⟩
  · intro n hn hu x
    rw [iteratedFDeriv_sub (hF.1.of_le (by simp)) contDiff_const,
      iteratedFDeriv_const_of_ne (by omega), sub_zero]
    exact hF.2 n hn hu x
  have hb (y : Vec d) : ‖fderiv ℝ F y‖ ≤ M := by
    apply le_of_mul_le_mul_left _ hr
    simpa only [pow_one, norm_iteratedFDeriv_one, mul_comm M r] using
      hF.2 1 le_rfl (by decide) y
  intro x hx
  rw [Classical.openCube_eq_supBall z hl, Metric.mem_ball, dist_eq_norm] at hx
  exact ((convex_univ : Convex ℝ (univ : Set (Vec d))).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hF.1.differentiable (by simp) y) (fun y _ => hb y) (mem_univ z)
    (mem_univ x)).trans (mul_le_mul_of_nonneg_left (by linarith) hM)

private theorem centered_product {F χ : Vec d → ℝ} {r l M A : ℝ}
    (hr : 0 < r) (hrl : r ≤ l) (hA : 1 ≤ A) (hM : 0 ≤ M)
    (hF : scaledDerivatives r (M*r) F) (z : Vec d)
    (hc : interiorTest (openCube z l) χ) (hb : ∀ x, |χ x| ≤ 1)
    (hχ : scaledDerivatives l A χ) :
    scaledDerivatives r (32*A*M*r) (χ * (F - fun _ => F z)) := by
  have hl := hr.trans_le hrl
  have hA' : 0 ≤ A := zero_le_one.trans hA
  obtain ⟨hf, hu⟩ := centered hr hl hM hF z
  refine ⟨hc.1.mul hf.1, fun n hn hn4 x => ?_⟩
  by_cases hx : x ∈ openCube z l
  · refine (product_at χ _ hr hrl hA (mul_nonneg hM hl.le) (by positivity)
      hχ hb hf n hn hn4 x (hu x hx)).trans ?_
    have hp : (r/l)^n ≤ r/l := pow_le_of_le_one (by positivity) ((div_le_one hl).mpr hrl)
      (by omega)
    calc
      _ ≤ 16*A*(M*r + M*l*(r/l)) := by gcongr
      _ = _ := by field_simp; ring
  · rw [iteratedFDeriv_eq_zero_of_notMem_tsupport (χ * (F - fun _ => F z)) n x
        (fun h => hx (hc.2.2 (tsupport_mul_subset_left (f := χ) (g := F - fun _ => F z) h))), norm_zero, mul_zero]
    positivity

/-- The test in Step 2 of Proposition 2.10. Its first two Laplacians have
the Gaussian bounds, uniformly in the ratio of cube side to heat length. -/
theorem gaussian_cutoff (d : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (z : Vec d) (l r R : ℝ), 0 < r → r ≤ l → 0 < R →
    ∀ g : Vec d →ᵇ ℝ, (∀ x y, |g x - g y| ≤ R⁻¹ * euclideanDist x y) →
    let F := heat (r^2) g
    ∃ (χ : Vec d → ℝ) (f : Wave d), smoothTest (openCube z l) f ∧
      EqOn χ 1 (openCube z (l/3)) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, f x = ↑(χ x * (F x - F z))) ∧
      (∀ x, ‖lap f x‖ ≤ d * (D*r/R) / r^2) ∧
      (∀ x, ‖lap (lap f) x‖ ≤ (d : ℝ)^2 * (D*r/R) / r^4) := by
  obtain ⟨C,hC⟩ := smoothing d
  obtain ⟨A,hA,hcut⟩ := exists_scaled_cutoff (d := d) (1/3) 1 (by norm_num) (by norm_num)
  refine ⟨32*(A+1)*max C 1, by positivity, ?_⟩
  intro z l r R hr hrl hR g hg F
  obtain ⟨χ,hχ,h1,hb,hs⟩ := hcut z l (hr.trans_le hrl)
  rw [one_mul] at hχ
  rw [show (1:ℝ)/3*l = l/3 by ring] at h1
  have hs' : scaledDerivatives l (A+1) χ :=
    ⟨hs.1, fun n hn hu x => (hs.2 n hn hu x).trans (by linarith)⟩
  let v := χ * (F - fun _ => F z)
  have hv := centered_product hr hrl (by linarith : 1 ≤ A+1) (by positivity)
    (hC (max C 1) (le_max_left ..) r R⁻¹ hr (by positivity) g hg) z hχ
    (fun x => (abs_of_nonneg (hb x).1).trans_le (hb x).2) hs'
  rw [show 32*(A+1)*(max C 1*R⁻¹)*r = 32*(A+1)*max C 1*r/R by ring] at hv
  have ht : tsupport (fun x => (v x : ℂ)) ⊆ tsupport χ := by
    apply closure_mono
    intro x hx
    exact fun he => hx (by simp [v, he])
  refine ⟨χ, fun x => (v x : ℂ), ⟨Complex.ofRealCLM.contDiff.comp hv.1,
    IsCompact.of_isClosed_subset hχ.2.1 isClosed_closure ht, ht.trans hχ.2.2⟩,
    h1, hb, fun _ => rfl, fun x => (lap_bounds hr hv x).1, fun x => (lap_bounds hr hv x).2⟩

end

end SpontaneousStochasticity.Deductions.Intervals
