module

public import SpontaneousStochasticity.Interfaces.Energyform
import SpontaneousStochasticity.Modulus.StreamBounds
import Homogenization.Sobolev.H1.Algebra.H1Function
import Homogenization.Sobolev.Foundations.QuantitativeCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Removing a spatial cutoff in the weak scalar equation -/

public section

namespace SpontaneousStochasticity.Scalar

open Filter Homogenization Homogenization.Book.Ch02 MeasureTheory Set TopologicalSpace
open Interfaces.Energyform
open scoped Distributions NNReal Topology

private theorem scalar_exists_cutoff (d : ℕ) :
    ∃ chi : 𝓓((⊤ : Opens (Vec d)), ℝ), tsupport (⇑chi) ⊆ {x | vecNorm x < 2} ∧
      (∀ x, 0 ≤ chi x ∧ chi x ≤ 1) ∧ (∀ x, vecNorm x < 1 → chi x = 1) := by
  let chi0 := QuantitativeBallCutoff.canonicalFun (0 : Vec d) 1 (3 / 2)
  let chi : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
    ⟨chi0, QuantitativeBallCutoff.canonicalFun_smooth _ (by norm_num) (by norm_num),
      QuantitativeBallCutoff.canonicalFun_hasCompactSupport _ (by norm_num) (by norm_num),
      subset_univ _⟩
  have chiSupp : tsupport (⇑chi) ⊆ {x | vecNorm x < 2} := by
    have h := QuantitativeBallCutoff.canonicalFun_tsupport_subset_euclideanBall (0 : Vec d)
      (r := 1) (s := 3 / 2) (R := 2) (by norm_num) (by norm_num) (by norm_num)
    intro x hx
    have hb := h hx
    change euclideanSqDist x (0 : Vec d) < 2 ^ 2 at hb
    rw [euclideanSqDist_eq_euclideanDist_sq, euclideanDist, sub_zero] at hb
    rw [euclideanNorm_eq_norm_ofVec] at hb
    change vecNorm x < 2
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hb
  have chiRange (x : Vec d) : 0 ≤ chi x ∧ chi x ≤ 1 :=
    ⟨QuantitativeBallCutoff.canonicalFun_nonneg _ _ _ _,
      QuantitativeBallCutoff.canonicalFun_le_one _ _ _ _⟩
  have chiOne (x : Vec d) (hx : vecNorm x < 1) : chi x = 1 := by
    apply QuantitativeBallCutoff.canonicalFun_eq_one_on_inner (by norm_num) (by norm_num)
    change euclideanSqDist x (0 : Vec d) < 1 ^ 2
    rw [euclideanSqDist_eq_euclideanDist_sq, euclideanDist, sub_zero, euclideanNorm_eq_norm_ofVec]
    exact pow_lt_pow_left₀ hx (by change 0 ≤ ‖HilbertVec.ofVec x‖; positivity) (by decide : (2 : ℕ) ≠ 0)
  exact ⟨chi, chiSupp, chiRange, chiOne⟩

private theorem scalar_cutoff_pairing_tendsto {d : ℕ} {g u : Vec d → ℝ} {q : ℕ → Vec d → ℝ}
    (hgInt : Integrable (fun x => g x * u x) volume)
    (hqSmooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (q n))
    (hqRange : ∀ n x, 0 ≤ q n x ∧ q n x ≤ 1) (hqOne : ∀ x, ∀ᶠ n in atTop, q n x = 1) :
    Tendsto (fun n => ∫ x, g x * (q n x ^ 2 * u x)) atTop (𝓝 (∫ x, g x * u x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => |g x * u x|)
  · exact .of_forall fun n => by
      apply (((hqSmooth n).continuous.measurable.pow_const 2).aestronglyMeasurable.mul hgInt.1).congr
      exact .of_forall fun x => by change q n x ^ 2 * (g x * u x) = _; ring
  · refine .of_forall fun n => .of_forall fun x => ?_
    have hn := (hqRange n x).1
    rw [show g x * (q n x ^ 2 * u x) = q n x ^ 2 * (g x * u x) by ring, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((pow_le_pow_left₀ hn (hqRange n x).2 2).trans_eq (one_pow _))
  · exact hgInt.abs
  · refine .of_forall fun x => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [hqOne x] with n hn
    rw [hn, one_pow, one_mul]

/-- The spatial form has nonnegative self-pairing when its distributional
action is in `L²`. The compact `H¹` test extension and cutoff bound are used
before sending the radius to infinity. -/
theorem scalar_cutoff_nonneg_cond (h_cutoff : dissCutoffStmt) (h_test : dissTestExtensionStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (u : H1Function (Set.univ : Set (Vec d)))
    (g : Vec d → ℝ) (hgL2 : MemL2On Set.univ g)
    (hweak : ∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
      (∫ x, g x * phi x) = ∫ x,
        vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (u.grad x))
          (fun i => fderiv ℝ (⇑phi) x (basisVec i))) :
    0 ≤ ∫ x, g x * u x := by
  let r (n : ℕ) : ℝ := n + 1
  have hr (n : ℕ) : 1 ≤ r n := by dsimp [r]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hrLim : Tendsto r atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨chi, chiSupp, chiRange, chiOne⟩ := scalar_exists_cutoff d
  obtain ⟨C, _, hC⟩ := h_cutoff d hd chi chiSupp chiRange chiOne
  obtain ⟨K, hK, hbound⟩ := Modulus.anchoredStream_quantitative_bounds hg
  obtain ⟨B, hB⟩ := j.2
  have hB' : Modulus.omegaRegWitness j.1 gamma B := hB
  let q (n : ℕ) := dissipationCutoff (⇑chi) (r n)
  have hqEq (n : ℕ) : q n = fun x : Vec d => chi ((r n)⁻¹ • x) := rfl
  have hqSmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (q n) := by
    rw [hqEq]
    exact chi.contDiff.comp (contDiff_id.const_smul _)
  have hqSupp (n : ℕ) : HasCompactSupport (q n) := by
    let e := (Homeomorph.smulOfNeZero (r n)⁻¹ (inv_ne_zero (ne_of_gt (zero_lt_one.trans_le (hr n)))) :
      Vec d ≃ₜ Vec d)
    exact chi.hasCompactSupport.comp_homeomorph e
  have hqSquareSupp (n : ℕ) : HasCompactSupport (fun x => q n x ^ 2) := by
    apply (hqSupp n).mono
    intro x hx hn
    exact hx (by simp only [hn, zero_pow (by decide : 2 ≠ 0)])
  let cut (n : ℕ) := u.mulContDiffHasCompactSupport ((hqSmooth n).pow 2) (hqSquareSupp n)
  have hcut (n : ℕ) : (cut n).toFun = fun x => q n x ^ 2 * u x :=
    u.mulContDiffHasCompactSupport_toFun _ _
  have hgrad (n : ℕ) : (cut n).grad = fun x => q n x ^ 2 • u.grad x +
      (2 * q n x * u x) • (fun i => fderiv ℝ (q n) x (basisVec i)) := by
    rw [show cut n = u.mulContDiffHasCompactSupport ((hqSmooth n).pow 2)
      (hqSquareSupp n) from rfl, H1Function.mulContDiffHasCompactSupport_grad]
    funext x i
    rw [fderiv_fun_pow 2 ((hqSmooth n).differentiable (by simp)).differentiableAt]
    simp only [Nat.reduceSub, pow_one, smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hTest := h_test d hd ⊤ gamma hg j nu u.toFun g u.grad u.hasWeakGradient
    (fun S _ _ => ⟨u.memL2.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl), hgL2.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl),
      fun i => (u.gradMemL2 i).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)⟩)
    (fun phi => by simpa only [Opens.coe_top, setIntegral_univ] using hweak phi)
  let error (n : ℕ) := C * (nu.1 + K * B) * Real.rpow (r n) (-(1 : ℝ) / 2) *
    lpNorm u.toFun 2 volume * lpNorm (fun x => WithLp.toLp 2 (u.grad x) : Vec d → EuclideanSpace ℝ (Fin d)) 2 volume
  have hbound' (n : ℕ) : -error n ≤ ∫ x, g x * (q n x ^ 2 * u x) := by
    have hpair := hTest (cut n)
      (by rw [hcut]; exact (hqSquareSupp n).mul_right) (subset_univ _)
    simp only [Opens.coe_top, setIntegral_univ, hcut n, hgrad n] at hpair
    have he := hC gamma hg j (K * B) (mul_nonneg hK.le hB'.1) (hbound j B hB').2.1 nu u (r n) (hr n)
    dsimp only at he
    rw [← hpair] at he
    change _ ≤ error n at he
    have hlow := (abs_le.mp he).1
    have ht : 0 ≤ nu.1 * (lpNorm (fun x => WithLp.toLp 2 (q n x • u.grad x) :
        Vec d → EuclideanSpace ℝ (Fin d)) 2 volume) ^ 2 := mul_nonneg nu.2.le (sq_nonneg _)
    linarith only [hlow, ht]
  have hqRange (n : ℕ) (x : Vec d) : 0 ≤ q n x ∧ q n x ≤ 1 := chiRange _
  have hqOne (x : Vec d) : ∀ᶠ n in atTop, q n x = 1 := by
    filter_upwards [hrLim.eventually_gt_atTop (vecNorm x)] with n hn
    have hr₀ := zero_lt_one.trans_le (hr n)
    apply chiOne
    rw [show vecNorm ((r n)⁻¹ • x) = (r n)⁻¹ * vecNorm x by
      change ‖HilbertVec.ofVec ((r n)⁻¹ • x)‖ = _
      rw [show HilbertVec.ofVec ((r n)⁻¹ • x) = (r n)⁻¹ • HilbertVec.ofVec x from rfl,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
      rfl]
    rw [inv_mul_lt_iff₀ hr₀, mul_one]
    exact hn
  have hgInt : Integrable (fun x => g x * u x) volume :=
    (hgL2.integrable_mul u.memL2).mono_measure (le_of_eq Measure.restrict_univ.symm)
  have hlim := scalar_cutoff_pairing_tendsto hgInt hqSmooth hqRange hqOne
  have hErr : Tendsto error atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ) / 2)).comp hrLim
    simpa only [error, Function.comp_apply, Real.rpow_eq_pow, neg_div, mul_zero, zero_mul] using
      ((h.const_mul (C * (nu.1 + K * B))).mul_const (lpNorm u.toFun 2 volume)).mul_const _
  exact le_of_tendsto_of_tendsto (by simpa only [neg_zero] using hErr.neg) hlim (.of_forall hbound')

end SpontaneousStochasticity.Scalar
