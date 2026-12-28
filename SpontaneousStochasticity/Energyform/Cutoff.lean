module

public import SpontaneousStochasticity.Interfaces.Energyform
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Resolvent.Energy
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Homogenization.CoarseGraining.ThetaEllipticity

/-! # The whole-space cutoff error -/

public section

namespace SpontaneousStochasticity.Energyform

open Homogenization Homogenization.Book.Ch02 Interfaces.Energyform MeasureTheory TopologicalSpace
open scoped Distributions ENNReal RealInnerProductSpace

variable {d : ℕ}

private theorem norm_smul_vec (c : ℝ) (x : Vec d) :
    vecNorm (c • x) = |c| * vecNorm x := by
  change ‖c • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ = _
  rw [norm_smul, Real.norm_eq_abs]
  rfl

private theorem abs_flux_le (a : Mat d) (p q : Vec d) :
    |vecDot (matVecMul a p) q| ≤ matrixOperatorNorm a * vecNorm p * vecNorm q :=
  (abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans
    (mul_le_mul_of_nonneg_right (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _)
      (vecNorm_nonneg q))

private theorem scalar_cauchy_schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  rw [← toReal_eLpNorm, ← Lp.norm_toLp f hf, ← toReal_eLpNorm, ← Lp.norm_toLp g hg]
  have h := real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, real_inner_comm]
  rfl

private theorem integral_norm_sq_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : α → E} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = lpNorm f 2 μ ^ 2 := by
  rw [← toReal_eLpNorm, ← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem cutoff_sqrt_bound {r Cj nu : ℝ} (hr : 1 ≤ r) (hj : 0 ≤ Cj)
    (hnu : 0 ≤ nu) {x : Vec d} (hx : vecNorm x < 2 * r) :
    nu + Cj * Real.sqrt (1 + vecNorm x) ≤ 2 * (nu + Cj) * Real.sqrt r := by
  have hs : 1 ≤ Real.sqrt r := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hr
  have hb : Real.sqrt (1 + vecNorm x) ≤ 2 * Real.sqrt r := by
    calc
      _ ≤ Real.sqrt (4 * r) := Real.sqrt_le_sqrt (by linarith only [hr, hx])
      _ = _ := by
        have hfour : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hfour]
  have hn := mul_le_mul_of_nonneg_left hs hnu
  have hc := mul_le_mul_of_nonneg_left hb hj
  nlinarith only [hn, hc, mul_nonneg hnu (Real.sqrt_nonneg r)]

private theorem cutoff_sqrt_mul_inv {r : ℝ} (hr : 0 < r) :
    Real.sqrt r * r⁻¹ = Real.rpow r (-(1 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hr]
  congr 1
  ring

private theorem cutoff_grad_bound (chi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : Vec d,
      vecNorm (fun i => fderiv ℝ (⇑chi) x (basisVec i)) ≤ B := by
  let G (x : Vec d) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i => fderiv ℝ (⇑chi) x (basisVec i))
  have hcont : Continuous G := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun i =>
      (chi.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcompact : HasCompactSupport G := by
    apply HasCompactSupport.of_support_subset_isCompact chi.hasCompactSupport
    intro x hx
    by_contra hn
    apply hx
    change WithLp.toLp 2 (fun i => fderiv ℝ (⇑chi) x (basisVec i)) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_fderiv_subset ℝ h))]
    rfl
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hcompact
  exact ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x => (hB x).trans (le_max_right _ _)⟩

private theorem cutoff_gradient_energy (nu : ℝ) {k : Mat d} (hk : matTranspose k = -k)
    (p : Vec d) :
    vecDot (matVecMul (nu • (1 : Mat d) + k) p) p = nu * vecNormSq p := by
  have h := Resolvent.killedWeak_flux_transpose hk nu p p
  simp only [sub_eq_add_neg, add_matVecMul, neg_matVecMul, matVecMul_smul_one,
    vecDot_add_left, vecDot_neg_left, vecDot_smul_left] at h ⊢
  have he : vecDot p p = vecNormSq p := rfl
  rw [← he]
  linarith only [h]

/-- The diagonal skew term cancels, leaving a cross term bounded by the
cutoff gradient and the square-root growth of the anchored stream. -/
theorem dissCutoffStmt_cond : dissCutoffStmt := by
  intro d hd chi hchi hchi01 _hchi1
  let : NeZero d := ⟨by omega⟩
  obtain ⟨B, hB, hgrad⟩ := cutoff_grad_bound chi
  refine ⟨4 * B, by positivity, ?_⟩
  intro gamma hg j Cj hCj hj nu u r hr
  have hnu : 0 < (nu : ℝ) := nu.property
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let η := dissipationCutoff (⇑chi) r
  let D (x : Vec d) : Vec d := fun i => fderiv ℝ η x (basisVec i)
  let a (x : Vec d) := nu.1 • (1 : Mat d) + anchoredStream hg j x
  let cross (x : Vec d) := (2 * η x * u x) * vecDot (matVecMul (a x) (u.grad x)) (D x)
  let v (x : Vec d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (u.grad x)
  have hscale : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => r⁻¹ • x) :=
    contDiff_id.const_smul _
  have hη : Continuous η := chi.continuous.comp hscale.continuous
  have hη01 x : 0 ≤ η x ∧ η x ≤ 1 := hchi01 (r⁻¹ • x)
  have hηD : Continuous D := by
    apply continuous_pi
    intro i
    exact (((chi.contDiff.comp hscale).continuous_fderiv
      (by simp)).clm_apply continuous_const)
  have hD (x : Vec d) : vecNorm (D x) ≤ B * r⁻¹ := by
    have he : D x = r⁻¹ • (fun i => fderiv ℝ (⇑chi) (r⁻¹ • x) (basisVec i)) := by
      funext i
      change fderiv ℝ ((⇑chi) <| r⁻¹ • ·) x (basisVec i) = _
      rw [fderiv_comp_smul]
      rfl
    rw [he, norm_smul_vec, abs_of_nonneg (inv_nonneg.mpr hr0.le), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hgrad _) (inv_nonneg.mpr hr0.le)
  let H := 4 * B * (nu.1 + Cj) * Real.rpow r (-(1 : ℝ) / 2)
  have hH : 0 ≤ H :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg hnu.le hCj)) (Real.rpow_nonneg hr0.le _)
  have hpoint (x : Vec d) : |cross x| ≤
      H * (|u x| * ‖v x‖) := by
    by_cases h : η x = 0
    · simp only [cross, h, mul_zero, zero_mul, abs_zero]
      exact mul_nonneg hH (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    have hmem : r⁻¹ • x ∈ tsupport (⇑chi) := subset_tsupport _ h
    have hx : vecNorm x < 2 * r := by
      have hh := hchi hmem
      change vecNorm (r⁻¹ • x) < 2 at hh
      rw [norm_smul_vec, abs_of_nonneg (inv_nonneg.mpr hr0.le), ← div_eq_inv_mul] at hh
      exact (div_lt_iff₀ hr0).1 hh
    have ha : matrixOperatorNorm (a x) ≤ 2 * (nu.1 + Cj) * Real.sqrt r := by
      have htri := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub
        (a x) (nu.1 • (1 : Mat d))
      dsimp only [a] at htri
      rw [add_sub_cancel_left, matrixOperatorNorm_smul_one_eq_of_nonneg nu.property.le] at htri
      exact htri.trans ((add_le_add_right (hj x) _).trans
        (cutoff_sqrt_bound hr hCj nu.property.le hx))
    have hflux := abs_flux_le (a x) (u.grad x) (D x)
    change _ ≤ matrixOperatorNorm (a x) * ‖v x‖ * vecNorm (D x) at hflux
    calc
      |cross x| = 2 * η x * |u x| * |vecDot (matVecMul (a x) (u.grad x)) (D x)| := by
        simp only [cross, abs_mul, abs_of_nonneg (hη01 x).1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * 1 * |u x| * ((2 * (nu.1 + Cj) * Real.sqrt r) * ‖v x‖ * (B * r⁻¹)) := by
        gcongr
        · exact (hη01 x).2
        · exact hflux.trans (mul_le_mul
            (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) (hD x)
            (vecNorm_nonneg _) (by positivity))
      _ = _ := by dsimp only [H]; rw [← cutoff_sqrt_mul_inv hr0]; ring
  have hu : MemLp (⇑u) 2 volume := by simpa only [MemL2On, volumeMeasureOn, Measure.restrict_univ] using u.memL2
  have huG' : MemLp u.grad 2 (volume : Measure (Vec d)) := by
    simpa only [MemVectorL2, volumeMeasureOn, Measure.restrict_univ] using u.grad_memVectorL2
  have hgradL2 : MemLp v 2 volume :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp_memLp' huG'
  have hηv : MemLp (fun x => η x • v x) 2 volume := by
    refine hgradL2.of_le (hη.aestronglyMeasurable.smul hgradL2.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη01 x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hη01 x).2
  have hdom : Integrable (fun x => |u x| * ‖v x‖) volume :=
    hu.norm.integrable_mul hgradL2.norm
  have haes (i k : Fin d) : AEStronglyMeasurable (fun x => a x i k) volume := by
    have hc : Continuous a :=
      continuous_const.add (Viscous.anchoredStream_continuous hg j)
    exact ((continuous_apply k).comp ((continuous_apply i).comp hc)).aestronglyMeasurable
  have hcoord (i : Fin d) : AEStronglyMeasurable (fun x => u.grad x i) volume :=
    (continuous_apply i).comp_aestronglyMeasurable huG'.aestronglyMeasurable
  have hcross : Integrable cross volume := by
    apply (hdom.const_mul H).mono'
    · unfold cross
      apply AEStronglyMeasurable.mul
      · exact (hη.aestronglyMeasurable.const_mul 2).mul hu.aestronglyMeasurable
      · unfold vecDot matVecMul
        apply Finset.aestronglyMeasurable_fun_sum
        intro i _
        apply AEStronglyMeasurable.mul
        · apply Finset.aestronglyMeasurable_fun_sum
          intro k _
          exact (haes i k).mul (hcoord k)
        · exact ((continuous_apply i).comp hηD).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hpoint x
  have hmain : ∀ x, vecDot (matVecMul (a x) (u.grad x))
      (η x ^ 2 • u.grad x + (2 * η x * u x) • D x) =
        nu.1 * ‖η x • v x‖ ^ 2 + cross x := by
    intro x
    rw [vecDot_add_right, vecDot_smul_right, vecDot_smul_right,
      cutoff_gradient_energy nu.1 (Viscous.anchoredStream_skew hg j x), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    rw [show ‖v x‖ ^ 2 = vecNormSq (u.grad x) from vecNorm_sq_eq_vecNormSq _]
    unfold cross
    ring
  change |(∫ x, vecDot (matVecMul (a x) (u.grad x))
    (η x ^ 2 • u.grad x + (2 * η x * u x) • D x)) -
      nu.1 * lpNorm (fun x => η x • v x) 2 volume ^ 2| ≤
    H * lpNorm (⇑u) 2 volume * lpNorm v 2 volume
  simp_rw [hmain]
  rw [integral_add ((memLp_two_iff_integrable_sq_norm hηv.aestronglyMeasurable).1 hηv |>.const_mul _) hcross,
    integral_const_mul, integral_norm_sq_eq hηv, add_sub_cancel_left]
  calc
    |∫ x, cross x| ≤ ∫ x, |cross x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, H * (|u x| * ‖v x‖) :=
      integral_mono hcross.abs (hdom.const_mul H) hpoint
    _ = H * (∫ x, |u x| * ‖v x‖) := integral_const_mul _ _
    _ ≤ _ := by
      calc
        _ ≤ H * (lpNorm (⇑u) 2 volume * lpNorm v 2 volume) := by
          apply mul_le_mul_of_nonneg_left _ hH
          change (∫ x, ‖u x‖ * ‖v x‖) ≤ _
          simpa only [lpNorm_norm hu.aestronglyMeasurable,
            lpNorm_norm hgradL2.aestronglyMeasurable] using
            scalar_cauchy_schwarz hu.norm hgradL2.norm
        _ = _ := (mul_assoc _ _ _).symm

end SpontaneousStochasticity.Energyform
