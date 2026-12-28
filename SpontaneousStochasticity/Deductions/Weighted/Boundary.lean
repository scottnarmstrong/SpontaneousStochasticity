module

public import SpontaneousStochasticity.PathResults.Weighted.Boundary
import SpontaneousStochasticity.PathResults.Weighted.Products
import Homogenization.Sobolev.Truncation.LevelSets
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy

/-! # The adjoint equation tested with a nonnegative function times a cutoff of the weight -/

public section

namespace SpontaneousStochasticity.Deductions.Weighted

open Homogenization MeasureTheory Filter Set DivergenceFormProcess.Form
open PathResults.Weighted
open scoped ENNReal Topology

variable {d : ℕ} {Q : Set (Vec d)}

private theorem weight_cutoff (hQ : IsOpenBoundedConvexDomain Q) (w : H10Function Q)
    (hw : ∀ᵐ x ∂volume.restrict Q, 0 ≤ w x) (m : ℝ) (hm : 0 ≤ m) :
    ∃ b : H10Function Q, MemLp (⇑b.toH1Function) ∞ (volume.restrict Q) ∧
      (∀ᵐ x ∂volume.restrict Q, b x = min (m * w x) 1) ∧
      (∀ᵐ x ∂volume.restrict Q, b.toH1Function.grad x =
        if m * w x < 1 then m • w.toH1Function.grad x else 0) := by
  let a := (m • w).toH1Function
  obtain ⟨p, hp, hpg⟩ := exists_h1_max_sub_const hQ a 1
  let c := a - p
  have hc (x : Vec d) : c x = min (m * w x) 1 := by
    rw [H1Function.sub_toFun, hp]
    change m * w x - max (m * w x - 1) 0 = _
    rcases le_total (m * w x) 1 with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]
  obtain ⟨b, hb⟩ := memH10_of_abs_le hQ c (m • w) (by
    filter_upwards [hw] with x hx
    rw [hc, abs_of_nonneg (le_min (mul_nonneg hm hx) zero_le_one)]
    exact min_le_left _ _)
  have he : b.toH1Function.toFun =ᵐ[volume.restrict Q] c.toFun := EventuallyEq.of_eq hb
  refine ⟨b, memLp_top_of_bound b.toH1Function.memL2.aestronglyMeasurable 1 ?_,
    he.mono (fun x hx => hx.trans (hc x)), ?_⟩
  · filter_upwards [he, hw] with x hx hxw
    rw [Real.norm_eq_abs, hx, hc, abs_of_nonneg (le_min (mul_nonneg hm hxw) zero_le_one)]
    exact min_le_right _ _
  filter_upwards [h1grad_ae_eq_of_toFun_ae_eq hQ.isOpen he, hpg,
    grad_ae_zero_on_level_set hQ a 1] with x hx hy hz
  rw [hx, H1Function.sub_grad]
  change m • w.toH1Function.grad x - p.grad x = _
  rw [hy]
  by_cases h : m * w x < 1
  · rw [ite_eq_left h, indicator_of_notMem
      (show x ∉ {y | 1 < a.toFun y} from not_lt_of_ge h.le), sub_zero]
  · rw [ite_eq_right h]
    rcases (le_of_not_gt h).eq_or_lt with heq | hlt
    · have hzero : m • w.toH1Function.grad x = 0 := hz heq.symm
      rw [indicator_of_notMem (show x ∉ {y | 1 < a.toFun y} from heq.not_lt), sub_zero, hzero]
    · rw [indicator_of_mem (show x ∈ {y | 1 < a.toFun y} from hlt)]
      exact sub_self _

/-- A nonnegative zero-trace weight with nonnegative load satisfies the
adjoint inequality on every bounded nonnegative Sobolev test. -/
theorem adjoint_nonpos (hQ : IsOpenBoundedConvexDomain Q)
    {a : CoeffField d} (w : H10Function Q) (hw : ∀ᵐ x ∂volume.restrict Q, 0 ≤ w x)
    {η : Vec d → ℝ} (hη : MemScalarL2 Q η) (hpos : ∀ᵐ x ∂volume.restrict Q, 0 ≤ η x)
    {c : ℝ} (he : IsScalarForcedWeakSolution a Q (fun x => η x - c * w x) w.toH1Function)
    (hF : MemVectorL2 Q (fun x => matVecMul (a x) (w.toH1Function.grad x)))
    (ha : ∀ x p, 0 ≤ vecDot (matVecMul (a x) p) p)
    (s : H1Function Q) (hs : ∀ᵐ x ∂volume.restrict Q, 0 ≤ s x)
    (hsTop : MemLp (⇑s) ∞ (volume.restrict Q)) :
    (∫ x in Q, PathResults.Weighted.residual a (fun y => η y - c * w y) w.toH1Function s x) ≤ 0 := by
  let R := PathResults.Weighted.residual a (fun y => η y - c * w y) w.toH1Function
  let M := fun x => η x * s x
  let D := fun x => R s x + M x
  let ψ (n : ℕ) (x : Vec d) := min (((n : ℝ) + 1) * w x) 1
  have iM : IntegrableOn M Q := hη.integrable_mul s.memL2
  have iD : IntegrableOn D Q := (residual_integrable he hF s).add iM
  have hψ (n : ℕ) : ∀ᵐ x ∂volume.restrict Q, 0 ≤ ψ n x ∧ ψ n x ≤ 1 :=
    hw.mono fun x hx => ⟨le_min (mul_nonneg (by positivity) hx) zero_le_one, min_le_right _ _⟩
  have iψ (n : ℕ) : IntegrableOn (fun x => ψ n x * D x) Q := by
    have hm : AEStronglyMeasurable (ψ n) (volume.restrict Q) :=
      ((w.toH1Function.memL2.aemeasurable.const_mul _).min aemeasurable_const).aestronglyMeasurable
    refine Integrable.mono iD (hm.mul iD.aestronglyMeasurable) ?_
    filter_upwards [hψ n] with x hx
    rw [norm_mul, Real.norm_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  have hb (n : ℕ) : (∫ x in Q, ψ n x * D x) ≤ ∫ x in Q, M x := by
    let m : ℝ := (n : ℝ) + 1
    have hm : 0 ≤ m := by dsimp [m]; positivity
    obtain ⟨b, hbTop, hbv, hbg⟩ := weight_cutoff hQ w hw m hm
    obtain ⟨t, htv, htg, _⟩ := bounded_h10_mul_h1 hQ b s hbTop hsTop
    have iR := residual_integrable he hF t.toH1Function
    calc
      _ ≤ ∫ x in Q, R t.toH1Function x + M x := by
        apply integral_mono_ae (iψ n) (iR.add iM)
        filter_upwards [hbv, hbg, htv, htg, hψ n, hs, hpos] with x hv hg htv htg hψx hsx hηx
        change b x = ψ n x at hv
        dsimp only [Pi.add_apply, D, R, PathResults.Weighted.residual, M]
        rw [htv, htg, hv, vecDot_add_right, vecDot_smul_right, vecDot_smul_right]
        have hcross : 0 ≤ s x * vecDot (matVecMul (a x) (w.toH1Function.grad x))
            (b.toH1Function.grad x) := by
          rw [hg]
          split
          · rw [vecDot_smul_right]
            exact mul_nonneg hsx (mul_nonneg hm (ha x _))
          · rw [vecDot_zero_right, mul_zero]
        have hload := mul_nonneg (mul_nonneg hηx hsx) (sub_nonneg.mpr hψx.2)
        linarith only [hcross, hload,
          show η x * s x * (1 - ψ n x) = η x * s x - ψ n x * (η x * s x) by ring,
          show ψ n x * (vecDot (matVecMul (a x) (w.toH1Function.grad x)) (s.grad x) -
              (η x - c * w x) * s x + η x * s x) =
            ψ n x * vecDot (matVecMul (a x) (w.toH1Function.grad x)) (s.grad x) -
              (η x - c * w x) * (ψ n x * s x) + ψ n x * (η x * s x) by ring]
      _ = _ := by
        rw [integral_add iR iM, show (∫ x in Q, R t.toH1Function x) = 0 from
          residual_zero hQ he hF _ ⟨t, rfl⟩, zero_add]
  have hlim : Tendsto (fun n => ∫ x in Q, ψ n x * D x) atTop (𝓝 (∫ x in Q, D x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖D x‖)
      (fun n => (iψ n).aestronglyMeasurable) iD.norm ?_ ?_
    · intro n
      filter_upwards [hψ n] with x hx
      rw [norm_mul, Real.norm_of_nonneg hx.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hx.2
    · filter_upwards [hw, grad_ae_zero_on_level_set hQ w.toH1Function 0] with x hx hg
      rcases hx.eq_or_lt with hz | hp
      · have hD : D x = 0 := by
          dsimp only [Pi.add_apply, D, R, PathResults.Weighted.residual, M]
          rw [hg hz.symm, matVecMul_zero, vecDot_zero_left, ← hz]
          ring
        simp only [hD, mul_zero]
        exact tendsto_const_nhds
      · apply tendsto_const_nhds.congr'
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / w x))]
          with n hn
        have h : 1 ≤ ((n : ℝ) + 1) * w x :=
          (div_le_iff₀ hp).mp (hn.trans (le_add_of_nonneg_right zero_le_one))
        change D x = min (((n : ℝ) + 1) * w x) 1 * D x
        rw [min_eq_right h, one_mul]
  have h := le_of_tendsto hlim (Eventually.of_forall hb)
  unfold D at h
  rw [integral_add (residual_integrable he hF s) iM] at h
  exact nonpos_of_add_le_left h

end SpontaneousStochasticity.Deductions.Weighted
