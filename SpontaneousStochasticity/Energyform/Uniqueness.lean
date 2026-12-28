module

public import SpontaneousStochasticity.Energyform.WeakOperators
import SpontaneousStochasticity.Energyform.EnergyIdentity

/-! # Uniqueness and stability of the whole-space weak resolvent -/

public section

namespace SpontaneousStochasticity.Energyform

open Homogenization Interfaces.Energyform MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal RealInnerProductSpace

variable {d : ℕ} {gamma : ℝ} {hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32} {j : OmegaReg d gamma}
  {nu : {v : ℝ // 0 < v}} {lam : ℝ}

/-- Subtraction of two weak resolvents subtracts their loads. -/
theorem wholeWeakResolvent_sub {f g : ScalarL2 (Set.univ : Set (Vec d))} {u v : ScalarL2 (Set.univ : Set (Vec d)) ×
      HilbertVectorL2 (Set.univ : Set (Vec d))}
    (hu : isWholeSpaceWeakResolvent hg j nu lam f (u.1, wholeGradientIso u.2))
    (hv : isWholeSpaceWeakResolvent hg j nu lam g (v.1, wholeGradientIso v.2)) :
    isWholeSpaceWeakResolvent hg j nu lam (f - g)
      ((u - v).1, wholeGradientIso (u - v).2) := by
  rw [wholeWeakResolvent_iff_tests] at hu hv ⊢
  exact ⟨(h1GraphClosedSubmodule (U := Set.univ)).toSubmodule.sub_mem hu.1 hv.1, fun φ => by rw [map_sub, hu.2 φ, hv.2 φ, inner_sub_left]⟩

/-- The two (L^2) bounds furnished by the energy identity. -/
theorem wholeWeakResolvent_norm_bounds (hd : 2 ≤ d) (hlam : 0 < lam)
    {f : ScalarL2 (Set.univ : Set (Vec d))} {u : ScalarL2 (Set.univ : Set (Vec d)) ×
      HilbertVectorL2 (Set.univ : Set (Vec d))}
    (hu : isWholeSpaceWeakResolvent hg j nu lam f (u.1, wholeGradientIso u.2)) :
    ‖u.1‖ ≤ lam⁻¹ * ‖f‖ ∧
      ‖u.2‖ ≤ Real.sqrt (nu.1⁻¹ * lam⁻¹) * ‖f‖ := by
  have he := dissResolventEnergyStmt_cond d hd gamma hg j nu lam hlam f
    (u.1, wholeGradientIso u.2) hu
  change lam * ‖u.1‖ ^ 2 + nu.1 * ‖wholeGradientIso u.2‖ ^ 2 = ∫ x, f x * u.1 x at he
  rw [LinearIsometryEquiv.norm_map] at he
  have hi : (∫ x, f x * u.1 x) = inner ℝ f u.1 := by
    rw [scalarInner_eq_integral, Measure.restrict_univ]
  rw [hi] at he
  have he' := he.le.trans (real_inner_le_norm f u.1)
  have hn := mul_nonneg nu.property.le (sq_nonneg ‖u.2‖)
  have hL : ‖u.1‖ ≤ lam⁻¹ * ‖f‖ := by
    apply (le_inv_mul_iff₀ hlam).2
    rcases (norm_nonneg u.1).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact norm_nonneg _
    · apply (mul_le_mul_iff_right₀ h).1
      linarith only [he', hn, show lam * ‖u.1‖ ^ 2 = lam * ‖u.1‖ * ‖u.1‖ by ring]
  refine ⟨hL, ?_⟩
  have hG : nu.1 * ‖u.2‖ ^ 2 ≤ lam⁻¹ * ‖f‖ ^ 2 := by
    calc
      _ ≤ ‖f‖ * ‖u.1‖ := (le_add_of_nonneg_left (mul_nonneg hlam.le (sq_nonneg _))).trans he'
      _ ≤ ‖f‖ * (lam⁻¹ * ‖f‖) := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
      _ = _ := by ring
  have hs : ‖u.2‖ ^ 2 ≤ (nu.1⁻¹ * lam⁻¹) * ‖f‖ ^ 2 := by
    rw [mul_assoc, le_inv_mul_iff₀ nu.property]
    exact hG
  have hcoef : 0 ≤ nu.1⁻¹ * lam⁻¹ := mul_nonneg (inv_nonneg.mpr nu.property.le)
    (inv_nonneg.mpr hlam.le)
  simpa only [Real.sqrt_mul hcoef, Real.sqrt_sq (norm_nonneg u.2), Real.sqrt_sq (norm_nonneg f)]
    using Real.sqrt_le_sqrt hs

/-- The energy identity for the homogeneous difference determines both
the value and gradient classes of a whole-space solution. -/
theorem dissResolvent_unique (hd : 2 ≤ d) (hlam : 0 < lam) {f : ScalarL2 (Set.univ : Set (Vec d))}
    {u v : ScalarL2 (Set.univ : Set (Vec d)) ×
       Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (hu : isWholeSpaceWeakResolvent hg j nu lam f u)
    (hv : isWholeSpaceWeakResolvent hg j nu lam f v) : u = v := by
  let U : ScalarL2 (Set.univ : Set (Vec d)) ×
      HilbertVectorL2 (Set.univ : Set (Vec d)) := (u.1, wholeGradientIso.symm u.2)
  let V : ScalarL2 (Set.univ : Set (Vec d)) ×
      HilbertVectorL2 (Set.univ : Set (Vec d)) := (v.1, wholeGradientIso.symm v.2)
  have hU : isWholeSpaceWeakResolvent hg j nu lam f (U.1, wholeGradientIso U.2) := by
    simpa only [U, LinearIsometryEquiv.apply_symm_apply, Prod.mk.eta] using hu
  have hV : isWholeSpaceWeakResolvent hg j nu lam f (V.1, wholeGradientIso V.2) := by
    simpa only [V, LinearIsometryEquiv.apply_symm_apply, Prod.mk.eta] using hv
  obtain ⟨h₁, h₂⟩ := wholeWeakResolvent_norm_bounds hd hlam (wholeWeakResolvent_sub hU hV)
  simp only [sub_self, norm_zero, mul_zero, norm_le_zero_iff, Prod.fst_sub, Prod.snd_sub,
    sub_eq_zero] at h₁ h₂
  exact Prod.ext h₁ (wholeGradientIso.symm.injective h₂)

end SpontaneousStochasticity.Energyform
