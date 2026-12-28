module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Continuous dependence in the Lax–Milgram theorem -/

public section

namespace SpontaneousStochasticity.Viscous

open Filter
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable section

local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The solution with the given Hilbert-space representative of the forcing. -/
noncomputable def coerciveFormSolution {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : IsCoercive B) (F : E) : E :=
  hB.continuousLinearEquivOfBilin.symm F

theorem coerciveFormSolution_spec {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : IsCoercive B) (F v : E) : B (coerciveFormSolution hB F) v = inner ℝ F v := by
  rw [← hB.continuousLinearEquivOfBilin_apply]
  unfold coerciveFormSolution
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem coerciveFormSolution_unique {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : IsCoercive B) {F u : E} (hu : ∀ v, B u v = inner ℝ F v) :
    u = coerciveFormSolution hB F := by
  unfold coerciveFormSolution
  exact (ContinuousLinearEquiv.eq_symm_apply _).2
    (hB.unique_continuousLinearEquivOfBilin fun w => (hu w).symm).symm

private theorem coerciveFormSolution_dist_bound {B A : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : IsCoercive B) (hA : IsCoercive A)
    {c : ℝ} (hc : 0 < c) (hBc : ∀ w, c * ‖w‖ * ‖w‖ ≤ B w w) (F G : E) :
    dist (coerciveFormSolution hB F) (coerciveFormSolution hA G) ≤
      (‖F - G‖ + ‖B - A‖ * ‖coerciveFormSolution hA G‖) / c := by
  let u := coerciveFormSolution hB F
  let v := coerciveFormSolution hA G
  let w := u - v
  have he : B w w = inner ℝ (F - G) w - (B - A) v w := by
    change B (u - v) w = _
    simp only [map_sub, sub_apply, inner_sub_left]
    change B (coerciveFormSolution hB F) w - B v w =
      inner ℝ F w - inner ℝ G w - (B v w - A (coerciveFormSolution hA G) w)
    rw [coerciveFormSolution_spec hB, coerciveFormSolution_spec hA]
    ring
  change dist u v ≤ (‖F - G‖ + ‖B - A‖ * ‖v‖) / c
  rw [dist_eq_norm]
  change ‖w‖ ≤ _
  rcases (norm_nonneg w).eq_or_lt with hzero | hw
  · rw [← hzero]
    exact div_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hc.le
  · have hflux : -(B - A) v w ≤ ‖B - A‖ * ‖v‖ * ‖w‖ := by
      exact (neg_le_abs _).trans (((B - A) v).le_opNorm w |>.trans
        (mul_le_mul_of_nonneg_right ((B - A).le_opNorm v) (norm_nonneg _)))
    have hload := real_inner_le_norm (F - G) w
    have hbound : c * ‖w‖ * ‖w‖ ≤ (‖F - G‖ + ‖B - A‖ * ‖v‖) * ‖w‖ := by
      rw [add_mul]
      exact (hBc w).trans (he.le.trans (sub_le_iff_le_add.mpr (by linarith only [hload, hflux])))
    exact (le_div_iff₀ hc).2 ((calc
      ‖w‖ * c = c * ‖w‖ := mul_comm _ _
      _ ≤ _ := le_of_mul_le_mul_right hbound hw))

/-- Coercive solutions depend continuously on the form and forcing as long
as the positive coercivity constants admit a positive continuous choice. -/
theorem continuous_coerciveFormSolution {P : Type*} [TopologicalSpace P]
    {B : P → E →L[ℝ] E →L[ℝ] ℝ} (hB : Continuous B)
    {F : P → E} (hF : Continuous F)
    {c : P → ℝ} (hc : Continuous c) (hpos : ∀ p, 0 < c p)
    (hbound : ∀ p w, c p * ‖w‖ * ‖w‖ ≤ B p w w) :
    Continuous (fun p => coerciveFormSolution ⟨c p, hpos p, hbound p⟩ (F p)) := by
  let u := fun p => coerciveFormSolution ⟨c p, hpos p, hbound p⟩ (F p)
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun q => (‖F q - F p‖ + ‖B q - B p‖ * ‖u p‖) / c q)
      (𝓝 p) (𝓝 0) := by
    have hh := ((((hF.sub (continuous_const (y := F p))).norm).add
      (((hB.sub (continuous_const (y := B p))).norm).mul (continuous_const (y := ‖u p‖)))).div hc
      (fun q => (hpos q).ne')).continuousAt (x := p)
    change Tendsto (fun q => (‖F q - F p‖ + ‖B q - B p‖ * ‖u p‖) / c q)
      (𝓝 p) (𝓝 ((‖F p - F p‖ + ‖B p - B p‖ * ‖u p‖) / c p)) at hh
    simpa only [sub_self, norm_zero, zero_mul, add_zero, zero_div] using hh
  exact squeeze_zero (fun q => dist_nonneg)
    (fun q => coerciveFormSolution_dist_bound _ _ (hpos q) (hbound q) (F q) (F p)) hlim

end

end SpontaneousStochasticity.Viscous
