module

public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A parabolic comparison principle for a truncated smooth subsolution -/

public section

namespace SpontaneousStochasticity.PathResults.Prescribed

open Homogenization Set Filter Topology

variable {d : ℕ}

private theorem second_nonpos {f g : ℝ → ℝ} {a : ℝ}
    (hm : IsLocalMax f 0) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : HasDerivAt g a 0) : a ≤ 0 := by
  by_contra! h
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope g 0 t :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2.eventually (lt_mem_nhds h)
  obtain ⟨δ, hδ, ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpos
  obtain ⟨b, hb, hfb⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hδ)).and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0 from
      (show ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 from hm).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g hb.1
    (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
    (fun t _ => hf t)
  have hc' : 0 < slope g 0 c := ht ⟨hc.1, hc.2.trans hb.2⟩
  rw [slope_def_field, hm.hasDerivAt_eq_zero (hf 0), sub_zero, sub_zero, he, sub_zero] at hc'
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfb) hb.1.le) hc.1.le)) hc'

private theorem along {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i : Fin d) (x : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • basisVec i))
      (euclideanCoordDeriv i f (x + t • basisVec i)) t := by
  have h : HasDerivAt (fun s : ℝ => x + s • basisVec i) (basisVec i) t := by
    simpa using (((hasDerivAt_id' t).smul_const (basisVec i)).const_add x)
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h)

private theorem lap_le {f g : Vec d → ℝ} {x : Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hm : IsLocalMax (fun y => f y - g y) x) :
    euclideanCoordLaplacian f x ≤ euclideanCoordLaplacian g x := by
  apply Finset.sum_le_sum
  intro i _
  apply sub_nonpos.mp
  have h : IsLocalMax (fun s : ℝ => f (x + s • basisVec i) - g (x + s • basisVec i)) 0 := by
    have hc : Continuous (fun s : ℝ => x + s • basisVec i) := by fun_prop
    have he : Tendsto (fun s : ℝ => x + s • basisVec i) (𝓝 0) (𝓝 x) := by
      simpa using hc.tendsto 0
    simpa [IsLocalMax, IsMaxFilter] using he.eventually
      (show ∀ᶠ y in 𝓝 x, f y - g y ≤ f x - g x from hm)
  refine second_nonpos h (fun t => (along hf i x t).sub (along hg i x t)) ?_
  simpa only [zero_smul, add_zero, euclideanCoordSecondDeriv, euclideanCoordDeriv] using!
    (along (contDiff_euclideanCoordDeriv hf i) i x 0).sub
      (along (contDiff_euclideanCoordDeriv hg i) i x 0)

private theorem left_deriv_nonneg {f : ℝ → ℝ} {a t : ℝ} (ht : 0 < t)
    (h : ∀ s ∈ Icc 0 t, f s ≤ f t) (hf : HasDerivAt f a t) : 0 ≤ a := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h s ⟨hs.1.le, hs.2.le⟩))
    (sub_nonpos.mpr hs.2.le)

/-- Compare a classical heat solution with the positive part of a smooth function.
The differential inequality is needed only where the function is positive. -/
theorem compare_positive {Q : Set (Vec d)} (ho : IsOpen Q) (hc : IsCompact (closure Q))
    {a : ℝ} (ha : 0 < a) {H B : ℝ → Vec d → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ closure Q))
    (hB : Continuous (Function.uncurry B))
    (hi : ∀ x ∈ closure Q, max 0 (B 0 x) ≤ H 0 x)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure Q, x ∉ Q → max 0 (B t x) ≤ H t x)
    (he : ∀ t ∈ Ioc (0 : ℝ) 1, ContDiff ℝ (⊤ : ℕ∞) (H t) ∧
      ∀ x ∈ Q, HasDerivAt (fun u => H u x) (a * euclideanCoordLaplacian (H t) x) t)
    (hs : ∀ t ∈ Ioc (0 : ℝ) 1, ContDiff ℝ (⊤ : ℕ∞) (B t) ∧
      ∀ x ∈ Q, 0 < B t x → ∃ v, HasDerivAt (fun u => B u x) v t ∧
        v ≤ a * euclideanCoordLaplacian (B t) x)
    (x : Vec d) (hx : x ∈ Q) : B 1 x ≤ H 1 x := by
  by_contra! h
  let ε := (B 1 x - H 1 x) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr h)
  let F (p : ℝ × Vec d) := max 0 (B p.1 p.2) - H p.1 p.2 - ε * p.1
  have hF : ContinuousOn F (Icc 0 1 ×ˢ closure Q) :=
    (((continuous_const.max hB).continuousOn).sub hH).sub
      (continuous_const.mul continuous_fst).continuousOn
  have hx' : ((1 : ℝ), x) ∈ Icc 0 1 ×ˢ closure Q := ⟨⟨zero_le_one, le_rfl⟩, subset_closure hx⟩
  obtain ⟨⟨t,z⟩, ⟨ht,hz⟩, hm⟩ := (isCompact_Icc.prod hc).exists_isMaxOn ⟨_, hx'⟩ hF
  have hp : 0 < F (t,z) := by
    refine lt_of_lt_of_le ?_ (hm hx')
    dsimp [F, ε]
    linarith only [h, le_max_right (0 : ℝ) (B 1 x)]
  change 0 < max 0 (B t z) - H t z - ε * t at hp
  have ht' : t ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨ht.1.lt_of_ne ?_, ht.2⟩
    rintro rfl
    linarith only [hi z hz, hp]
  have hz' : z ∈ Q := by
    by_contra hn
    linarith only [hb t ht z hz hn, hp, mul_nonneg hε.le ht.1]
  obtain ⟨C, hC, hcz, hle, v, hv, hsub⟩ :
      ∃ C : ℝ → Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) (C t) ∧
        C t z = max 0 (B t z) ∧ (∀ s y, C s y ≤ max 0 (B s y)) ∧
        ∃ v, HasDerivAt (fun u => C u z) v t ∧ v ≤ a * euclideanCoordLaplacian (C t) z := by
    by_cases hpos : 0 < B t z
    · exact ⟨B, (hs t ht').1, (max_eq_right hpos.le).symm, fun _ _ => le_max_right _ _,
        (hs t ht').2 z hz' hpos⟩
    · refine ⟨fun _ _ => 0, contDiff_const, (max_eq_left (le_of_not_gt hpos)).symm,
        fun _ _ => le_max_left _ _, 0, hasDerivAt_const _ _, ?_⟩
      have hz0 (i : Fin d) : euclideanCoordDeriv i (fun _ => 0) = fun _ => 0 := by
        funext w
        simp [euclideanCoordDeriv]
      simp [euclideanCoordLaplacian, euclideanCoordSecondDeriv, hz0]
  have hmax (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (y : Vec d) (hy : y ∈ closure Q) :
      C s y - H s y - ε * s ≤ C t z - H t z - ε * t := by
    rw [hcz]
    exact (sub_le_sub (sub_le_sub (hle s y) le_rfl) le_rfl).trans (hm (show (s,y) ∈ _ from ⟨hs,hy⟩))
  have hlap := lap_le hC (he t ht').1 (x := z) (by
    filter_upwards [ho.mem_nhds hz'] with y hy
    change C t y - H t y ≤ C t z - H t z
    linarith only [hmax t ht y (subset_closure hy)])
  have htder := left_deriv_nonneg ht'.1
    (fun s hst => hmax s ⟨hst.1, hst.2.trans ht.2⟩ z hz)
    ((hv.sub ((he t ht').2 z hz')).sub ((hasDerivAt_id' t).const_mul ε))
  linarith only [htder, hsub, mul_le_mul_of_nonneg_left hlap ha.le, hε]

end SpontaneousStochasticity.PathResults.Prescribed
