module

public import SpontaneousStochasticity.Deductions.InterfacesRemarks
import SpontaneousStochasticity.Deductions.EndpointRemarks.HolderEnergy
import SpontaneousStochasticity.Domain.EndpointInputs
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Local Hölder regularity gives the critical Sobolev regularity -/

public section

namespace SpontaneousStochasticity.Deductions.EndpointRemarks

open Filter Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology

variable {d : ℕ}

private theorem continuousAt_of_holder {E : Type*} [PseudoMetricSpace E] {f : E → ℝ}
    {x : E} {C β : ℝ} (hβ : 0 < β) (h : ∀ᶠ y in 𝓝 x, |f y - f x| ≤ C * dist y x ^ β) :
    ContinuousAt f x := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd : Tendsto (fun y : E => dist y x) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : E => dist y x) := continuous_id.dist continuous_const
    simpa only [dist_self] using (hc.continuousAt (x := x)).tendsto
  have ht := (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.comp hd
  have hz : Tendsto (fun y : E => C * dist y x ^ β) (𝓝 x) (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hβ.ne', mul_zero] using
      (tendsto_const_nhds (x := C)).mul ht
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (h.mono fun y hy => by rwa [Real.dist_eq]) hz

private theorem close_holder_cutoff {U : Opens (Vec d)} {f : Vec d → ℝ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hβ₁ : β ≤ 1) (ξ : 𝓓(U, ℝ))
    (hf : ∀ x ∈ U, ∃ V ∈ 𝓝 x, V ⊆ (U : Set (Vec d)) ∧ ∃ C ≥ (0 : ℝ),
      ∀ y ∈ V, ∀ z ∈ V, |f y - f z| ≤ C * dist y z ^ α) :
    ∃ B ≥ (0 : ℝ), ∀ x y, |ξ y * f y - ξ x * f x| ≤ B * dist y x ^ β := by
  classical
  let K := tsupport (⇑ξ)
  let g := fun x => ξ x * f x
  have hg₀ (x : Vec d) (hx : x ∉ K) : g x = 0 := by
    simp [g, image_eq_zero_of_notMem_tsupport hx]
  have hgc : HasCompactSupport g := ξ.hasCompactSupport.mul_right
  obtain ⟨L, hL⟩ := ξ.contDiff.lipschitzWith_of_hasCompactSupport ξ.hasCompactSupport (by simp)
  obtain ⟨A, hA⟩ := ξ.hasCompactSupport.exists_bound_of_continuous ξ.continuous
  let A₀ := max A 0
  have hξ (x : Vec d) : |ξ x| ≤ A₀ := (hA x).trans (le_max_left ..)
  have hlocal (x : K) : ∃ V : Set (Vec d), IsOpen V ∧ x.1 ∈ V ∧ ∃ C ≥ (0 : ℝ),
      ∀ y ∈ V, ∀ z ∈ V, |g y - g z| ≤ C * dist y z ^ β := by
    obtain ⟨V, hV, _, C, hC, hbound⟩ := hf x.1 (ξ.tsupport_subset x.2)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
    let r₀ := min r (1 / 2)
    have hr₀ : 0 < r₀ := lt_min hr (by norm_num)
    have hsub : Metric.ball x.1 r₀ ⊆ V := (Metric.ball_subset_ball (min_le_left ..)).trans hball
    have hu (z : Vec d) (hz : z ∈ Metric.ball x.1 r₀) : |f z| ≤ |f x.1| + C := by
      have hh := hbound z (hsub hz) x.1 (hsub (Metric.mem_ball_self hr₀))
      have hd : dist z x.1 ≤ 1 := (Metric.mem_ball.mp hz).le.trans
        ((min_le_right ..).trans (by norm_num))
      have hh' := mul_le_mul_of_nonneg_left (Real.rpow_le_one (dist_nonneg) hd (hβ.le.trans hβα)) hC
      linarith only [hh, hh', abs_sub_abs_le_abs_sub (f z) (f x.1)]
    refine ⟨Metric.ball x.1 r₀, Metric.isOpen_ball, Metric.mem_ball_self hr₀,
      A₀ * C + (L : ℝ) * (|f x.1| + C), by dsimp [A₀]; positivity, fun y hy z hz => ?_⟩
    have hd : dist y z ≤ 1 := by
      have htri := dist_triangle y x.1 z
      rw [dist_comm x.1 z] at htri
      have h₁ := (Metric.mem_ball.mp hy).le.trans (min_le_right r (1 / 2))
      have h₂ := (Metric.mem_ball.mp hz).le.trans (min_le_right r (1 / 2))
      linarith
    have hpow (t : ℝ) (ht : β ≤ t) : dist y z ^ t ≤ dist y z ^ β := by
      rcases eq_or_ne y z with rfl | hyz
      · simp [Real.zero_rpow hβ.ne', Real.zero_rpow (hβ.trans_le ht).ne']
      · exact Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hyz) hd ht
    have hlip : |ξ y - ξ z| ≤ (L : ℝ) * dist y z ^ β := by
      refine (hL.dist_le_mul y z).trans ?_
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      simpa only [Real.rpow_one] using hpow 1 hβ₁
    have hf' := (hbound y (hsub hy) z (hsub hz)).trans
      (mul_le_mul_of_nonneg_left (hpow α hβα) hC)
    change |ξ y * f y - ξ z * f z| ≤ _
    rw [show ξ y * f y - ξ z * f z = ξ y * (f y - f z) + (ξ y - ξ z) * f z by ring]
    calc
      _ ≤ |ξ y| * |f y - f z| + |ξ y - ξ z| * |f z| := by
        simpa only [abs_mul] using abs_add_le (ξ y * (f y - f z)) ((ξ y - ξ z) * f z)
      _ ≤ A₀ * (C * dist y z ^ β) + ((L : ℝ) * dist y z ^ β) * (|f x.1| + C) :=
        add_le_add (mul_le_mul (hξ y) hf' (abs_nonneg _) (le_max_right ..))
          (mul_le_mul hlip (hu z hz) (abs_nonneg _) (by positivity))
      _ = _ := by ring
  choose V hVo hV C hC hosc using hlocal
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun x => by
    by_cases hx : x ∈ K
    · let i : K := ⟨x, hx⟩
      have hv : ∀ᶠ y in 𝓝 x, y ∈ V i := (hVo i).mem_nhds (hV i)
      exact continuousAt_of_holder hβ <| hv.mono fun y hy => hosc i y hy x (hV i)
    · have hK : ∀ᶠ y in 𝓝 x, y ∉ K := (isClosed_tsupport (⇑ξ)).isOpen_compl.mem_nhds hx
      exact (continuousAt_const (y := (0 : ℝ))).congr (hK.mono fun y hy => (hg₀ y hy).symm)
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg
  let M₀ := max M 0
  have hM₀ (x : Vec d) : |g x| ≤ M₀ := (hM x).trans (le_max_left ..)
  have hcov : K ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hV ⟨x, hx⟩⟩
  obtain ⟨I, hI⟩ := ξ.hasCompactSupport.isCompact.elim_finite_subcover V hVo hcov
  let W (i : I) := V i
  have hW : K ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hI hx)
    obtain ⟨hiI, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hiI⟩, hxi⟩
  obtain ⟨r, hr, hLeb⟩ :=
    lebesgue_number_lemma_of_metric ξ.hasCompactSupport.isCompact (fun i : I => hVo i) hW
  let B := ∑ i ∈ I, C i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hC i
  let D := 2 * M₀ / r ^ β
  have hD : 0 ≤ D := by dsimp [D, M₀]; positivity
  have hnear (x y : Vec d) (hx : x ∈ K) (hxy : dist y x < r) :
      |g y - g x| ≤ B * dist y x ^ β := by
    obtain ⟨i, hi⟩ := hLeb x hx
    refine (hosc i y (hi hxy) x (hi (Metric.mem_ball_self hr))).trans ?_
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hC j) i.2) (by positivity)
  refine ⟨B + D, add_nonneg hB hD, fun x y => ?_⟩
  rcases lt_or_ge (dist y x) r with hxy | hxy
  · have hsmall : |g y - g x| ≤ B * dist y x ^ β := by
      by_cases hx : x ∈ K
      · exact hnear x y hx hxy
      by_cases hy : y ∈ K
      · rw [abs_sub_comm, dist_comm]
        exact hnear y x hy (by rwa [dist_comm])
      rw [hg₀ x hx, hg₀ y hy, sub_self, abs_zero]
      positivity
    exact hsmall.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity))
  · have hlarge : |g y - g x| ≤ |g y| + |g x| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (g y) 0 (g x)
    have hm : |g y - g x| ≤ 2 * M₀ := by linarith only [hlarge, hM₀ x, hM₀ y]
    have hpow := Real.rpow_le_rpow hr.le hxy hβ.le
    have he : D * r ^ β = 2 * M₀ := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne'
    rw [← he] at hm
    exact hm.trans (mul_le_mul (le_add_of_nonneg_left hB) hpow (by positivity) (by positivity))

/-- The Hölder gain above the critical order makes every smooth
localization square integrable with the critical Bessel weight. -/
theorem localSobolev_of_localHolder [NeZero d] {s α : ℝ} {U : Opens (Vec d)}
    {u : Vec d → ℝ} (hs : 0 < s) (hs₁ : s < 1) (hα : s < α) (hu : LocalHolder α U u) :
    MemLocalSobolev s U u := by
  obtain ⟨f, huf, hlocal⟩ := hu
  obtain ⟨β, hsβ, hβ⟩ := exists_between (lt_min hα hs₁)
  have hβα := hβ.le.trans (min_le_left α 1)
  have hβ₁ := hβ.le.trans (min_le_right α 1)
  intro ξ
  obtain ⟨C, hC, hosc⟩ :=
    close_holder_cutoff (hs.trans hsβ) hβα hβ₁ ξ hlocal
  let E := EuclideanSpace ℝ (Fin d)
  let e : E ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let f₀ (x : Vec d) := ξ x * f x
  have hf₀ : Continuous f₀ := continuous_iff_continuousAt.mpr fun x =>
    continuousAt_of_holder (hs.trans hsβ) (.of_forall (hosc x))
  let g : E → ℂ := Complex.ofRealCLM ∘ f₀ ∘ e
  have hg : Continuous g := Complex.ofRealCLM.continuous.comp (hf₀.comp e.continuous)
  have hgc : HasCompactSupport g :=
    (ξ.hasCompactSupport.mul_right.comp_homeomorph e.toHomeomorph).comp_left (map_zero _)
  have hgH (x y : E) : ‖g y - g x‖ ≤ (C * ‖e.toContinuousLinearMap‖ ^ β) * ‖y - x‖ ^ β := by
    change ‖Complex.ofReal (f₀ (e y)) - Complex.ofReal (f₀ (e x))‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (hosc (e x) (e y)).trans ?_
    rw [dist_eq_norm, ← map_sub, mul_assoc, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (e.toContinuousLinearMap.le_opNorm _) (hs.trans hsβ).le) hC
  obtain ⟨w, v, hw, hv⟩ := exists_holder_bessel hs hs₁ hsβ hg hgc hgH
  refine ⟨‖v‖, w, v, ?_, hv, le_rfl⟩
  have hu' := (ae_restrict_iff' U.isOpen.measurableSet).1 huf
  have hua := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae hu'
  filter_upwards [hw, hua] with x hx hxe
  rw [hx]
  change Complex.ofReal (ξ (WithLp.ofLp x) * f (WithLp.ofLp x)) = _
  by_cases hxU : WithLp.ofLp x ∈ (U : Set (Vec d))
  · rw [hxe hxU]
  · have hz : ξ (WithLp.ofLp x) = 0 := ξ.zero_on_compl hxU
    rw [hz, zero_mul, zero_mul]

end SpontaneousStochasticity.Deductions.EndpointRemarks
