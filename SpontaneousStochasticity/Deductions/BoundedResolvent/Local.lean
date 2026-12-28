module

public import SpontaneousStochasticity.Deductions.InterfacesRemarks
import SpontaneousStochasticity.Holderlocal.ClosedRepresentative
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Local Hölder compactness and compatibility of representatives -/

public section

namespace SpontaneousStochasticity.Deductions.BoundedResolvent

open Homogenization MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology

/-- The uniform Hölder estimate survives strong L² convergence on a smaller open
set. Extend the pointwise limit from a dense set of full measure. -/
theorem holder_of_strong_limit {d : ℕ} {U V : Set (Vec d)} (hV : IsOpen V) (hVU : V ⊆ U)
    {u : ScalarL2 U} {w : ℕ → ScalarL2 U} (hw : Tendsto w atTop (𝓝 u))
    {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K) (f : ℕ → Vec d → ℝ)
    (hf : ∀ n, f n =ᵐ[volume.restrict V] ⇑(w n))
    (hH : ∀ n, ∀ x ∈ V, ∀ y ∈ V, |f n x - f n y| ≤ K * euclideanDist x y ^ α) :
    ∃ g : Vec d → ℝ, g =ᵐ[volume.restrict V] ⇑u ∧ ContinuousOn g V ∧
      ∀ x ∈ V, ∀ y ∈ V, |g x - g y| ≤ K * euclideanDist x y ^ α := by
  obtain ⟨I, _, hI⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  have hlim : ∀ᵐ x ∂volume.restrict V, Tendsto (fun n => f (I n) x) atTop (𝓝 (u x)) := by
    filter_upwards [ae_mono (Measure.restrict_mono hVU le_rfl) hI,
      ae_all_iff.mpr (fun n => hf (I n))] with x hx he
    exact hx.congr (fun n => (he n).symm)
  let S := {x | x ∈ V ∧ Tendsto (fun n => f (I n) x) atTop (𝓝 (u x))}
  have hs : ∀ᵐ x ∂volume.restrict V, x ∈ S :=
    (ae_restrict_mem hV.measurableSet).and hlim
  have hSV : S ⊆ V := fun x hx => hx.1
  have hVS : V ⊆ closure S := by
    intro x hx
    by_contra hx'
    let W := V \ closure S
    have hW : IsOpen W := hV.sdiff isClosed_closure
    have hnull : volume.restrict V W = 0 := measure_mono_null
      (fun z hz => show z ∉ S from fun h => hz.2 (subset_closure h)) (ae_iff.mp hs)
    rw [Measure.restrict_apply hW.measurableSet, inter_eq_left.mpr sdiff_subset] at hnull
    exact (hW.measure_pos volume ⟨x, hx, hx'⟩).ne' hnull
  have hbound : ∀ x ∈ S, ∀ y ∈ S, |u x - u y| ≤ K * euclideanDist x y ^ α := by
    intro x hx y hy
    exact le_of_tendsto' ((hx.2.sub hy.2).abs) (fun n => hH (I n) x hx.1 y hy.1)
  obtain ⟨g, hg, hc, hHg⟩ := Holderlocal.exists_closed_holderlocal_representative hα hK hbound
  exact ⟨g, hs.mono fun x hx => hg hx, hc.mono hVS,
    fun x hx y hy => hHg x (hVS hx) y (hVS hy)⟩

/-- Rational-centered inner triadic cubes whose larger cube has closure inside
an open set form an open cover of that set. -/
theorem exists_rational_cube {d : ℕ} {G : Set (Vec d)} (hG : IsOpen G) {x : Vec d} (hx : x ∈ G) :
    ∃ (q : Fin d → ℚ) (m : ℤ),
      x ∈ openCube (fun i => (q i : ℝ)) ((3 : ℝ) ^ (m - 1)) ∧
      closure (openCube (fun i => (q i : ℝ)) ((3 : ℝ) ^ m)) ⊆ G := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG x hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (show (3 : ℝ)⁻¹ < 1 by norm_num)
  let m : ℤ := -(n : ℤ)
  have hm : (3 : ℝ) ^ m < r := by simpa only [m, zpow_neg, zpow_natCast, inv_pow] using hn
  let a := (3 : ℝ) ^ m
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hsmall : (3 : ℝ) ^ (m - 1) = a / 3 := by rw [zpow_sub₀ (by norm_num), zpow_one]
  have hdense : DenseRange (fun q : Fin d → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := hdense.exists_dist_lt x (show 0 < a / 6 by positivity)
  refine ⟨q, m, ?_, ?_⟩
  · rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, hsmall]
    linarith only [hq]
  · rw [Classical.closure_openCube_eq_supClosedBall _ ha]
    intro y hy
    apply hball
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    have ht := dist_triangle y (fun i => (q i : ℝ)) x
    rw [dist_comm (fun i => (q i : ℝ)) x] at ht
    exact lt_of_le_of_lt ht (by linarith only [hy, hq, (show a < r from hm), ha])

/-- Continuous representatives on an open countable cover agree on overlaps.
Their common representative retains all local Hölder exponents. -/
theorem patch_holder {d : ℕ} {G : Opens (Vec d)} {ι : Type*} [Countable ι]
    (V : ι → Set (Vec d)) (hV : ∀ i, IsOpen (V i)) (hcover : (⋃ i, V i) = (G : Set (Vec d)))
    (u : ScalarL2 (G : Set (Vec d))) {α : ℝ} (hα : 0 < α)
    (hrep : ∀ i, ∃ (f : Vec d → ℝ) (K : ℝ), 0 ≤ K ∧
      f =ᵐ[volume.restrict (V i)] ⇑u ∧ ContinuousOn f (V i) ∧
        ∀ x ∈ V i, ∀ y ∈ V i, |f x - f y| ≤ K * euclideanDist x y ^ α) :
    ∀ a ∈ Ioc (0 : ℝ) α, LocalHolder a G (⇑u) := by
  classical
  choose f K hK hae hc hh using hrep
  have hsub (i : ι) : V i ⊆ (G : Set (Vec d)) := hcover ▸ subset_iUnion V i
  have hagree (i j : ι) : EqOn (f i) (f j) (V i ∩ V j) := by
    have hi : f i =ᵐ[volume.restrict (V i ∩ V j)] ⇑u :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hae i)
    have hj : f j =ᵐ[volume.restrict (V i ∩ V j)] ⇑u :=
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (hae j)
    have he := hi.trans hj.symm
    exact Measure.eqOn_open_of_ae_eq he ((hV i).inter (hV j))
      ((hc i).mono inter_subset_left) ((hc j).mono inter_subset_right)
  let g (x : Vec d) : ℝ := if h : ∃ i, x ∈ V i then f h.choose x else 0
  have hgi (i : ι) (x : Vec d) (hx : x ∈ V i) : g x = f i x := by
    have h : ∃ j, x ∈ V j := ⟨i, hx⟩
    simp only [g, dite_eq_left h]
    exact hagree h.choose i ⟨h.choose_spec, hx⟩
  have hga : (⇑u : Vec d → ℝ) =ᵐ[volume.restrict (G : Set (Vec d))] g := by
    have he : volume.restrict (G : Set (Vec d)) = volume.restrict (⋃ i, V i) := congrArg (volume.restrict) hcover.symm
    rw [he, ae_eq_restrict_iUnion_iff]
    intro i
    filter_upwards [hae i, ae_restrict_mem (hV i).measurableSet] with x hx hxV
    exact hx.symm.trans (hgi i x hxV).symm
  intro a ha
  refine ⟨g, hga, ?_⟩
  intro x hx
  change x ∈ (G : Set (Vec d)) at hx
  rw [← hcover] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  let W := V i ∩ Metric.ball x (1 / 2)
  have hW : W ∈ 𝓝 x := ((hV i).inter Metric.isOpen_ball).mem_nhds ⟨hi, Metric.mem_ball_self (by norm_num)⟩
  refine ⟨W, hW, inter_subset_left.trans (hsub i), K i * (d : ℝ) ^ α, mul_nonneg (hK i) (by positivity), ?_⟩
  intro y hy z hz
  have hdist : dist y z ≤ 1 := by
    have h := dist_triangle y x z
    rw [dist_comm x z] at h
    have hy' := Metric.mem_ball.mp hy.2
    have hz' := Metric.mem_ball.mp hz.2
    linarith only [h, hy', hz']
  have he : euclideanDist y z ≤ (d : ℝ) * dist y z := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec, dist_eq_norm]
    exact HilbertVec.norm_ofVec_le_mul_norm _
  rw [hgi i y hy.1, hgi i z hz.1]
  calc
    _ ≤ K i * euclideanDist y z ^ α := hh i y hy.1 z hz.1
    _ ≤ K i * ((d : ℝ) * dist y z) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (euclideanDist_nonneg _ _) he hα.le) (hK i)
    _ = (K i * (d : ℝ) ^ α) * dist y z ^ α := by rw [Real.mul_rpow (by positivity) dist_nonneg, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hK i) (by positivity))
      by_cases h : y = z
      · rw [h, dist_self, Real.zero_rpow hα.ne', Real.zero_rpow ha.1.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr h) hdist ha.2

end SpontaneousStochasticity.Deductions.BoundedResolvent
