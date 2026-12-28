module

public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Essential intervals and point values on the closed cube -/

public section

namespace SpontaneousStochasticity.UniformRates.Continuity

open Filter Set MeasureTheory Homogenization Pairing Topology
open scoped ENNReal

variable {d : ℕ} {z : Vec d} {L : ℝ} {w : Vec d → ℝ}

/-- Select a value in every closed interval which contains the function
almost everywhere on a neighborhood. -/
private theorem selectValue (x : Vec d) {M : ℝ} (hw : ∀ᵐ y ∂volume, |w y| ≤ M) :
    ∃ t : ℝ, |t| ≤ M ∧ ∀ (U : Set (Vec d)), IsOpen U → x ∈ U →
      ∀ a b : ℝ, (∀ᵐ y ∂volume.restrict U, w y ∈ Icc a b) → t ∈ Icc a b := by
  let F := 𝓝 x ⊓ ae (volume : Measure (Vec d))
  have : F.NeBot := by
    refine inf_neBot_iff.mpr fun U hU V hV => ?_
    obtain ⟨O, hOU, hO, hx⟩ := mem_nhds_iff.mp hU
    have hne := (hO.measure_pos volume ⟨x, hx⟩).ne'
    have : NeZero (volume.restrict O) := ⟨by simpa using hne⟩
    obtain ⟨y, hy, hv⟩ := ((ae_restrict_mem (μ := volume) hO.measurableSet).and
      (ae_restrict_of_ae (show ∀ᵐ y ∂volume, y ∈ V from hV))).exists
    exact ⟨y, hOU hy, hv⟩
  have hmap : map w F ≤ 𝓟 (Icc (-M) M) :=
    le_principal_iff.mpr (mem_map.mpr ((hw.mono fun _ hy => abs_le.mp hy).filter_mono inf_le_right))
  obtain ⟨t, ht, hc⟩ := isCompact_Icc.exists_mapClusterPt hmap
  refine ⟨t, abs_le.mpr ht, ?_⟩
  intro U hU hx a b hab
  by_contra hn
  have hev : ∀ᶠ y in F, w y ∈ Icc a b := by
    filter_upwards [mem_inf_of_left (hU.mem_nhds hx),
      mem_inf_of_right ((ae_restrict_iff' hU.measurableSet).mp hab)] with y hy h
    exact h hy
  exact hc.frequently (isClosed_Icc.isOpen_compl.mem_nhds hn) (hev.mono fun _ h => not_not.mpr h)

private theorem zero_mem_interval (hL : 0 < L)
    (hw : ∀ y ∉ openCube z L, w y = 0)
    {x : Vec d} (hx : x ∉ openCube z L)
    {U : Set (Vec d)} (hU : IsOpen U) (hxu : x ∈ U)
    {a b : ℝ} (hab : ∀ᵐ y ∂volume.restrict U, w y ∈ Icc a b) : 0 ∈ Icc a b := by
  have hn : (U ∩ (closure (openCube z L))ᶜ).Nonempty := by
    apply mem_closure_iff.mp _ U hU hxu
    rw [closure_compl, Classical.closure_openCube_eq_supClosedBall z hL,
      interior_closedBall z (half_pos hL).ne', ← Classical.openCube_eq_supBall z hL]
    exact hx
  have ho := hU.inter (isClosed_closure (s := openCube z L)).isOpen_compl
  have : NeZero (volume.restrict (U ∩ (closure (openCube z L))ᶜ)) :=
    ⟨by simpa using (ho.measure_pos volume hn).ne'⟩
  obtain ⟨y, hy, hy'⟩ := ((ae_restrict_mem ho.measurableSet).and
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left hab)).exists
  rwa [hw y (fun h => hy.2 (subset_closure h))] at hy'

/-- The interval width on cubes of side L / 8ⁿ decreases geometrically. -/
theorem geometricIntervals {θ C D K A q : ℝ} (hL : 0 < L)
    (hθ : 0 < θ) (hC : 0 < C) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hq : 1 / 8 ≤ q) (hK : 2 * D ≤ K) (hKC : C * L ≤ (q - θ) * K)
    (hw : ∀ᵐ y ∂volume, |w y| ≤ D * A)
    (step : ∀ x ∈ closure (openCube z L), ∀ r : ℝ, 0 < r → r ≤ L →
      ∀ a b : ℝ, a ≤ b →
        (∀ᵐ y ∂volume.restrict (openCube x r), w y ∈ Icc a b) →
        ∃ a' b' : ℝ, a' ≤ b' ∧ b' - a' ≤ θ * (b - a) + C * r * A ∧
          ∀ᵐ y ∂volume.restrict (openCube x (r / 8)), w y ∈ Icc a' b')
    (x : closure (openCube z L)) (n : ℕ) :
    ∃ a b : ℝ, a ≤ b ∧ b - a ≤ K * A * q ^ n ∧
      ∀ᵐ y ∂volume.restrict (openCube x.1 (L * (1 / 8) ^ n)), w y ∈ Icc a b := by
  induction n with
  | zero =>
    refine ⟨-(D * A), D * A, neg_le_self (by positivity), ?_,
      ae_restrict_of_ae (hw.mono fun _ h => abs_le.mp h)⟩
    rw [pow_zero, mul_one]
    linarith [mul_le_mul_of_nonneg_right hK hA]
  | succ n ih =>
    obtain ⟨a, b, hab, hs, hi⟩ := ih
    obtain ⟨a', b', hab', hs', hi'⟩ := step x x.2 _ (by positivity)
      (mul_le_of_le_one_right hL.le (pow_le_one₀ (by norm_num) (by norm_num))) a b hab hi
    refine ⟨a', b', hab', hs'.trans ?_, ?_⟩
    · have hp : (1 / 8 : ℝ) ^ n ≤ q ^ n := pow_le_pow_left₀ (by norm_num) hq _
      calc
        _ ≤ θ * (K * A * q ^ n) + (C * L) * A * q ^ n := by
          refine add_le_add (mul_le_mul_of_nonneg_left hs hθ.le) ?_
          convert mul_le_mul_of_nonneg_left hp (show 0 ≤ C * L * A by positivity) using 1
          ring
        _ ≤ θ * (K * A * q ^ n) + ((q - θ) * K) * A * q ^ n :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hA)
            (hp.trans' (by positivity)))
        _ = _ := by rw [pow_succ]; ring
    · rwa [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]

private theorem diff_le_width {x y a b : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |x - y| ≤ b - a := by
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private theorem scaleEstimate {α K t E : ℝ} (hα : 0 < α) (hK : 0 ≤ K) (ht : 0 < t)
    (hE : E ≤ K) (h : ∀ n : ℕ, t ≤ (1 / 8) ^ n → E ≤ K * ((1 / 8 : ℝ) ^ α) ^ n) :
    E ≤ K * (8 * t) ^ α := by
  by_cases ht' : t ≤ 1
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one ht ht'
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
    refine (h n hn').trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm α, Real.rpow_natCast_mul (by norm_num)]
    rw [pow_succ] at hn
    exact Real.rpow_le_rpow (by positivity) (by linarith) hα.le
  · exact hE.trans (le_mul_of_one_le_right hK (Real.one_le_rpow (by linarith) hα.le))

/-- Shrinking essential intervals give a representative on the closure.
At a face, every neighborhood contains an open set outside the cube. -/
theorem representative {α D K A : ℝ} (hL : 0 < L)
    (hα : 0 < α) (hA : 0 ≤ A) (hD : 0 ≤ D) (hK : 2 * D ≤ K)
    (hw : ∀ᵐ y ∂volume, |w y| ≤ D * A)
    (hzero : ∀ y ∉ openCube z L, w y = 0)
    (hi : ∀ (x : closure (openCube z L)) (n : ℕ),
      ∃ a b : ℝ, a ≤ b ∧ b - a ≤ K * A * ((1 / 8 : ℝ) ^ α) ^ n ∧
        ∀ᵐ y ∂volume.restrict (openCube x.1 (L * (1 / 8) ^ n)), w y ∈ Icc a b) :
    ∃ v : C(closure (openCube z L), ℝ),
      (∀ x : closure (openCube z L), x.1 ∉ openCube z L → v x = 0) ∧
      w =ᵐ[volume.restrict (openCube z L)] pairingClosedMapExtension v ∧
      (⨆ x, ENNReal.ofReal |v x|) +
        pairingHolderSeminormOn (closure (openCube z L)) α (pairingClosedMapExtension v) ≤
          ENNReal.ofReal ((D + K * (32 / L) ^ α) * A) := by
  let Q := openCube z L
  let q := (1 / 8 : ℝ) ^ α
  have hK0 : 0 ≤ K := by linarith
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have ht : Tendsto (fun n : ℕ => K * A * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by unfold q; positivity) hq).const_mul (K * A)
  let U (x : closure Q) (n : ℕ) := openCube x.1 (L * (1 / 8) ^ n)
  have he (x : closure Q) (n : ℕ) : U x n = Metric.ball x.1 (L * (1 / 8) ^ n / 2) :=
    Classical.openCube_eq_supBall _ (by positivity)
  have ho (x : closure Q) (n : ℕ) : IsOpen (U x n) := he x n ▸ Metric.isOpen_ball
  have hx (x : closure Q) (n : ℕ) : x.1 ∈ U x n := by
    rw [he]; exact Metric.mem_ball_self (by positivity)
  choose g hg using fun x : closure Q => selectValue x.1 hw
  have hdist (x y : closure Q) :
      |g x - g y| ≤ K * (32 / L) ^ α * A * dist x y ^ α := by
    by_cases hxy : x = y
    · rw [hxy, sub_self, abs_zero]; positivity
    have hd := dist_pos.mpr hxy
    have hbase := (diff_le_width (abs_le.mp (hg x).1) (abs_le.mp (hg y).1))
    have hfirst : |g x - g y| ≤ K * A := by
      linarith [mul_le_mul_of_nonneg_right hK hA]
    have hs := scaleEstimate hα (show 0 ≤ K * A by positivity)
      (show 0 < 4 * dist x y / L by positivity) hfirst
    rw [show K * (32 / L) ^ α * A * dist x y ^ α =
        K * A * (8 * (4 * dist x y / L)) ^ α by
      rw [show 8 * (4 * dist x y / L) = (32 / L) * dist x y by ring,
        Real.mul_rpow (by positivity) dist_nonneg]; ring]
    apply hs
    intro n hn
    obtain ⟨a, b, _, hab, hi'⟩ := hi x n
    have hy : y.1 ∈ U x n := by
      rw [he, Metric.mem_ball, dist_comm]
      rw [div_le_iff₀ hL] at hn
      change dist x y < _
      linarith
    exact (diff_le_width ((hg x).2 _ (ho x n) (hx x n) a b hi')
      ((hg y).2 _ (ho x n) hy a b hi')).trans hab
  let v : C(closure Q, ℝ) := ⟨g, by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have ht' := ((Real.continuous_rpow_const hα.le).comp
      (continuous_id.dist (continuous_const (y := x)))).continuousAt (x := x)
    refine squeeze_zero (g := fun y => K * (32 / L) ^ α * A * dist y x ^ α) (fun _ => dist_nonneg) (fun y => ?_) ?_
    · rw [Real.dist_eq]; exact hdist y x
    · simpa [Real.zero_rpow hα.ne'] using
        (ht'.tendsto.const_mul (K * (32 / L) ^ α * A))⟩
  have hval {y : Vec d} (hy : y ∈ closure Q) :
      pairingClosedMapExtension v y = g ⟨y, hy⟩ := by
    rw [pairingClosedMapExtension, dite_eq_left hy]; rfl
  refine ⟨v, ?_, ?_, ?_⟩
  · intro x hx'
    have hbound (n : ℕ) : |g x - 0| ≤ K * A * q ^ n := by
      obtain ⟨a, b, _, hab, hi'⟩ := hi x n
      exact (diff_le_width ((hg x).2 _ (ho x n) (hx x n) a b hi')
        (zero_mem_interval hL hzero hx' (ho x n) (hx x n) hi')).trans hab
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' ht hbound))
  · have hc : IsCompact (closure Q) := by
      unfold Q
      rw [Classical.closure_openCube_eq_supClosedBall _ hL]
      exact isCompact_closedBall _ _
    have hae (n : ℕ) : ∀ᵐ y ∂volume.restrict Q,
        |w y - pairingClosedMapExtension v y| ≤ K * A * q ^ n := by
      obtain ⟨t, ht'⟩ := hc.elim_finite_subcover (fun x => U x n) (fun x => ho x n)
        (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hx ⟨y, hy⟩ n⟩)
      have hopen : IsOpen Q := (Resolvent.killed_openCube_domain z L).isOpen
      filter_upwards [ae_restrict_mem hopen.measurableSet,
        ae_restrict_of_ae_restrict_of_subset (subset_closure.trans ht')
          ((ae_restrict_biUnion_finset_iff (μ := volume) (fun x => U x n) t
            (fun y => y ∈ Q → |w y - pairingClosedMapExtension v y| ≤ K * A * q ^ n)).mpr
              (by
            intro x _
            obtain ⟨a, b, _, hab, hi'⟩ := hi x n
            filter_upwards [ae_restrict_mem (ho x n).measurableSet, hi'] with y hy hy' hyQ
            rw [hval (subset_closure hyQ)]
            exact (diff_le_width hy' ((hg ⟨y, subset_closure hyQ⟩).2 _
              (ho x n) hy a b hi')).trans hab))] with y hy hy'
      exact hy' hy
    filter_upwards [ae_all_iff.mpr hae] with y hy
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' ht hy))
  · rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (iSup_le fun x => ENNReal.ofReal_le_ofReal (hg x).1) ?_
    refine iSup_le fun x => iSup_le fun hx' => iSup_le fun y => iSup_le fun hy' =>
      iSup_le fun hxy => ENNReal.ofReal_le_ofReal ?_
    rw [hval hx', hval hy', Real.norm_eq_abs]
    have hd : dist x y ≤ euclideanDist x y := by
      rw [dist_eq_norm, euclideanDist, euclideanNorm_eq_norm_ofVec]
      exact HilbertVec.norm_le_norm_ofVec _
    have hp := (dist_pos.mpr hxy).trans_le hd
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
      ((hdist ⟨x, hx'⟩ ⟨y, hy'⟩).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hd hα.le) (by positivity)))

end SpontaneousStochasticity.UniformRates.Continuity
