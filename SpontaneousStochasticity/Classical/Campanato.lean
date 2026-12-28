module

public import SpontaneousStochasticity.Classical.CampanatoAverages
public import Homogenization.Ambient.Euclidean
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The truncated-cube Campanato criterion -/

public section

open Homogenization MeasureTheory Set Filter Real
open scoped ENNReal Topology

namespace SpontaneousStochasticity.Classical

variable {d : ℕ}

private theorem campanato_compare {Q A B : Set (Vec d)} (hA : MeasurableSet A)
    (hAB : A ⊆ B) (hBQ : B ⊆ Q) {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict Q))
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ 6 * ρ)
    (hlo : ENNReal.ofReal (ρ ^ d) ≤ volume A) (hhi : volume B ≤ ENNReal.ofReal (r ^ d)) :
    dist (volumeAverage A u) (volumeAverage B u) ≤
      sqrt ((6 : ℝ) ^ d) * normalizedCubeOscillation B u := by
  have hBfin : volume B < ∞ := hhi.trans_lt ENNReal.ofReal_lt_top
  have hAfin := (measure_mono hAB).trans_lt hBfin
  have hlo' := ENNReal.toReal_mono hAfin.ne hlo
  rw [ENNReal.toReal_ofReal (pow_nonneg hρ.le _)] at hlo'
  have hhi' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
  rw [ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at hhi'
  have hApos := (pow_pos hρ d).trans_le hlo'
  have hBpos := hApos.trans_le (ENNReal.toReal_mono hBfin.ne (measure_mono hAB))
  have hratio : (volume B).toReal / (volume A).toReal ≤ (6 : ℝ) ^ d := by
    refine (div_le_iff₀ hApos).mpr (hhi'.trans ?_)
    exact (pow_le_pow_left₀ hr.le hrρ d).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hlo' (by positivity))
  exact (campanato_mean_sub_le hA hAB hAfin.ne hBfin.ne hApos hBpos
    (hu.mono_measure (Measure.restrict_mono hBQ le_rfl))).trans
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hratio)
        (Algsuperdiff.Section4.Support.normalizedL2On_nonneg ..))

private theorem campanato_cube_open (y : Vec d) {r : ℝ} (hr : 0 < r) :
    IsOpen (openCube y r) := by
  rw [openCube_eq_supBall y hr]
  exact Metric.isOpen_ball

private theorem campanato_smaller_cube {x : Vec d} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) : openCube x r ⊆ openCube x s := by
  rw [openCube_eq_supBall x hr, openCube_eq_supBall x hs]
  exact Metric.ball_subset_ball (by gcongr)

private theorem campanato_overlap {y x z : Vec d} {R r : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hx : x ∈ closure (openCube y R)) (hz : z ∈ closure (openCube y R))
    (hclose : dist x z ≤ r / 2) :
    ENNReal.ofReal ((r / 4) ^ d) ≤
      volume (truncatedOpenCube y x R r ∩ truncatedOpenCube y z R r) := by
  let m : Vec d := fun i ↦ (x i + z i) / 2
  have hR := hr.trans_le hrR
  rw [closure_openCube_eq_supClosedBall y hR, Metric.mem_closedBall,
    dist_pi_le_iff (half_pos hR).le] at hx hz
  have hm : m ∈ closure (openCube y R) := by
    rw [closure_openCube_eq_supClosedBall y hR, Metric.mem_closedBall,
      dist_pi_le_iff (half_pos hR).le]
    intro i
    have hxi := abs_le.mp (show |x i - y i| ≤ R / 2 from hx i)
    have hzi := abs_le.mp (show |z i - y i| ≤ R / 2 from hz i)
    change |(x i + z i) / 2 - y i| ≤ R / 2
    exact abs_le.mpr ⟨by linarith only [hxi.1, hzi.1], by linarith only [hxi.2, hzi.2]⟩
  have hmx : dist m x ≤ r / 4 := by
    rw [dist_pi_le_iff (by positivity)] at hclose ⊢
    intro i
    have hi := abs_le.mp (show |x i - z i| ≤ r / 2 from hclose i)
    change |(x i + z i) / 2 - x i| ≤ r / 4
    exact abs_le.mpr ⟨by linarith only [hi.2], by linarith only [hi.1]⟩
  have hmz : dist m z ≤ r / 4 := by
    rw [dist_pi_le_iff (by positivity)] at hclose ⊢
    intro i
    have hi := abs_le.mp (show |x i - z i| ≤ r / 2 from hclose i)
    change |(x i + z i) / 2 - z i| ≤ r / 4
    exact abs_le.mpr ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  have hsub :
      truncatedOpenCube y m R (r / 2) ⊆
        truncatedOpenCube y x R r ∩ truncatedOpenCube y z R r := by
    rintro w ⟨hw, hwQ⟩
    rw [openCube_eq_supBall m (half_pos hr), Metric.mem_ball] at hw
    have helper (a : Vec d) (ha : dist m a ≤ r / 4) : w ∈ openCube a r := by
      rw [openCube_eq_supBall a hr, Metric.mem_ball]
      linarith only [dist_triangle w m a, hw, ha]
    exact ⟨⟨helper x hmx, hwQ⟩, ⟨helper z hmz, hwQ⟩⟩
  have hl := (truncatedOpenCube_volume_bounds (half_pos hr) (by linarith only [hr, hrR]) hm).1
  rw [show r / 2 / 2 = r / 4 by ring] at hl
  exact hl.trans (measure_mono hsub)

private theorem campanato_radius_cut {R D : ℝ}
    (hD : 0 < D) (hDR : D ≤ R / 2) :
    ∃ n : ℕ, D ≤ R * (1 / 3 : ℝ) ^ n / 2 ∧ R * (1 / 3 : ℝ) ^ n < 6 * D := by
  have ht : Tendsto (fun n : ℕ ↦ R * (1 / 3 : ℝ) ^ n / 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num)).const_mul R).div_const 2
  have hex := ((tendsto_order.mp ht).2 D hD).exists
  have hne : Nat.find hex ≠ 0 := by
    intro h
    have hs := Nat.find_spec hex
    rw [h, pow_zero, mul_one] at hs
    exact hs.not_ge hDR
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hl := Nat.find_spec hex
  rw [hn, pow_succ] at hl
  have hu := Nat.find_min hex (m := n) (by omega)
  exact ⟨n, le_of_not_gt hu, by linarith only [hl]⟩

private theorem campanato_continuousOn {u : Vec d → ℝ} {V : Set (Vec d)} {A R α : ℝ}
    (hR : 0 < R) (hα : 0 < α)
    (hu : ∀ x ∈ V, ∀ z ∈ V, dist x z ≤ R / 2 →
      dist (u x) (u z) ≤ A * dist x z ^ α) :
    ContinuousOn u V := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have ht : Tendsto (fun r : ℝ ↦ A * r ^ α) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ ↦ A * r ^ α) 0 :=
      (continuousAt_rpow_const 0 α (Or.inr hα.le)).const_mul A
    have hh : A * (0 : ℝ) ^ α = 0 := by rw [zero_rpow hα.ne', mul_zero]
    simpa only [hh] using hc.tendsto
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp ((tendsto_order.mp ht).2 ε hε)
  refine ⟨min δ (R / 2), lt_min hδ (half_pos hR), fun z hz hzx ↦ ?_⟩
  have h1 := (lt_min_iff.mp hzx).1
  have h2 := (lt_min_iff.mp hzx).2
  have hh : dist (dist z x) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]; exact h1
  exact (hu z hz x hx h2.le).trans_lt (hsmall hh)

private theorem campanato_tail {a : ℕ → ℝ} {P R α : ℝ}
    (hP : 0 ≤ P) (hR : 0 < R) (hα : 1 / 2 ≤ α)
    (ha : ∀ n : ℕ, dist (a n) (a (n + 1)) ≤ P * (R * (1 / 3 : ℝ) ^ n) ^ α) :
    Tendsto a atTop (𝓝 (limUnder atTop a)) ∧
      ∀ n : ℕ, dist (a n) (limUnder atTop a) ≤ 4 * P * (R * (1 / 3 : ℝ) ^ n) ^ α := by
  let q := (1 / 3 : ℝ) ^ α
  have hq : q ≤ 3 / 4 := by
    calc
      q ≤ (1 / 3 : ℝ) ^ (1 / 2 : ℝ) :=
        rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα
      _ = sqrt (1 / 3) := (sqrt_eq_rpow _).symm
      _ ≤ 3 / 4 := (sqrt_le_iff).mpr (by norm_num)
  have hq' : q < 1 := hq.trans_lt (by norm_num)
  have hp (n : ℕ) : (R * (1 / 3 : ℝ) ^ n) ^ α = R ^ α * q ^ n := by
    rw [mul_rpow hR.le (by positivity), ← rpow_natCast, ← rpow_mul (by norm_num : 0 ≤ (1 / 3 : ℝ)),
      mul_comm (n : ℝ) α, rpow_mul (by norm_num : 0 ≤ (1 / 3 : ℝ)), rpow_natCast]
  have hstep (n : ℕ) : dist (a n) (a (n + 1)) ≤ (P * R ^ α) * q ^ n := by
    simpa only [hp, mul_assoc] using ha n
  have ht := (cauchySeq_of_le_geometric q (P * R ^ α) hq' hstep).tendsto_limUnder
  refine ⟨ht, fun n ↦ (dist_le_of_le_geometric_of_tendsto q (P * R ^ α) hq' hstep ht n).trans ?_⟩
  rw [hp, div_le_iff₀ (sub_pos.mpr hq')]
  have h4 : 1 ≤ 4 * (1 - q) := by linarith only [hq]
  calc
    (P * R ^ α) * q ^ n = 1 * (P * (R ^ α * q ^ n)) := by ring
    _ ≤ (4 * (1 - q)) * (P * (R ^ α * q ^ n)) :=
      mul_le_mul_of_nonneg_right h4 (mul_nonneg hP (by positivity))
    _ = _ := by ring

private theorem campanato_nested_dist {y x : Vec d} {R r s M α : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrR : r ≤ R) (hrs : s = r / 3)
    (hx : x ∈ closure (openCube y R)) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (openCube y R)))
    (hosc : normalizedCubeOscillation (truncatedOpenCube y x R r) u ≤ M * r ^ α) :
    dist (volumeAverage (truncatedOpenCube y x R r) u)
      (volumeAverage (truncatedOpenCube y x R s) u) ≤
        (sqrt ((6 : ℝ) ^ d) * M) * r ^ α := by
  have hsR : s ≤ R := by linarith only [hrs, hr, hrR]
  have hsub : truncatedOpenCube y x R s ⊆ truncatedOpenCube y x R r :=
    inter_subset_inter (campanato_smaller_cube hs hr (by linarith only [hrs, hr])) Subset.rfl
  have hm := ((campanato_cube_open x hs).inter (campanato_cube_open y (hr.trans_le hrR))).measurableSet
  have hh := campanato_compare hm hsub inter_subset_right hu
    (half_pos hs) hr (by linarith only [hrs])
    (truncatedOpenCube_volume_bounds hs hsR hx).1 (truncatedOpenCube_volume_bounds hr hrR hx).2
  rw [dist_comm]
  exact hh.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hosc (sqrt_nonneg _))

private theorem campanato_point_to_overlap
    {y x : Vec d} {D : Set (Vec d)} {R r M α l : ℝ} {u : Vec d → ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hx : x ∈ closure (openCube y R))
    (hu : MemLp u 2 (volume.restrict (openCube y R))) (hDm : MeasurableSet D)
    (hDsub : D ⊆ truncatedOpenCube y x R r) (hDvol : ENNReal.ofReal ((r / 4) ^ d) ≤ volume D)
    (hosc : normalizedCubeOscillation (truncatedOpenCube y x R r) u ≤ M * r ^ α)
    (hlim : dist (volumeAverage (truncatedOpenCube y x R r) u) l ≤
      4 * (sqrt ((6 : ℝ) ^ d) * M) * r ^ α) :
    dist l (volumeAverage D u) ≤ (5 * sqrt ((6 : ℝ) ^ d) * M) * r ^ α := by
  let K := sqrt ((6 : ℝ) ^ d)
  let a := volumeAverage (truncatedOpenCube y x R r) u
  have hcmp := campanato_compare hDm hDsub inter_subset_right hu
    (show 0 < r / 4 by positivity) hr (by linarith only [hr]) hDvol
    (truncatedOpenCube_volume_bounds hr hrR hx).2
  have hmean : dist (volumeAverage D u) a ≤ K * M * r ^ α :=
    hcmp.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hosc (sqrt_nonneg _))
  calc
    dist l (volumeAverage D u) ≤ dist l a + dist a (volumeAverage D u) := dist_triangle _ _ _
    _ ≤ 4 * (K * M) * r ^ α + K * M * r ^ α := by
      rw [dist_comm l, dist_comm a (volumeAverage D u)]
      exact add_le_add hlim hmean
    _ = _ := by ring

private theorem campanato_radius_to_dist {r D α : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D) (hα : 0 ≤ α) (hα' : α ≤ 1) (hscale : r ≤ 6 * D) :
    r ^ α ≤ 6 * D ^ α := by
  refine (rpow_le_rpow hr.le hscale hα).trans ?_
  rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hD]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hD _)
  simpa only [rpow_one] using
    rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6) hα'

/-- Uniform Campanato estimate for clipped triadic cubes, including at the boundary. -/
theorem campanato_criterion (d : ℕ) :
    ∃ C : ℝ, ∀ (j : ℤ) (y : Vec d) (V : Set (Vec d)),
      let Q := openCube y (3 ^ j)
      (V = openCube y (3 ^ (j - 1)) ∨ V = closure Q) →
      ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict Q) →
      ∀ α : ℝ, α ∈ Icc (1 / 2) 1 →
      ∀ M₀ : ℝ, 0 ≤ M₀ → ∀ n₀ : ℤ, n₀ ≤ j - 1 →
      (∀ x ∈ V, ∀ n : ℤ, n ≤ n₀ →
        normalizedCubeOscillation (truncatedOpenCube y x (3 ^ j) (3 ^ n)) u ≤
          M₀ * (3 : ℝ) ^ (α * (n : ℝ))) →
      ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ Q)] u ∧ ContinuousOn v V ∧
        ∀ x ∈ V, ∀ z ∈ V, dist x z ≤ (3 : ℝ) ^ n₀ / 2 →
          |v x - v z| ≤ C * M₀ * euclideanDist x z ^ α := by
  let K := sqrt ((6 : ℝ) ^ d)
  have hK : 0 < K := sqrt_pos.2 (by positivity)
  refine ⟨60 * K, ?_⟩
  intro j y V
  dsimp only
  intro hV u hu α hα M₀ hM n₀ hn₀ hosc
  let R : ℝ := 3 ^ j
  let Q := openCube y R
  let R₀ : ℝ := 3 ^ n₀
  let r (n : ℕ) : ℝ := R₀ * (1 / 3 : ℝ) ^ n
  let U (x : Vec d) (n : ℕ) := truncatedOpenCube y x R (r n)
  let a (x : Vec d) (n : ℕ) := volumeAverage (U x n) u
  let v (x : Vec d) := limUnder atTop (a x)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hαpos : 0 < α := by linarith only [hα.1]
  have hVQ : V ⊆ closure Q := by
    rcases hV with h | h
    · rw [h]
      exact (campanato_smaller_cube (by positivity) hR
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega))).trans subset_closure
    · rw [h]
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr_eq (n : ℕ) : r n = (3 : ℝ) ^ (n₀ - (n : ℤ)) := by
    dsimp [r, R₀]
    rw [one_div, inv_pow, ← zpow_natCast (3 : ℝ) n, ← zpow_neg,
      ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), sub_eq_add_neg]
  have hrR (n : ℕ) : r n ≤ R := by
    rw [hr_eq n]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hrstep (n : ℕ) : r (n + 1) = r n / 3 := by
    dsimp [r]
    rw [pow_succ]
    ring
  have hUopen (x : Vec d) (n : ℕ) : IsOpen (U x n) :=
    (campanato_cube_open x (hr n)).inter (campanato_cube_open y hR)
  have hrpow (n : ℕ) : r n ^ α = (3 : ℝ) ^ (α * ((n₀ - (n : ℤ) : ℤ) : ℝ)) := by
    rw [hr_eq n, ← rpow_intCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
  have hosc' (x : Vec d) (hx : x ∈ V) (n : ℕ) :
      normalizedCubeOscillation (U x n) u ≤ M₀ * r n ^ α := by
    calc
      _ ≤ M₀ * (3 : ℝ) ^ (α * ((n₀ - (n : ℤ) : ℤ) : ℝ)) := by
        change normalizedCubeOscillation (truncatedOpenCube y x R (r n)) u ≤ _
        rw [hr_eq n]
        exact hosc x hx (n₀ - n) (by omega)
      _ = _ := congrArg (M₀ * ·) (hrpow n).symm
  have hstep (x : Vec d) (hx : x ∈ V) (n : ℕ) :
      dist (a x n) (a x (n + 1)) ≤ (K * M₀) * r n ^ α :=
    campanato_nested_dist (hr n) (hr (n + 1)) (hrR n) (hrstep n) (hVQ hx) hu (hosc' x hx n)
  have hlim (x : Vec d) (hx : x ∈ V) := campanato_tail
    (mul_nonneg hK.le hM) hR₀ hα.1 (hstep x hx)
  have htwo : ∀ x ∈ V, ∀ z ∈ V, dist x z ≤ R₀ / 2 →
      dist (v x) (v z) ≤ (60 * K * M₀) * dist x z ^ α := by
    intro x hx z hz hclose
    by_cases he : x = z
    · subst z
      simp only [dist_self, zero_rpow hαpos.ne', mul_zero, le_refl]
    have hpos : 0 < dist x z := dist_pos.mpr he
    obtain ⟨n, hn, hn'⟩ := campanato_radius_cut hpos hclose
    let D := U x n ∩ U z n
    have hDm : MeasurableSet D := ((hUopen x n).inter (hUopen z n)).measurableSet
    have hD := campanato_overlap (hr n) (hrR n) (hVQ hx) (hVQ hz) hn
    have haux (w : Vec d) (hw : w ∈ V) (hsub : D ⊆ U w n) :
        dist (v w) (volumeAverage D u) ≤ (5 * K * M₀) * r n ^ α :=
      campanato_point_to_overlap (hr n) (hrR n) (hVQ hw) hu hDm hsub hD
        (hosc' w hw n) ((hlim w hw).2 n)
    have hd := dist_triangle (v x) (volumeAverage D u) (v z)
    rw [dist_comm (volumeAverage D u)] at hd
    have hscale := campanato_radius_to_dist (hr n) dist_nonneg hαpos.le hα.2 hn'.le
    calc
      dist (v x) (v z) ≤ _ := hd
      _ ≤ (5 * K * M₀) * r n ^ α + (5 * K * M₀) * r n ^ α :=
        add_le_add (haux x hx inter_subset_left) (haux z hz inter_subset_right)
      _ = (10 * K * M₀) * r n ^ α := by ring
      _ ≤ (10 * K * M₀) * (6 * dist x z ^ α) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by ring
  have hrzero : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num)).const_mul R₀
  have hv : v =ᵐ[volume.restrict (V ∩ Q)] u := by
    have h : ∀ᵐ x ∂volume.restrict (V ∩ Q), Tendsto (a x) atTop (𝓝 (u x)) :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (campanato_ae_tendsto_truncated_average hR y hu r hr hrzero)
    have hVm : MeasurableSet V := by
      rcases hV with hV | hV
      · rw [hV]
        exact (campanato_cube_open y (by positivity)).measurableSet
      · rw [hV]
        exact isClosed_closure.measurableSet
    have hVQm : MeasurableSet (V ∩ Q) := hVm.inter (campanato_cube_open y hR).measurableSet
    filter_upwards [h, ae_restrict_mem (μ := volume) hVQm] with x hx hxVQ
    exact tendsto_nhds_unique (hlim x hxVQ.1).1 hx
  refine ⟨v, hv, campanato_continuousOn hR₀ hαpos htwo, ?_⟩
  intro x hx z hz hdist
  rw [← Real.dist_eq]
  have hnorm : dist x z ≤ euclideanDist x z := by
    rw [dist_eq_norm]
    change ‖x - z‖ ≤ euclideanNorm (x - z)
    rw [euclideanNorm_eq_norm_ofVec]
    exact HilbertVec.norm_le_norm_ofVec _
  exact (htwo x hx z hz hdist).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg hnorm hαpos.le) (by positivity))

end SpontaneousStochasticity.Classical
