module

public import SpontaneousStochasticity.Deductions.Approximation.Grid
import all SpontaneousStochasticity.Deductions.Approximation.Bounds
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Uniform tightness on compact sets of starting points -/

public section

namespace SpontaneousStochasticity.Deductions.Approximation

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

open SpontaneousStochasticity.Classical (openCube_eq_supBall pathModulus)

private theorem mesh_decay {B b : ℝ} (hb : 0 < b) (T : ℝ≥0) :
    Tendsto (fun u : ℝ => ((T : ℝ) / u + 1) * (B * Real.exp (-(b * Real.sqrt u⁻¹))))
      (𝓝[>] 0) (𝓝 0) := by
  have hinv := Real.tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hs := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b hb).comp hinv).const_mul (B * (T : ℝ))
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hinv.const_mul_atTop hb)).const_mul B
  have h := hs.add he
  rw [mul_zero, mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : 0 < u := hu
  dsimp only [Function.comp_def]
  rw [show -(b * Real.sqrt u⁻¹) = -b * Real.sqrt u⁻¹ by ring, Real.rpow_two,
    Real.sq_sqrt (inv_nonneg.mpr hu0.le), div_eq_mul_inv]
  ring

variable {V : ℕ → Family d}

private theorem short_windows (h : ExitBounds V) {R r : ℝ} (hr : 0 < r)
    (T : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ≥0, 0 < δ → (δ : ℝ) < δ₀ → ∃ p : ℝ≥0∞,
      ENNReal.ofReal ((T : ℝ) / δ + 1) * p ≤ ENNReal.ofReal ε ∧
      ∀ n y, ‖y‖ ≤ R → (V n y).toMeasure
        {w | ContinuousPath.exitTime (openCube y r) w ≤ ((2 * δ : ℝ≥0) : ℝ≥0∞)} ≤ p := by
  obtain ⟨A, C, c, hA, _, hc, h⟩ := h
  let S := 1 + |R| + r
  have hs : 1 ≤ S := by unfold S; linarith [abs_nonneg R]
  have hs' : 0 < S := by linarith
  have hsR : R ≤ S^2 := by nlinarith [show R ≤ S by unfold S; linarith [le_abs_self R]]
  have hsr : r ≤ S^2 := by nlinarith [show r ≤ S by unfold S; linarith [abs_nonneg R]]
  let B := A * S ^ C
  let b := c * r * Real.sqrt (2 : ℝ)⁻¹ / S
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨δ₀, hδ₀, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp
    ((mesh_decay (B := B) hb T).eventually_lt_const he)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hδ'
  have hd : 0 < (δ : ℝ) := hδ
  refine ⟨ENNReal.ofReal (B * Real.exp (-(b * Real.sqrt (δ : ℝ)⁻¹))), ?_, ?_⟩
  · rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact (hsmall (show (δ : ℝ) ∈ Metric.ball 0 δ₀ ∩ Ioi 0 from
      ⟨by rwa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hd.le], hd⟩)).le
  intro n y hy
  have hy' : y ∈ openCube y (r/3) := by
    rw [openCube_eq_supBall _ (by positivity : 0 < r/3), Metric.mem_ball, dist_self]
    positivity
  have hh := h n y r S hr hs (hy.trans hsR) hsr (2*δ) (by positivity) y hy'
  rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_inv, Real.sqrt_mul (by positivity),
    show c * r * (Real.sqrt (2 : ℝ)⁻¹ * Real.sqrt (δ : ℝ)⁻¹) / S =
      b * Real.sqrt (δ : ℝ)⁻¹ by unfold b; ring] at hh
  exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal hh)

/-- The first two applications of the exit estimate in Proposition 7.8
give tightness over all indices and all starts in a compact set. -/
theorem ExitBounds.tight (h : ExitBounds V) (hV : ∀ n, markovFamily (V n))
    (K : Set (Vec d)) (hK : IsCompact K) :
    IsTightMeasureSet {μ | ∃ n, ∃ x ∈ K, μ = (V n x).toMeasure} := by
  apply SpontaneousStochasticity.Classical.tightness_criterion K hK
  · rintro _ ⟨n, x, _, rfl⟩
    infer_instance
  · rintro _ ⟨n, x, hx, rfl⟩
    apply le_antisymm prob_le_one
    rw [← (hV n).2.1 x]
    exact measure_mono fun w (hw : w 0 = x) => show w 0 ∈ K by rwa [hw]
  intro T hT η hη
  apply tendsto_order.mpr
  refine ⟨fun _ ha => (not_lt_of_ge bot_le ha).elim, ?_⟩
  intro b hb
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have hf := ne_top_of_lt hab
  have he := half_pos (ENNReal.toReal_pos ha.ne' hf)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  obtain ⟨R, hlarge, hR⟩ := ((h.large hT he).and (eventually_gt_atTop (6 * |M|))).exists
  have hr : 0 < R := lt_of_le_of_lt (by positivity) hR
  let r := η / (Real.sqrt d + 1)
  have hr' : 0 < r := by unfold r; positivity
  have hh : Real.sqrt d * r ≤ η := by
    unfold r
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨u, hu, hp⟩ := short_windows h (R := R) hr' T he
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < u.toNNReal from Real.toNNReal_pos.mpr hu)]
    with δ hδ
  obtain ⟨p, hcost, hw⟩ := hp δ hδ.1 (by simpa [Real.toNNReal_of_nonneg hu.le] using
    (show (δ : ℝ) < (u.toNNReal : ℝ) from hδ.2))
  refine lt_of_le_of_lt (iSup_le fun μ => iSup_le fun hμ => ?_) hab
  obtain ⟨n, x, hx, rfl⟩ := hμ
  have hx' : x ∈ openCube 0 (R/3) := by
    rw [openCube_eq_supBall _ (by positivity : 0 < R/3), Metric.mem_ball, dist_zero_right]
    linarith [show ‖x‖ ≤ M from hM x hx, le_abs_self M]
  have hs := hlarge n 0 (by simpa using hr.le) x hx'
  refine (grid_bound (hV n) x hr hr' hh T δ hδ.1 (hw n)).trans ?_
  refine (add_le_add ((ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal hs)) hcost).trans ?_
  rw [← ENNReal.ofReal_add he.le he.le, add_halves, ENNReal.ofReal_toReal hf]

end SpontaneousStochasticity.Deductions.Approximation
