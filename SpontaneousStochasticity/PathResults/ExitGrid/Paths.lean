module

public import SpontaneousStochasticity.PathResults.ExitGrid.Estimates
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Tight.TimeGrid
import Mathlib.MeasureTheory.Measure.Continuity

/-! # The modulus and arrival estimates of Lemma 7.13 -/

public section

namespace SpontaneousStochasticity.PathResults.ExitGrid

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set Viscous
open Interfaces.Gridselect Interfaces.Tight
open scoped ENNReal NNReal Topology

variable {d : ℕ} {γ c : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1 / 32}
  {P : ProbabilityMeasure (ShellSequence d)} {A : ExitEvents d} {k : ℕ → ℕ}

open SpontaneousStochasticity.Classical (openCube_eq_supBall pathModulus)

private theorem strict_tail {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {a : ℝ} {p : ℝ≥0∞}
    (h : ∀ b : ℝ, a < b → μ {x | b < f x} ≤ p) : μ {x | a < f x} ≤ p := by
  let S (i : ℕ) := {x | a + 1 / ((i : ℝ) + 1) < f x}
  have hm : Monotone S := by
    intro i j hij x hx
    exact lt_of_le_of_lt (add_le_add_right
      (one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ) + 1)
        (add_le_add_left (Nat.cast_le.mpr hij) 1)) a) hx
  have hs : {x | a < f x} ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (sub_pos.mpr (show a < f x from hx))
    exact mem_iUnion.mpr ⟨i, by change a + _ < f x; linarith only [hi]⟩
  apply (measure_mono hs).trans
  rw [hm.measure_iUnion]
  exact iSup_le fun i => h _ (lt_add_of_pos_right _ (by positivity))

theorem compact_inclusion {K : Set (Vec d)} (hK : IsCompact K) :
    ∀ᶠ N : ℕ in atTop, K ⊆ openCube 0 ((3 : ℝ) ^ ((N : ℤ) - 1)) := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)
    ).eventually_gt_atTop (6 * B)] with N hN x hx
  rw [openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right,
    zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, zpow_one]
  linarith only [hN, hB x hx]

private theorem small_grid_subset (d N : ℕ) :
    triadicLattice (d := d) ((3 : ℝ) ^ (-(N : ℤ) - 2)) ∩
      openCube 0 ((3 : ℝ) ^ ((N : ℤ) + 1)) ⊆ limitExitGrid d (-(N : ℤ)) 3 := by
  apply inter_subset_inter_right
  rw [openCube_eq_supBall _ (by positivity), openCube_eq_supBall _ (by positivity)]
  apply Metric.ball_subset_ball
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply zpow_le_zpow_right₀ (by norm_num)
  simp only [Int.natAbs_neg, Int.natAbs_natCast]
  change (N : ℤ) + 1 ≤ 3 + N
  omega

/-- The probability of moving more than the diameter of a small cube in
one time step is controlled by one large exit and the small exits on the mesh. -/
theorem modulus_bound {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)} {T : ℝ≥0}
    {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hl : cubeBound (livePathLawFor hd hg j ν) N N T)
    (hs : cubeBound (livePathLawFor hd hg j ν) N (-(N : ℤ)) (2 * δ.toNNReal))
    {x : Vec d} (hx : x ∈ openCube 0 ((3 : ℝ) ^ ((N : ℤ) - 1))) :
    (livePathLawFor hd hg j ν x).toMeasure {w | Real.sqrt d * (3 : ℝ) ^ (-(N : ℤ)) <
      pathModulus w T δ.toNNReal} ≤
      ENNReal.ofReal ((2 + (T : ℝ) / δ) * Real.exp (-4 * d * (N : ℝ))) := by
  obtain ⟨_, hM⟩ := (livePathLawFor_isViscousPathFamily hd hg j ν).1
  apply strict_tail
  intro b hb
  have h := Tight.tight_time_grid_bound hM x (-(N : ℤ)) N (by omega)
    (Real.toNNReal_pos.mpr hδ) hb (hl 0 (zero_mem_grid _ _) x hx)
    (p := ENNReal.ofReal (Real.exp (-4 * d * (N : ℝ))))
    (fun z hz => hs z (small_grid_subset d N hz))
  apply h.trans
  rw [Real.coe_toNNReal _ hδ.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

private theorem annulus (M : ℕ) {r : ℝ} (hr : (3 : ℝ) ^ M ≤ 2 * r / 3) :
    ∃ N : ℕ, M ≤ N ∧ (3 : ℝ) ^ ((N : ℤ) + 1) / 2 ≤ r ∧
      r < (3 : ℝ) ^ ((N : ℤ) + 2) / 2 := by
  have h1 := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := M)).trans hr
  obtain ⟨N, hl, hu⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 3)
  refine ⟨N, ?_, ?_, ?_⟩
  · exact Nat.le_of_lt_succ (lt_of_not_ge fun h =>
      (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num) h).trans hr)) hu)
  · rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
    linarith only [hl]
  · rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
    norm_num
    rw [pow_succ] at hu
    linarith only [hu]

/-- Every path from the annulus that reaches the target ball by time T
must have exited the large grid cube containing its starting point. -/
theorem arrival_bound {L : Family d} {N : ℕ} {T : ℝ≥0} {R : ℝ}
    (hl : cubeBound L N N T) (hR : 2 * R ≤ (3 : ℝ) ^ N)
    {x : Vec d} (hlo : (3 : ℝ) ^ ((N : ℤ) + 1) / 2 ≤ ‖x‖)
    (hhi : ‖x‖ < (3 : ℝ) ^ ((N : ℤ) + 2) / 2) :
    (L x).toMeasure (arrival R T) ≤ ENNReal.ofReal (Real.exp (-4 * d * (N : ℝ))) := by
  have hx : x ∈ openCube 0 ((3 : ℝ) ^ ((N : ℤ) + 2)) := by
    rwa [openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right]
  let z := Tight.tightGridCenter N x
  obtain ⟨hz, hin⟩ := Tight.tight_grid_center_mem N ((N : ℤ) + 2) (by omega) hx
  have hz' : z ∈ limitExitGrid d N 3 := by
    unfold limitExitGrid
    rw [Int.natAbs_natCast, show (((3 : ℕ+).val : ℤ) + N) = (N : ℤ) + 2 + 1 by
      change 3 + (N : ℤ) = _
      omega]
    exact hz
  apply le_trans _ (hl z hz' x hin)
  apply measure_mono
  rintro w ⟨s, hs, hw⟩
  by_contra ht
  have hy := ContinuousPath.mem_of_lt_exitTime (openCube z ((3 : ℝ) ^ (N : ℤ))) w s
    (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hs) (lt_of_not_ge ht))
  rw [openCube_eq_supBall _ (by positivity), Metric.mem_ball, zpow_natCast] at hy
  rw [openCube_eq_supBall _ (by positivity), Metric.mem_ball,
    zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, zpow_one] at hin
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast] at hlo
  have htri := dist_triangle4 x z (w s) 0
  rw [dist_zero_right, dist_zero_right, dist_comm z] at htri
  have hnorm := (norm_le_euclideanNorm (w s)).trans_lt hw
  change dist x z < _ at hin
  linarith only [htri, hnorm, hR, hy, hin, hlo, pow_pos (by norm_num : (0 : ℝ) < 3) N]

/-- For each fixed starting point in a distant annulus, take the viscosity
limsup with that annulus fixed. The resulting bound tends to zero at infinity. -/
theorem far_field (hd : 2 ≤ d) {V : Ioi (0 : ℝ) → Family d} (R : ℝ) (T : ℝ≥0)
    (h : ∀ᶠ N : ℕ in atTop, ∃ b : ℝ, 0 < b ∧
      ∀ ν : Ioi (0 : ℝ), ν.1 ≤ b → cubeBound (V ν) N N T) :
    Tendsto (fun x => limsup (fun ν => (V ν x).toMeasure (arrival R T))
      (comap Subtype.val (𝓝[>] (0 : ℝ)))) (cocompact (Vec d)) (𝓝 0) := by
  have hd' : (0 : ℝ) < 4 * d := by
    have : 0 < d := by omega
    positivity
  have hdecay : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp (-4 * d * (N : ℝ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hd'))
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, ?_⟩
  intro ε hε
  have hsize := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)
    ).eventually_ge_atTop (2 * R)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h.and (hsize.and (hdecay.eventually_lt_const hε)))
  filter_upwards [(tendsto_norm_cocompact_atTop (E := Vec d)).eventually_ge_atTop
    (3 * (3 : ℝ) ^ M / 2)] with x hx
  obtain ⟨N, hN, hl, hu⟩ := annulus M (r := ‖x‖) (by linarith only [hx])
  obtain ⟨⟨b, hb, hv⟩, hR, hsmall⟩ := hM N hN
  apply lt_of_le_of_lt _ hsmall
  apply limsup_le_of_le isCobounded_le_of_bot
  have hν : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  filter_upwards [hν.eventually_lt_const hb] with ν hνb
  exact arrival_bound (hv ν hνb.le) hR hl hu

end SpontaneousStochasticity.PathResults.ExitGrid
