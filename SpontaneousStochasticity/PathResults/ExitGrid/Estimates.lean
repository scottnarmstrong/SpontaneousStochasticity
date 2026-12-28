module

public import SpontaneousStochasticity.PathResults.Interfaces.Events
import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Lattice.Fold

/-! # Exit estimates at the two scales of Lemma 7.13 -/

public section

namespace SpontaneousStochasticity.PathResults.ExitGrid

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set Viscous
open Interfaces.Gridselect Interfaces.Tight
open scoped ENNReal NNReal Topology

variable {d : ℕ} {γ c : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1 / 32}
  {P : ProbabilityMeasure (ShellSequence d)} {A : ExitEvents d} {k : ℕ → ℕ}

/-- The bound on departure by time t from every cube of scale m in the grid
of level N, for starts in the middle third. -/
@[expose] def cubeBound (L : Family d) (N : ℕ) (m : ℤ) (t : ℝ≥0) : Prop :=
  ∀ z ∈ limitExitGrid d m 3, ∀ x ∈ openCube z ((3 : ℝ) ^ (m - 1)),
    (L x).toMeasure {w | ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m)) w ≤
      (t : ℝ≥0∞)} ≤ ENNReal.ofReal (Real.exp (-4 * d * (N : ℝ)))

theorem grid_time_pos (γ : ℝ) (hc : 0 < c) (N q : ℕ) : 0 < gridTime γ c N q := by
  unfold gridTime tightnessDiscount
  positivity

theorem zero_mem_grid (d : ℕ) (m : ℤ) : (0 : Vec d) ∈ limitExitGrid d m 3 := by
  refine ⟨fun _ => ⟨0, by simp⟩, ?_⟩
  rw [SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.mem_ball_self (by positivity)

private theorem scale_cutoff {m : ℤ} {N q : ℕ} (hq : d + 3 ≤ q)
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    {j : OmegaReg d γ} (hj : ∀ z ∈ limitExitGrid d m 3, j.1 ∈ A m (m - q) z)
    {t : ℝ≥0} (ht : 0 < t)
    (hrate : tightnessDiscount γ (m - q) * (t : ℝ) - c * (3 : ℝ) ^ q ≤ -4 * d * (N : ℝ)) :
    ∃ b : ℝ, 0 < b ∧ ∀ neg : Bool, ∀ ν : Ioi (0 : ℝ), ν.1 ≤ b →
      cubeBound (livePathLawFor hd hg (if neg then Gauge.negateOmegaReg j else j) ν) N m t := by
  classical
  let Z := limitExitGrid d m 3
  let : Fintype Z := (show Z.Finite from
    Tight.tight_lattice_inter_cube_finite (by positivity) _).fintype
  have hex (z : Z) : ∃ b : ℝ, 0 < b ∧ ∀ neg : Bool, ∀ ν : Ioi (0 : ℝ), ν.1 ≤ b →
      ∀ x ∈ openCube z.1 ((3 : ℝ) ^ (m - 1)),
        let s := if neg then Gauge.negateOmegaReg j else j
        (livePathLawFor hd hg s ν x).toMeasure
          {w | ContinuousPath.exitTime (openCube z.1 ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤
            ENNReal.ofReal (Real.exp (-4 * d * (N : ℝ))) := by
    obtain ⟨_, _, _, h⟩ := hA m (m - q) (by omega) z z.2.1
    obtain ⟨b, hb, _, hprob⟩ := (h ⟨j.1, hj z z.2⟩).1
    refine ⟨b, hb, ?_⟩
    intro neg ν hν x hx
    apply (hprob neg x (subset_closure hx) ν hν t ht).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rwa [sub_sub_cancel, zpow_natCast]
  choose b hb hprob using hex
  have hne : (Finset.univ : Finset Z).Nonempty :=
    ⟨⟨0, zero_mem_grid d m⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne b, ?_, ?_⟩
  · obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' hne b
    rw [hz]
    exact hb z
  · intro neg ν hν z hz
    exact hprob ⟨z, hz⟩ neg ν (hν.trans (Finset.inf'_le b (Finset.mem_univ ⟨z, hz⟩)))

private theorem large_discount (hd : 2 ≤ d) (hg : γ ≤ 1 / 32)
    {C : ℝ} (hC : ∀ᶠ N in atTop, (3 : ℝ) ^ (k N) ≤ C * N) (T : ℝ≥0) :
    ∀ᶠ N : ℕ in atTop, tightnessDiscount γ (N - (k N : ℤ)) * (T : ℝ) ≤
      4 * d * (N : ℝ) := by
  have hratio : Tendsto (fun N : ℕ => C * ((N : ℝ) / (3 : ℝ) ^ N)) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3)).const_mul C
  have hd' : (0 : ℝ) < 4 * d := by
    have : 0 < d := by omega
    positivity
  filter_upwards [hC, hratio.eventually_lt_const zero_lt_one,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd').eventually_ge_atTop (T : ℝ)]
    with N hN hsmall hT
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hsmall
  have hq : k N < N := lt_of_not_ge fun h =>
    (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h)) (hN.trans_lt hsmall)
  have hlam : tightnessDiscount γ (N - (k N : ℤ)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    apply mul_nonpos_of_nonpos_of_nonneg (by linarith only [hg])
    exact sub_nonneg.mpr (by exact_mod_cast (show (1 : ℤ) ≤ N - (k N : ℤ) by omega))
  exact (mul_le_of_le_one_left T.coe_nonneg hlam).trans hT

private theorem mesh_identity (γ c : ℝ) (N q : ℕ) :
    tightnessDiscount γ (-(N : ℤ) - q) * (2 * gridTime γ c N q) = c * (3 : ℝ) ^ q / 2 := by
  have h : tightnessDiscount γ (-(N : ℤ) - q) ≠ 0 := by unfold tightnessDiscount; positivity
  unfold gridTime
  field_simp
  ring

/-- At every sufficiently large level, the minimum of the two finite families
of viscosity cutoffs works for both signs and both time horizons. -/
theorem eventual_bounds (hc : 0 < c)
    (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N))
    {C : ℝ} (hC : ∀ᶠ N in atTop, (3 : ℝ) ^ (k N) ≤ C * N)
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    {B : Set (ShellSequence d)} {j : OmegaReg d γ} (hj : j.1 ∈ gridEvent B A k)
    (T : ℝ≥0) (hT : 0 < T) :
    ∀ᶠ N : ℕ in atTop, ∃ b : ℝ, 0 < b ∧ ∀ neg : Bool, ∀ ν : Ioi (0 : ℝ), ν.1 ≤ b →
      let L := livePathLawFor hd hg (if neg then Gauge.negateOmegaReg j else j) ν
      cubeBound L N N T ∧
        cubeBound L N (-(N : ℤ)) (2 * (gridTime γ c N (k N)).toNNReal) := by
  filter_upwards [hj.2, eventually_ge_atTop 1, large_discount hd hg.2 hC T] with N hN hn hl
  obtain ⟨hq, hlo⟩ := (hk N hn).1
  rw [Int.natAbs_natCast, div_le_iff₀ hc, mul_comm _ c] at hlo
  have hlarge : tightnessDiscount γ (N - (k N : ℤ)) * (T : ℝ) - c * (3 : ℝ) ^ k N ≤
      -4 * d * (N : ℝ) := by linarith only [hl, hlo]
  have hδ := grid_time_pos γ hc N (k N)
  have ht := mul_pos (by norm_num : (0 : ℝ≥0) < 2) (Real.toNNReal_pos.mpr hδ)
  have hsmall : tightnessDiscount γ (-(N : ℤ) - k N) *
      ((2 * (gridTime γ c N (k N)).toNNReal : ℝ≥0) : ℝ) - c * (3 : ℝ) ^ k N ≤
      -4 * d * (N : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_two, Real.coe_toNNReal _ hδ.le, mesh_identity]
    linarith only [hlo]
  obtain ⟨u, hu, hu'⟩ := scale_cutoff hq hA (j := j) (hN N (by simp)) hT hlarge
  obtain ⟨v, hv, hv'⟩ := scale_cutoff hq hA (j := j) (hN (-(N : ℤ)) (by simp)) ht hsmall
  exact ⟨min u v, lt_min hu hv, fun neg ν hν =>
    ⟨hu' neg ν (le_min_iff.mp hν).1, hv' neg ν (le_min_iff.mp hν).2⟩⟩

end SpontaneousStochasticity.PathResults.ExitGrid
