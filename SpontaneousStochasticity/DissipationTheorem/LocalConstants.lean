module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import SpontaneousStochasticity.Classical.CubeGeometry
public import MarkovProcess.Semigroup.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Vanishing of a locally constant time primitive -/

public section

namespace SpontaneousStochasticity.DissipationTheorem

open Filter Homogenization MarkovProcess.Semigroup MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- An L² function constant on each of the centered triadic cubes vanishes. -/
theorem dissipation_eq_zero_of_cube_constants {d : ℕ} (hd : 0 < d)
    (u : Lp ℝ 2 (volume.restrict (univ : Set (Vec d))))
    (hu : ∀ M : ℕ+, ∃ c : ℝ,
      (⇑u) =ᵐ[volume.restrict (SpontaneousStochasticity.triadicCube d M : Set (Vec d))]
        fun _ => c) : u = 0 := by
  let Q (M : ℕ+) : Set (Vec d) := SpontaneousStochasticity.triadicCube d M
  choose c hc using hu
  have hQm (M : ℕ+) : MeasurableSet (Q M) :=
    (SpontaneousStochasticity.triadicCube d M).isOpen.measurableSet
  have hball (M : ℕ+) : Q M = Metric.ball 0 ((3 : ℝ) ^ (M : ℕ) / 2) :=
    SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by positivity)
  have hsub (M : ℕ+) : Q 1 ⊆ Q M := by
    rw [hball, hball]
    apply Metric.ball_subset_ball
    exact div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show (1 : ℕ) ≤ M from M.pos))
      (by norm_num)
  have hpos : (volume : Measure (Vec d)) (Q 1) ≠ 0 := by
    change volume (openCube (0 : Vec d) ((3 : ℝ) ^ (1 : ℕ))) ≠ 0
    rw [SpontaneousStochasticity.Classical.volume_openCube_side _ (by positivity)]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let μ : Measure (Vec d) := volume.restrict (Q 1)
  have hμ : μ univ ≠ 0 := by simpa only [μ, Measure.restrict_apply_univ] using hpos
  have hce (M : ℕ+) : c M = c 1 := by
    have hm : (⇑u) =ᵐ[μ] fun _ => c M := ae_restrict_of_ae_restrict_of_subset (hsub M) (hc M)
    have he := hm.symm.trans (hc 1)
    have hne : (ae μ).NeBot := ae_neBot.2 (fun h => hμ (by rw [h]; rfl))
    let : (ae μ).NeBot := hne
    obtain ⟨_, hx⟩ := he.exists
    exact hx
  have hcover (x : Vec d) : ∃ M : ℕ+, x ∈ Q M := by
    have hpow := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)
    obtain ⟨n, hn⟩ := ((hpow.eventually_gt_atTop (2 * ‖x‖)).and
      (eventually_ge_atTop (1 : ℕ))).exists
    let M : ℕ+ := ⟨n, hn.2⟩
    refine ⟨M, ?_⟩
    rw [hball, Metric.mem_ball, dist_zero_right]
    change ‖x‖ < (3 : ℝ) ^ n / 2
    linarith only [hn.1]
  have hae : (⇑u) =ᵐ[(volume : Measure (Vec d))] fun _ => c 1 := by
    have he (M : ℕ+) : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ Q M → u x = c 1 :=
      (ae_restrict_iff' (hQm M)).mp ((hc M).trans
        (Eventually.of_forall fun _ => hce M))
    filter_upwards [ae_all_iff.mpr he] with x hx
    obtain ⟨M, hM⟩ := hcover x
    exact hx M hM
  have hvol : (volume : Measure (Vec d)) univ = ⊤ := by
    change (volume : Measure (Fin d → ℝ)) univ = ⊤
    rw [← pi_univ (ι := Fin d) (α := fun _ => ℝ), volume_pi_pi]
    simp only [Real.volume_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.top_pow hd.ne']
  have huLp : MemLp (⇑u) 2 (volume : Measure (Vec d)) := by
    simpa only [Measure.restrict_univ] using Lp.memLp u
  have hzero := (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp
    (huLp.ae_eq hae)
  have hc0 : c 1 = 0 := hzero.resolve_right (by rw [hvol]; exact lt_irrefl _)
  apply Lp.ext
  have he : (⇑u) =ᵐ[volume.restrict (univ : Set (Vec d))] fun _ => 0 := by
    simpa only [Measure.restrict_univ, hc0] using hae
  exact he.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (univ : Set (Vec d)))).symm

/-- If all positive time primitives up to T vanish, strong continuity at
zero and the fundamental theorem of calculus force the datum to vanish. -/
theorem dissipation_datum_eq_zero_of_timeIntegrals {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : StronglyContinuousContractionSemigroup E) (f : E) (T : ℝ≥0) (hT : 0 < T)
    (h : ∀ s : ℝ≥0, 0 < s → s ≤ T → (∫ t in (0 : ℝ)..(s : ℝ), S t.toNNReal f) = 0) :
    f = 0 := by
  let F (t : ℝ) := S t.toNNReal f
  let V (s : ℝ) := ∫ t in (0 : ℝ)..s, F t
  have hc : Continuous F := (S.continuous f).comp continuous_real_toNNReal
  have hT' : (0 : ℝ) < (T : ℝ) := hT
  have hzero (x : ℝ) (hx : x ∈ Icc (0 : ℝ) T) : V x = 0 := by
    by_cases h₀ : x = 0
    · subst x
      exact intervalIntegral.integral_same
    · have hpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h₀)
      exact h ⟨x, hx.1⟩ hpos hx.2
  have hderiv : HasDerivAt V (F 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨le_rfl, hT'.le⟩
  have hd : HasDerivWithinAt (fun _ : ℝ => (0 : E)) (F 0) (Icc 0 (T : ℝ)) 0 :=
    hderiv.hasDerivWithinAt.congr_of_mem (fun x hx => (hzero x hx).symm) hz
  have he := hd.derivWithin (uniqueDiffOn_Icc hT' 0 hz)
  have he' := (hasDerivWithinAt_const (0 : ℝ) (Icc 0 (T : ℝ)) (0 : E)).derivWithin
    (uniqueDiffOn_Icc hT' 0 hz)
  simpa only [F, Real.toNNReal_zero, S.zero_apply] using he.symm.trans he'

end SpontaneousStochasticity.DissipationTheorem
