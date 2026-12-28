module

public import SpontaneousStochasticity.Deductions.Approximation.Discount
public import SpontaneousStochasticity.PathResults.Interfaces.CubeEstimates
public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import all SpontaneousStochasticity.PathResults.UnitSource.Main
import Algsuperdiff.Section5.Support.Representative
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm

/-! # Identification of continuous discounted solutions on cubes -/

public section

namespace SpontaneousStochasticity.Deductions.Approximation

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

open DivergenceFormProcess.Form Pairing Resolvent ZeroTraceSobolev TopologicalSpace
open Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions
open scoped Distributions

theorem cube_one (z : Vec d) {r : ℝ} (hr : 0 < r) :
    ∃ f : 𝓓((⊤ : Opens (Vec d)), ℝ), ∀ x ∈ openCube z r, f x = 1 := by
  obtain ⟨ψ, hp, _, hone, hs⟩ := exists_contDiff_one_on_compact_tsupport_subset
    (isCompact_closedBall z (r/2))
    (Metric.closedBall_subset_ball (show r/2 < r by linarith)) Metric.isOpen_ball
  have hc : HasCompactSupport ψ := (isCompact_closedBall z r).of_isClosed_subset
    (isClosed_tsupport ψ) (hs.trans Metric.ball_subset_closedBall)
  refine ⟨⟨ψ, hp, hc, subset_univ _⟩, ?_⟩
  rw [Classical.openCube_eq_supBall z hr]
  exact fun _ hx => hone (Metric.ball_subset_closedBall hx)

theorem cube_memLp {E : Type} [NormedAddCommGroup E] {g : Vec d → E}
    (hg : Continuous g) (z : Vec d) {r : ℝ} (hr : 0 < r) :
    MemLp g ∞ (volume.restrict (openCube z r)) := by
  rw [Classical.openCube_eq_supBall z hr]
  obtain ⟨B, hB⟩ := (isCompact_closedBall z (r/2)).exists_bound_of_continuousOn hg.continuousOn
  apply memLp_top_of_bound hg.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hB x (Metric.ball_subset_closedBall hx)

variable [NeZero d] {Q : Set (Vec d)} {ν b : ℝ} {k : CoeffField d} {f v : Vec d → ℝ}

/-- The weak solution underlying any continuous representative is the
variational resolvent of its scalar load. -/
theorem lift_eq (hQ : IsOpenBoundedConvexDomain Q) (hν : 0 < ν) (hb : 0 ≤ b)
    (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    {F : ScalarL2 Q} (hF : ⇑F =ᵐ[volume.restrict Q] f)
    (hv : represents Q ν b k f v) :
    killedSkewResolventL2 hQ hν hb hk F =ᵐ[volume.restrict Q] v := by
  obtain ⟨u, hu, hw⟩ := hv.2.2
  have he : ofH10Function u = killedSkewResolventLinear hQ hν hb hk F := by
    apply (killedSkewResolventLinear_weak_iff hQ hν hb hk hs F _).mp
    apply (killed_weak_lift_iff hQ F u).mpr
    apply IsScalarForcedWeakSolution.congr_datum hw
    filter_upwards [hF] with x hx
    rw [hx]
  change ⇑(toL2 (killedSkewResolventLinear hQ hν hb hk F)) =ᵐ[volume.restrict Q] v
  rw [← he, toL2_ofH10Function]
  exact u.toH1Function.coeFn_toScalarL2.trans hu

theorem unique_rep (hQ : IsOpenBoundedConvexDomain Q) (hν : 0 < ν) (hb : 0 ≤ b)
    (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    {F : ScalarL2 Q} (hF : ⇑F =ᵐ[volume.restrict Q] f)
    {w : Vec d → ℝ} (hv : represents Q ν b k f v) (hw : represents Q ν b k f w) :
    v = w := by
  have he := (lift_eq hQ hν hb hk hs hF hv).symm.trans (lift_eq hQ hν hb hk hs hF hw)
  funext x
  by_cases hx : x ∈ Q
  · exact Algsuperdiff.Section5.Support.eqOn_of_ae_eq_of_continuousOn hQ.isOpen he
      hv.1.continuousOn hw.1.continuousOn hx
  rw [hv.2.1 x hx, hw.2.1 x hx]

/-- The exit estimate of Proposition 7.8 follows from the unit source
case of Lemma 7.7 and the smooth killed identity. -/
theorem exit_estimate (hc : containmentStmt) (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (h : SmoothStream d) (ν : Ioi (0 : ℝ)) (L : Family d),
      SmoothOccupations h ν L → ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ T : ℝ≥0, 0 < T → ∀ x ∈ openCube z (r/3),
      let σ := (Contain.streamOscillation (openCube z r) h.1).toReal
      (L x).toMeasure.real {w | ContinuousPath.exitTime (openCube z r) w ≤ (T : ℝ≥0∞)} ≤
        Real.exp 1 * (C * (1 + σ / ν.val) ^ C *
          Real.exp (-(r * Real.sqrt (ν.val * (T : ℝ)⁻¹)) / (C * (ν.val + σ)))) := by
  obtain ⟨C, hC, h⟩ := hc d hd
  refine ⟨C, hC, ?_⟩
  intro H a L hL z r hr T hT x hx
  have ht : 0 < (T : ℝ) := hT
  have hb := inv_pos.mpr ht
  have hQ := killed_openCube_domain z r
  have hsub : openCube z r ⊆ Metric.closedBall z (r/2) := by
    rw [Classical.openCube_eq_supBall z hr]
    exact Metric.ball_subset_closedBall
  have hxQ : x ∈ openCube z r := by
    rw [Classical.openCube_eq_supBall z hr]
    rw [Classical.openCube_eq_supBall z (by positivity : 0 < r/3)] at hx
    exact Metric.ball_subset_ball (by linarith : r/3/2 ≤ r/2) hx
  have hk := H.2.1.continuous
  obtain ⟨B, hB⟩ := ((isCompact_closedBall z (r/2)).image
    (ShellField.continuous_matrixOperatorNorm.comp hk)).bddAbove
  obtain ⟨-, v, hv, he⟩ := h z r a.val _ hr a.property hb H.1 hk.continuousOn
    (fun y _ => H.2.2.2 y) ⟨B, fun y hy => hB ⟨y, hsub hy, rfl⟩⟩
  obtain ⟨f, hf⟩ := cube_one z hr
  obtain ⟨w, hw, hwL⟩ := hL z r hr _ hb f
  have : IsFiniteMeasure (volume.restrict (openCube z r)) := hQ.isFiniteMeasure_restrict_volume
  let F : ScalarL2 (openCube z r) := Lp.const 2 _ (1 : ℝ)
  have heq : w = v := by
    apply unique_rep hQ a.property hb.le (cube_memLp hk z hr)
      (Eventually.of_forall H.2.2.2) (F := F) (Lp.coeFn_const 2 _ (1 : ℝ)) _ hv
    obtain ⟨hwc, hwz, u, hu, hwk⟩ := hw
    refine ⟨hwc, hwz, u, hu, IsScalarForcedWeakSolution.congr_datum hwk ?_⟩
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with y hy
    simp only [hf y hy, Function.const_apply]
  have hval := hwL x (subset_closure hxQ)
  rw [heq] at hval
  refine (fast_exit (L x) hQ.isOpen hf T hT).trans ?_
  rw [← hval]
  exact mul_le_mul_of_nonneg_left (he x hx) (Real.exp_pos _).le

omit [NeZero d] in
/-- Uniform oscillation at arbitrary centers from the square-root growth
of the smooth approximations. -/
theorem oscillation_growth {H : ℕ → SmoothStream d} {k : CoeffField d}
    (hH : Controlled H k) :
    ∃ B : ℝ, 0 < B ∧ ∀ n z r, 0 < r →
      (Contain.streamOscillation (openCube z r) (H n).1).toReal ≤
        B * Real.sqrt (1 + ‖z‖ + r) := by
  obtain ⟨S, hS, hg⟩ := hH.2
  refine ⟨1 + (d : ℝ)^2 * (S + S), by positivity, ?_⟩
  intro n z r hr
  let M := Real.sqrt (1 + ‖z‖ + r)
  have hc (x : openCube z r) : ‖(H n).1 x‖ ≤ S * M := by
    apply (hg n x).trans
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hS.le
    generalize hx' : x.val = y
    have hx : y ∈ openCube z r := hx' ▸ x.property
    rw [Classical.openCube_eq_supBall z hr, Metric.mem_ball, dist_eq_norm] at hx
    linarith [norm_le_norm_sub_add y z]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine iSup_le fun x => iSup_le fun y => ENNReal.ofReal_le_ofReal ?_
  let A := (H n).1 x - (H n).1 y
  calc
    matrixOperatorNorm A ≤ ∑ i, ∑ j, |A i j| :=
      (matrixOperatorNorm_le_matrixFrobeniusNorm A).trans
        (matrixFrobeniusNorm_le_sum_abs_entries A)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖A‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        simpa only [Real.norm_eq_abs] using Matrix.norm_entry_le_entrywise_sup_norm A
    _ = (d : ℝ)^2 * ‖A‖ := by simp [sq, mul_assoc]
    _ ≤ (d : ℝ)^2 * (S * M + S * M) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hc x) (hc y))) (sq_nonneg _)
    _ ≤ _ := by
      change _ ≤ (1 + (d : ℝ)^2 * (S + S)) * M
      linarith only [show 0 ≤ M from Real.sqrt_nonneg _]

end SpontaneousStochasticity.Deductions.Approximation
