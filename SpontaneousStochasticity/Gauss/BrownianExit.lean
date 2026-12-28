module

public import SpontaneousStochasticity.Brown.Path
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import MarkovProcess.Path.ExitTime
import MarkovProcess.Trajectory.ExpectedExitTime
import SpontaneousStochasticity.Brown.SmoothStopped
import SpontaneousStochasticity.Brown.StoppingGeometry
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Brownian exit from the comparison cube

The stopped exponential gives the fixed-window exit estimate.
-/

public section

namespace SpontaneousStochasticity.Gauss

open Brown Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal Topology

private theorem gaussian_coordDeriv_exp {d : ℕ} (a : ℝ) (i j : Fin d) (x : Vec d) :
    euclideanCoordDeriv j (fun y : Vec d => Real.exp (a * y i)) x =
      Real.exp (a * x i) * (a * basisVec j i) := by
  let L : Vec d →L[ℝ] ℝ := a • ContinuousLinearMap.proj i
  have hL : HasFDerivAt (fun y : Vec d => a * y i) L x := L.hasFDerivAt
  rw [euclideanCoordDeriv, hL.exp.fderiv, smul_apply, smul_eq_mul]
  rfl

private theorem gaussian_coordLaplacian_exp {d : ℕ} (a : ℝ) (i : Fin d) (x : Vec d) :
    euclideanCoordLaplacian (fun y : Vec d => Real.exp (a * y i)) x =
      a ^ 2 * Real.exp (a * x i) := by
  have hd (j : Fin d) :
      euclideanCoordSecondDeriv j j (fun y : Vec d => Real.exp (a * y i)) x =
        if j = i then a ^ 2 * Real.exp (a * x i) else 0 := by
    let L : Vec d →L[ℝ] ℝ := a • ContinuousLinearMap.proj i
    have hL : HasFDerivAt (fun y : Vec d => a * y i) L x := L.hasFDerivAt
    have hD : euclideanCoordDeriv j (fun y : Vec d => Real.exp (a * y i)) =
        fun y => Real.exp (a * y i) * (a * basisVec j i) :=
      funext (gaussian_coordDeriv_exp a i j)
    unfold euclideanCoordSecondDeriv
    rw [hD]
    rw [(hL.exp.mul_const (a * basisVec j i)).fderiv]
    simp only [smul_apply, smul_eq_mul, L, ContinuousLinearMap.proj_apply,
      basisVec_apply]
    by_cases h : j = i
    · simp only [h, ite_true, mul_one]
      ring
    · simp only [h, Ne.symm h, ite_false, mul_zero]
  simp only [euclideanCoordLaplacian, hd, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem gaussian_coordLaplacian_congr {d : ℕ} {f g : Vec d → ℝ} {U : Set (Vec d)}
    (hU : IsOpen U) (h : EqOn f g U) {x : Vec d} (hx : x ∈ U) :
    euclideanCoordLaplacian f x = euclideanCoordLaplacian g x := by
  have hD (j : Fin d) : EqOn (euclideanCoordDeriv j f) (euclideanCoordDeriv j g) U := by
    intro y hy
    unfold euclideanCoordDeriv
    rw [(h.eventuallyEq_of_mem (hU.mem_nhds hy)).fderiv_eq]
  unfold euclideanCoordLaplacian
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold euclideanCoordSecondDeriv
  rw [((hD j).eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]

private theorem gaussian_closedCube_subset_ball {d : ℕ} {r : ℝ} (hr : 0 < r) :
    closure (openCube (0 : Vec d) r) ⊆ Metric.ball 0 (r + 1) := by
  refine (closure_minimal ?_ Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (show r / 2 < r + 1 by linarith only [hr]))
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hj := mem_pi.1 hx j (mem_univ j)
  change 0 - r / 2 < x j ∧ x j < 0 + r / 2 at hj
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith only [hj.1], by linarith only [hj.2]⟩

private theorem gaussian_brownian_stopped_exp {d : ℕ}
    (sigma : Set.Ioi (0 : ℝ)) {r : ℝ} (hr : 0 < r) (t : ℝ≥0)
    (a : ℝ) (i : Fin d) :
    let Q := openCube (0 : Vec d) r
    let mu := (brownianPathLaw sigma (0 : Vec d)).toMeasure
    let S := ContinuousPath.exitTimeTrunc Q t
    (∫⁻ p, ENNReal.ofReal (Real.exp (a * p (S p) i - sigma.1 * a ^ 2 * (S p : ℝ))) ∂mu) = 1 := by
  intro Q mu S
  let U : Set (Vec d) := Metric.ball 0 (r + 1)
  let χ : ContDiffBump (0 : Vec d) :=
    ⟨r + 1, r + 2, by positivity, by linarith⟩
  let f (y : Vec d) := Real.exp (a * y i)
  let φ (y : Vec d) := χ y * f y
  let lam := sigma.1 * a ^ 2
  have hlam : 0 ≤ lam := mul_nonneg sigma.property.le (sq_nonneg _)
  have hU : IsOpen U := Metric.isOpen_ball
  have hEq : EqOn φ f U := by
    intro y hy
    change χ y * f y = f y
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  have hQU : closure Q ⊆ U := gaussian_closedCube_subset_ball hr
  have hQ : IsOpen Q := (Resolvent.killed_openCube_domain 0 r).isOpen
  have h0 : (0 : Vec d) ∈ Q := mem_pi.2 fun j _ => by
    change 0 - r / 2 < (0 : ℝ) ∧ (0 : ℝ) < 0 + r / 2
    exact ⟨by linarith only [hr], by linarith only [hr]⟩
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := χ.contDiff.mul (by dsimp only [f]; fun_prop)
  have hc : HasCompactSupport φ := χ.hasCompactSupport.mul_right
  have hφ0 : φ 0 = 1 := by
    rw [hEq (hQU (subset_closure h0))]
    simp only [f, Pi.zero_apply, mul_zero, Real.exp_zero]
  have hLap (y : Vec d) (hy : y ∈ closure Q) :
      lam * φ y - sigma.1 * euclideanCoordLaplacian φ y = 0 := by
    rw [gaussian_coordLaplacian_congr hU hEq (hQU hy), hEq (hQU hy),
      gaussian_coordLaplacian_exp]
    dsimp only [lam, f]
    ring
  have hStop := ContinuousPath.isStoppingTime_exitTimeTrunc Q hQ t
  have hStopm := ContinuousPath.measurable_of_isStoppingTime S hStop
  have hIto := brownian_stopped_discounted_laplacian sigma φ hφ hc lam S hStop
    (ContinuousPath.exitTimeTrunc_le Q t) (0 : Vec d)
  let F (p : ContinuousPath (Vec d)) :=
    Real.exp (a * p (S p) i - lam * (S p : ℝ))
  have hExpect : (∫ p, F p ∂mu) = 1 := by
    rw [hφ0] at hIto
    refine (integral_congr_ae ?_).trans hIto.symm
    filter_upwards [brownianPathLaw_ae_start sigma (0 : Vec d)] with p hp
    have hmem {s : ℝ≥0} (hs : s ≤ S p) : p s ∈ closure Q :=
      brownian_mem_closure_of_le_exitTimeTrunc Q hQ p (hp ▸ h0) t s hs
    have hInt : (∫ s in (0 : ℝ)..(S p : ℝ), Real.exp (-lam * s) *
        (lam * φ (p s.toNNReal) - sigma.1 * euclideanCoordLaplacian φ (p s.toNNReal))) = 0 := by
      trans (∫ s in (0 : ℝ)..(S p : ℝ), (fun _ : ℝ => (0 : ℝ)) s)
      swap
      · exact intervalIntegral.integral_zero
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (S p).coe_nonneg] at hs
      have htime : s.toNNReal ≤ S p := by
        apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal s hs.1]
        exact hs.2
      dsimp only
      rw [hLap _ (hmem htime), mul_zero]
    rw [hInt, add_zero, hEq (hQU (hmem le_rfl))]
    dsimp only [F, f]
    rw [← Real.exp_add]
    congr 1
    ring
  have hMeas : Measurable F := by
    have he := ContinuousEval.continuous_eval.measurable.comp (measurable_id.prodMk hStopm)
    exact Real.continuous_exp.measurable.comp
      ((measurable_const.mul ((measurable_pi_apply i).comp he)).sub
        (measurable_const.mul (measurable_coe_nnreal_real.comp hStopm)))
  have hBound : ∀ᵐ p ∂mu, ‖F p‖ ≤ Real.exp (|a| * (r + 1)) := by
    filter_upwards [brownianPathLaw_ae_start sigma (0 : Vec d)] with p hp
    have hpos := hQU (brownian_mem_closure_of_le_exitTimeTrunc Q hQ p (hp ▸ h0) t (S p) le_rfl)
    rw [Metric.mem_ball, dist_zero_right] at hpos
    have hi := (norm_le_pi_norm (p (S p)) i).trans hpos.le
    rw [Real.norm_eq_abs] at hi
    have hprod : a * p (S p) i ≤ |a| * (r + 1) := by
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hi (abs_nonneg _))
    dsimp only [F]
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    exact (sub_le_self _ (mul_nonneg hlam (S p).coe_nonneg)).trans hprod
  have hInt : Integrable F mu := (integrable_const _).mono' hMeas.aestronglyMeasurable hBound
  change (∫⁻ p, ENNReal.ofReal (F p) ∂mu) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _), hExpect, ENNReal.ofReal_one]

private theorem gaussian_brownian_face_tail {d : ℕ}
    (sigma : Set.Ioi (0 : ℝ)) {r : ℝ} (hr : 0 < r)
    {t : ℝ≥0} (ht : 0 < t) (i : Fin d) (eps : ℝ) (heps : eps ^ 2 = 1) :
    let Q := openCube (0 : Vec d) r
    let S := ContinuousPath.exitTimeTrunc Q t
    (brownianPathLaw sigma (0 : Vec d)).toMeasure {p | r / 2 ≤ eps * p (S p) i} ≤
      ENNReal.ofReal (Real.exp (-(r ^ 2 / (16 * sigma.1 * (t : ℝ))))) := by
  intro Q S
  let mu := (brownianPathLaw sigma (0 : Vec d)).toMeasure
  let q := r / (4 * sigma.1 * (t : ℝ))
  have hs : 0 < sigma.1 := sigma.property
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hq : 0 < q := div_pos hr (by positivity)
  let a := eps * q
  let lam := sigma.1 * a ^ 2
  let F (p : ContinuousPath (Vec d)) :=
    ENNReal.ofReal (Real.exp (a * p (S p) i - lam * (S p : ℝ)))
  let b := Real.exp (q * (r / 2) - lam * (t : ℝ))
  have hb : 0 < b := Real.exp_pos _
  have hQ : IsOpen Q := (Resolvent.killed_openCube_domain 0 r).isOpen
  have hS := ContinuousPath.measurable_of_isStoppingTime S
    (ContinuousPath.isStoppingTime_exitTimeTrunc Q hQ t)
  have he := ContinuousEval.continuous_eval.measurable.comp (measurable_id.prodMk hS)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp <| Real.continuous_exp.measurable.comp
    ((measurable_const.mul ((measurable_pi_apply i).comp he)).sub
      (measurable_const.mul (measurable_coe_nnreal_real.comp hS)))
  have hsub : {p : ContinuousPath (Vec d) | r / 2 ≤ eps * p (S p) i} ⊆
      {p | ENNReal.ofReal b ≤ F p} := by
    intro p hp
    have hl := mul_le_mul_of_nonneg_left hp hq.le
    have hu := mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr (ContinuousPath.exitTimeTrunc_le Q t p))
      (show 0 ≤ lam from mul_nonneg hs.le (sq_nonneg _))
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    rw [show a * p (S p) i = q * (eps * p (S p) i) by dsimp only [a]; ring]
    exact sub_le_sub hl hu
  refine (measure_mono hsub).trans <| (meas_ge_le_lintegral_div hF.aemeasurable
    (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top).trans_eq ?_
  have hE : (∫⁻ p, F p ∂mu) = 1 := gaussian_brownian_stopped_exp sigma hr t a i
  rw [hE, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hb, one_div]
  dsimp only [b]
  rw [← Real.exp_neg]
  congr 2
  dsimp only [lam, a]
  rw [mul_pow, heps, one_mul]
  dsimp only [q]
  field_simp [hs.ne', htR.ne']
  ring

/-- Exit probability for a centered Brownian path of generator `sigma * Δ`.
The bound is obtained by stopping a signed coordinate exponential on each face. -/
theorem gaussian_brownian_exit_tail (d : ℕ)
    (sigma : Set.Ioi (0 : ℝ)) {r : ℝ} (hr : 0 < r)
    {t : ℝ≥0} (ht : 0 < t) :
    (brownianPathLaw sigma (0 : Vec d)).toMeasure
      {p | ContinuousPath.exitTime (openCube (0 : Vec d) r) p ≤ (t : ℝ≥0∞)} ≤
      (2 * d : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(r ^ 2 / (16 * sigma.1 * (t : ℝ))))) := by
  let Q := openCube (0 : Vec d) r
  let S := ContinuousPath.exitTimeTrunc Q t
  let mu := (brownianPathLaw sigma (0 : Vec d)).toMeasure
  let E (i : Fin d) (s : Bool) : Set (ContinuousPath (Vec d)) :=
    {p | r / 2 ≤ (if s then (1 : ℝ) else -1) * p (S p) i}
  have hQ : IsOpen Q := (Resolvent.killed_openCube_domain 0 r).isOpen
  have h0 : (0 : Vec d) ∈ Q := mem_pi.2 fun j _ => by
    change 0 - r / 2 < (0 : ℝ) ∧ (0 : ℝ) < 0 + r / 2
    exact ⟨by linarith only [hr], by linarith only [hr]⟩
  have hsub : {p | ContinuousPath.exitTime Q p ≤ (t : ℝ≥0∞)} ≤ᵐ[mu] ⋃ i, ⋃ s, E i s := by
    filter_upwards [brownianPathLaw_ae_start sigma (0 : Vec d)] with p hp hExit
    have hExit' : ContinuousPath.exitTime Q p ≤ (t : ℝ≥0∞) := hExit
    have hfin : ContinuousPath.exitTime Q p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hExit'
    have htime : S p = (ContinuousPath.exitTime Q p).toNNReal := by
      apply ENNReal.coe_inj.mp
      rw [ContinuousPath.coe_exitTimeTrunc_ennreal, min_eq_left hExit', ENNReal.coe_toNNReal hfin]
    have hfront := ContinuousPath.coordinate_exitTime_mem_frontier Q hQ p (hp ▸ h0) hfin
    have hout : p (S p) ∉ Q := by
      rw [htime]
      exact (hQ.frontier_eq ▸ hfront).2
    have hcoord : ∃ i, ¬ ((0 : Vec d) i - r / 2 < p (S p) i ∧
        p (S p) i < (0 : Vec d) i + r / 2) := by
      by_contra! hcon
      exact hout (mem_pi.2 fun i _ => hcon i)
    obtain ⟨i, hi⟩ := hcoord
    simp only [Pi.zero_apply, zero_sub, zero_add, not_and_or, not_lt] at hi
    rcases hi with hi | hi
    · exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨false, by
        change r / 2 ≤ (-1 : ℝ) * p (S p) i
        linarith only [hi]⟩⟩
    · exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨true, by
        change r / 2 ≤ (1 : ℝ) * p (S p) i
        simpa only [one_mul] using hi⟩⟩
  let b := ENNReal.ofReal (Real.exp (-(r ^ 2 / (16 * sigma.1 * (t : ℝ)))))
  have hEach (i : Fin d) (s : Bool) : mu (E i s) ≤ b :=
    gaussian_brownian_face_tail sigma hr ht i (if s then 1 else -1) (by cases s <;> norm_num)
  calc
    _ ≤ mu (⋃ i, ⋃ s, E i s) := Filter.EventuallySubset.measure_le hsub
    _ ≤ ∑ i, ∑ s, mu (E i s) :=
      (measure_iUnion_fintype_le mu _).trans (Finset.sum_le_sum fun i _ =>
        measure_iUnion_fintype_le mu _)
    _ ≤ ∑ _i : Fin d, ∑ _s : Bool, b :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => hEach i s
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
        Fintype.card_fin]
      change (d : ℝ≥0∞) * (2 * b) = 2 * d * b
      ac_rfl

end SpontaneousStochasticity.Gauss
