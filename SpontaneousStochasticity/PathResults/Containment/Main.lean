module

public import SpontaneousStochasticity.PathResults.Interfaces.CubeEstimates
import SpontaneousStochasticity.Resolvent.Weak
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Contain.HalfCube
import SpontaneousStochasticity.Contain.DecayArithmetic
import SpontaneousStochasticity.Contain.MoserLocal
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra
import Homogenization.CoarseGraining.ThetaEllipticity

/-! # Discounted exits for bounded skew fields on an open cube

We center the coefficient inside the cube before extending it measurably.
The layer estimate and the local maximum principle then use the same
operator norm bound, regardless of the boundary behavior of the field.
-/

public section

namespace SpontaneousStochasticity.PathResults.Containment

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set
open DivergenceFormProcess.Form Contain
open scoped ENNReal

variable {d : ℕ} {Q : Set (Vec d)}

private theorem oscillation_finite {k : CoeffField d}
    (hb : ∃ B : ℝ, ∀ x ∈ Q, matrixOperatorNorm (k x) ≤ B) :
    streamOscillation Q k < ⊤ := by
  obtain ⟨B, hB⟩ := hb
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B + B))
  refine iSup_le fun x => iSup_le fun y => ENNReal.ofReal_le_ofReal ?_
  unfold matrixOperatorNorm
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hB x x.2) (hB y y.2))

private theorem centered_bound [NeZero d] {k : CoeffField d} {ν : ℝ}
    (hν : 0 < ν) (ho : streamOscillation Q k < ⊤)
    {x z : Vec d} (hx : x ∈ Q) (hz : z ∈ Q) :
    matrixOperatorNorm (ν • (1 : Mat d) + (k x - k z)) ≤
      ν + (streamOscillation Q k).toReal := by
  have h : ENNReal.ofReal (matrixOperatorNorm (k x - k z)) ≤ streamOscillation Q k :=
    le_iSup_of_le ⟨x, hx⟩ (le_iSup_of_le ⟨z, hz⟩ le_rfl)
  have he := ENNReal.toReal_mono ho.ne h
  rw [ENNReal.toReal_ofReal (matrixOperatorNorm_nonneg _)] at he
  have ht := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub
    (ν • (1 : Mat d) + (k x - k z)) (ν • (1 : Mat d))
  rw [add_sub_cancel_left, matrixOperatorNorm_smul_one_eq_of_nonneg hν.le] at ht
  exact ht.trans (add_le_add_right he ν)

private noncomputable def constantOneH1 (hQ : IsOpenBoundedConvexDomain Q) : H1Function Q :=
  H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ
    (contDiff_const : ContDiff ℝ 1 (fun _ : Vec d => (1 : ℝ)))

private theorem constantOneH1_apply (hQ : IsOpenBoundedConvexDomain Q) (x : Vec d) :
    (constantOneH1 hQ).toFun x = 1 := rfl

private theorem constantOneH1_grad (hQ : IsOpenBoundedConvexDomain Q) (x : Vec d) :
    (constantOneH1 hQ).grad x = 0 := by
  ext i
  simp only [constantOneH1, H1Function.ofContDiffOnIsOpenBoundedConvexDomain,
    H1Function.ofContDiffOnIsSobolevRegularDomain, fderiv_const_apply, zero_apply, Pi.zero_apply]

private theorem discountedEquation {a : CoeffField d} {lam : ℝ}
    (hQ : IsOpenBoundedConvexDomain Q) (u : H10Function Q)
    (hu : IsScalarForcedWeakSolution a Q
      (fun x => 1 - lam * u.toH1Function.toFun x) u.toH1Function) :
    let w := constantOneH1 hQ - lam • u.toH1Function
    IsScalarForcedWeakSolution a Q (fun x => -(lam * w.toFun x)) w := by
  dsimp only
  constructor
  · have hm := (constantOneH1 hQ - lam • u.toH1Function).memL2.const_smul (-lam)
    convert hm using 1
    funext x
    exact (neg_mul _ _).symm
  · intro phi
    simp only [H1Function.sub_grad, constantOneH1_grad, H1Function.smul_grad, zero_sub,
      ← neg_smul, matVecMul_smul, vecDot_smul_left, integral_const_mul, hu.2 phi,
      H1Function.sub_toFun, constantOneH1_apply, H1Function.smul_toFun]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring

/-- Centering the stream gives a measurable coefficient for which the
discounted transform solves the homogeneous equation on the cube. -/
private theorem centered_equation [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    {z : Vec d} (hz : z ∈ Q) {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    {k : CoeffField d} (hc : ContinuousOn k Q)
    (hk : ∀ x ∈ Q, matTranspose (k x) = -k x) (ho : streamOscillation Q k < ⊤)
    {v : Vec d → ℝ} (hv : represents Q ν lam k (fun _ => 1) v) :
    ∃ (a : CoeffField d) (w : H1Function Q), Measurable a ∧
      w.toFun =ᵐ[volume.restrict Q] (fun x => 1 - lam * v x) ∧
      (∀ᵐ x ∂volume.restrict Q, 0 ≤ w.toFun x ∧ w.toFun x ≤ 1) ∧
      IsScalarForcedWeakSolution a Q (fun x => -(lam * w.toFun x)) w ∧
      (∀ x ∈ Q, matrixOperatorNorm (a x) ≤ ν + (streamOscillation Q k).toReal) ∧
      (∀ x ∈ Q, ∀ p, vecDot (matVecMul (a x) p) p = ν * vecNormSq p) := by
  classical
  obtain ⟨u, huv, hu⟩ := hv.2.2
  let w := constantOneH1 hQ - lam • u.toH1Function
  have hw (x : Vec d) : w.toFun x = 1 - lam * u.toH1Function.toFun x := by
    simp only [w, H1Function.sub_toFun, constantOneH1_apply, H1Function.smul_toFun]
  let b := fun x => ν • (1 : Mat d) + (k x - k z)
  let a := Q.piecewise b (fun _ => 0)
  have hm := hQ.isOpen.measurableSet
  have hb : ContinuousOn b Q := continuousOn_const.add (hc.sub continuousOn_const)
  have ha (x : Vec d) (hx : x ∈ Q) : a x = ν • (1 : Mat d) + (k x - k z) :=
    Set.piecewise_eq_of_mem _ _ _ hx
  refine ⟨a, w, hb.measurable_piecewise continuousOn_const hm, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [huv] with x hx
    rw [hw, hx]
  · have hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x :=
      (ae_restrict_mem hm).mono hk
    have hlo := Resolvent.killedWeak_nonneg hQ hν hlam.le hs u hu
      (Filter.Eventually.of_forall fun _ => zero_le_one)
    have hhi := Resolvent.killedWeak_abs_le hQ hν hlam hs u hu zero_le_one
      (Filter.Eventually.of_forall fun _ => by norm_num)
    filter_upwards [hlo, hhi] with x hx h'
    rw [hw]
    have hmul := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h') hlam.le
    rw [mul_one, mul_inv_cancel₀ hlam.ne'] at hmul
    exact ⟨sub_nonneg.mpr hmul, sub_le_self _ (mul_nonneg hlam.le hx)⟩
  · have he : (fun x => ν • (1 : Mat d) + k x) =ᵐ[volume.restrict Q] (fun x => a x + k z) := by
      filter_upwards [ae_restrict_mem hm] with x hx
      rw [ha x hx, add_assoc, sub_add_cancel]
    exact (Resolvent.killedWeak_add_skew_const (hk z hz)).mp
      ((Resolvent.killedWeak_congr_coeff he).mp (discountedEquation hQ u hu))
  · intro x hx
    rw [ha x hx]
    exact centered_bound hν ho hx hz
  · intro x hx p
    apply DivergenceFormProcess.Decay.vecDot_matVecMul_eq_of_scalar_add_skew (ha x hx) _ p
    rw [matTranspose, Matrix.transpose_sub, ← matTranspose, ← matTranspose, hk x hx, hk z hz]
    abel

private theorem ball_subset_half_cube (z : Vec d) {r : ℝ} (hr : 0 < r)
    {x : Vec d} (hx : x ∈ openCube z (r / 3)) :
    euclideanBall x (2 * (r / 24)) ⊆ openCube z (r / 2) := by
  intro y hy
  rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z (by positivity)] at hx ⊢
  have hx' := Metric.mem_ball.mp hx
  have hy' := Metric.mem_ball.mp (euclideanBall_subset_metricBall (by positivity) hy)
  exact Metric.mem_ball.mpr (by linarith only [hx', hy', dist_triangle y x z])

private theorem half_cube_subset (z : Vec d) {r : ℝ} (hr : 0 < r) :
    openCube z (r / 2) ⊆ openCube z r := by
  rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z (half_pos hr),
    SpontaneousStochasticity.Classical.openCube_eq_supBall z hr]
  exact Metric.ball_subset_ball (by linarith)

private theorem normalized_ball_mass (z x : Vec d) {r : ℝ}
    (hr : 0 < r) (hx : x ∈ openCube z (r / 3)) (u : H1Function (openCube z r))
    (N : ℕ)
    (hE : (∫ y in openCube z (r / 2), u.toFun y ^ 2) ≤ (5 : ℝ)⁻¹ ^ N * r ^ d) :
    Real.sqrt (((r / 24) ^ d)⁻¹ * ∫ y in euclideanBall x (2 * (r / 24)), u.toFun y ^ 2) ≤
      Real.sqrt ((24 : ℝ) ^ d) * Real.sqrt ((5 : ℝ)⁻¹ ^ N) := by
  let V := euclideanBall x (2 * (r / 24))
  have hsub := ball_subset_half_cube z hr hx
  have hi : (∫ y in V, u.toFun y ^ 2) ≤ ∫ y in openCube z (r / 2), u.toFun y ^ 2 :=
    setIntegral_mono_set
      (u.memL2.integrable_sq.mono_measure
        (Measure.restrict_mono (half_cube_subset z hr) le_rfl))
      (Filter.Eventually.of_forall fun y => sq_nonneg (u.toFun y))
      (Filter.Eventually.of_forall hsub)
  have hscale : (((r / 24) ^ d)⁻¹ * r ^ d) = (24 : ℝ) ^ d := by
    rw [div_pow, inv_div, div_mul_cancel₀ _ (pow_pos hr _).ne']
  calc
    _ ≤ Real.sqrt ((((r / 24) ^ d)⁻¹) * ((5 : ℝ)⁻¹ ^ N * r ^ d)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hi.trans hE) (by positivity))
    _ = _ := by
      rw [show (((r / 24) ^ d)⁻¹) * ((5 : ℝ)⁻¹ ^ N * r ^ d) =
          ((((r / 24) ^ d)⁻¹) * r ^ d) * (5 : ℝ)⁻¹ ^ N by ring, hscale, Real.sqrt_mul (by positivity)]

/-- Lemma 7.7. On the middle third of a cube the discounted exit estimate
depends on the bounded continuous skew field only through its oscillation. -/
theorem containment (hunit : unitSourceStmt) : containmentStmt := by
  intro d hd
  let : NeZero d := ⟨by omega⟩
  obtain ⟨B, S, hB, _, hMax⟩ := containment_exists_local_maximum d hd
  let K := Real.sqrt ((24 : ℝ) ^ d)
  have hK : 0 < K := Real.sqrt_pos.2 (pow_pos (by norm_num) _)
  obtain ⟨C, hC, hExp⟩ := containment_exists_exp_bound (B * K) S (mul_pos hB hK)
  refine ⟨C, hC, ?_⟩
  intro z r ν lam hr hν hlam Q k hc hk hb osc
  have ho : osc < ⊤ := oscillation_finite hb
  obtain ⟨v, hv⟩ := hunit d hd z r ν lam hr hν hlam k hc hk hb
  refine ⟨ho, v, hv, ?_⟩
  have hz : z ∈ Q := by
    rw [show Q = Metric.ball z (r / 2) from Classical.openCube_eq_supBall z hr]
    exact Metric.mem_ball_self (half_pos hr)
  obtain ⟨a, w, ha, hw, hw01, heq, hbound, hquad⟩ :=
    centered_equation (Resolvent.killed_openCube_domain z r) hz hν hlam hc hk ho hv
  let A := ν + osc.toReal
  have hνA : ν ≤ A := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hA := hν.trans_le hνA
  let N := ⌊r * Real.sqrt (ν * lam) / (8 * A)⌋₊
  have hE := containment_half_cube_mass z hr hν hlam hA heq hw01 hbound hquad
  have hsub := containment_subsolution_of_discounted_eq hlam.le heq (hw01.mono fun _ hy => hy.1)
  have hprice := hExp (K := A / ν) (T := r * Real.sqrt (ν * lam) / A)
    ((le_div_iff₀ hν).2 (by simpa only [one_mul] using hνA)) (by positivity)
  have hN : ⌊(r * Real.sqrt (ν * lam) / A) / 8⌋₊ = N := by
    dsimp only [N]
    rw [div_div, mul_comm A]
  rw [hN] at hprice
  intro x hx
  let ρ := r / 24
  let V := euclideanBall x (2 * ρ)
  have hρ : 0 < ρ := div_pos hr (by norm_num)
  have hV : V ⊆ Q := (ball_subset_half_cube z hr hx).trans (half_cube_subset z hr)
  have hopen := isOpen_euclideanBall x (2 * ρ)
  have hsubV := containment_subsolution_restrict hsub hopen hV
  have hW : ContinuousOn (fun y => 1 - lam * v y) V :=
    (continuous_const.sub (continuous_const.mul hv.1)).continuousOn
  have hμ := Measure.restrict_mono hV (le_refl (volume : Measure (Vec d)))
  have hp := hMax x hρ hν hνA ha
    (fun y hy => hbound y (hV hy)) (fun y hy => hquad y (hV hy))
    hsubV zero_le_one (ae_mono hμ hw01) hW (ae_mono hμ hw) x
    (by
      change euclideanSqDist x x < ρ ^ 2
      rw [euclideanSqDist_self]
      positivity)
  have hm := normalized_ball_mass z x hr hx w N hE
  calc
    _ ≤ |1 - lam * v x| := le_abs_self _
    _ ≤ B * (A / ν) ^ S * (K * Real.sqrt ((5 : ℝ)⁻¹ ^ N)) :=
      hp.trans (mul_le_mul_of_nonneg_left hm (by positivity))
    _ = B * K * (A / ν) ^ S * Real.sqrt ((5 : ℝ)⁻¹ ^ N) := by ring
    _ ≤ C * (A / ν) ^ C * Real.exp (-(r * Real.sqrt (ν * lam) / A) / C) := hprice
    _ = _ := by
      have hratio : A / ν = 1 + osc.toReal / ν := by
        rw [show A = ν + osc.toReal from rfl, add_div, div_self hν.ne']
      rw [hratio, ← neg_div, div_div, mul_comm A]

end SpontaneousStochasticity.PathResults.Containment

namespace SpontaneousStochasticity.PathResults

export Containment (containment)

end SpontaneousStochasticity.PathResults
