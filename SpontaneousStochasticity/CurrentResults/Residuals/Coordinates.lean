module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Operators
public import SpontaneousStochasticity.Twoform.Flux
import SpontaneousStochasticity.Twoform.Coupled
import SpontaneousStochasticity.Twoform.Poisson

/-! # The residual in vector L² and the cost of a trial -/

public section

namespace SpontaneousStochasticity.CurrentResults.Residuals

open DivergenceFormProcess.Form Homogenization MeasureTheory TopologicalSpace
open ZeroTraceSobolev Twoform Yaglom

variable {d : ℕ} {γ : ℝ} {Q : Opens (Vec d)}
variable (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
variable (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))

local notation "V" => HilbertVectorL2 (Q : Set (Vec d))

/-- The prescribed current identity holds on representatives precisely when it
holds for the Hilbert space classes. -/
theorem hasResidual_iff (ν : PosReal) (t : DirichletTrial Q) (b : V) :
    HasResidual hg k ν t b ↔
      t.2.1.1 = ν.1 • gradient (ofH10Function t.1) +
        twoform_streamMultiplier hg k hQ (gradient (ofH10Function t.1)) +
        Real.sqrt ν.1 • b := by
  let P := gradient (ofH10Function t.1)
  let K := twoform_streamMultiplier hg k hQ
  let J := ν.1 • P + K P + Real.sqrt ν.1 • b
  have he : J =ᵐ[volume.restrict (Q : Set (Vec d))] fun x =>
      HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x)
        (t.1.toH1Function.grad x)) + Real.sqrt ν.1 • b x := by
    filter_upwards [Lp.coeFn_add (ν.1 • P + K P) (Real.sqrt ν.1 • b),
      Lp.coeFn_add (ν.1 • P) (K P), Lp.coeFn_smul ν.1 P,
      Lp.coeFn_smul (Real.sqrt ν.1) b, twoform_streamMultiplier_ae hg k hQ P,
      t.1.toH1Function.coeFn_gradToHilbertVectorL2] with x hj ha hn hb hk hp
    have hP : P x = WithLp.toLp 2 (t.1.toH1Function.grad x) := by
      unfold P
      rw [gradient_ofH10Function]
      exact hp
    change (ν.1 • P + K P + Real.sqrt ν.1 • b) x = _
    rw [hj, Pi.add_apply, ha, Pi.add_apply, hn, hb, Pi.smul_apply, Pi.smul_apply, hk,
      hP, twoform_matVecMul_viscous]
    rfl
  change (t.2.1.1 =ᵐ[volume.restrict (Q : Set (Vec d))] _) ↔ t.2.1.1 = J
  exact ⟨fun h => Lp.ext (h.trans he.symm), fun h => h.symm ▸ he⟩

include hQ in
/-- Each trial has a unique residual at positive viscosity. -/
theorem existsUnique_residual (ν : PosReal) (t : DirichletTrial Q) :
    ∃! b : V, HasResidual hg k ν t b := by
  let P := gradient (ofH10Function t.1)
  let F := ν.1 • P + twoform_streamMultiplier hg k hQ P
  have hn := (Real.sqrt_pos.mpr ν.2).ne'
  simp only [hasResidual_iff hg k hQ]
  refine ⟨(Real.sqrt ν.1)⁻¹ • (t.2.1.1 - F), ?_, fun b hb => ?_⟩
  · change t.2.1.1 = F + Real.sqrt ν.1 • ((Real.sqrt ν.1)⁻¹ • (t.2.1.1 - F))
    rw [smul_inv_smul₀ hn, add_sub_cancel]
  · change t.2.1.1 = F + Real.sqrt ν.1 • b at hb
    rw [hb, add_sub_cancel_left, inv_smul_smul₀ hn]

private theorem residual_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : PosReal) (H P b : E) (hb : Real.sqrt ν.1 • b = H - ν.1 • P) :
    ‖b‖ ^ 2 = ν.1 * ‖P‖ ^ 2 + ν.1⁻¹ * ‖H‖ ^ 2 - 2 * inner ℝ H P := by
  have h := congrArg (fun x : E => ‖x‖ ^ 2) hb
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ν.2.le,
    norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  apply mul_left_cancel₀ ν.2.ne'
  rw [h, mul_sub, mul_add, mul_inv_cancel_left₀ ν.2.ne']
  ring

private theorem load_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : PosReal) (v w : E) :
    lam.1⁻¹ * ‖lam.1 • v + w‖ ^ 2 =
      lam.1 * ‖v‖ ^ 2 + lam.1⁻¹ * ‖w‖ ^ 2 + 2 * inner ℝ w v := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm v w,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  apply mul_left_cancel₀ lam.2.ne'
  rw [mul_inv_cancel_left₀ lam.2.ne', mul_add, mul_add, mul_inv_cancel_left₀ lam.2.ne']
  ring

include hQ in
/-- Lemma 10.4(i). The cross terms in the load and residual squares cancel
by the source equation and skew symmetry. -/
theorem trialCost_eq (lam ν : PosReal) (t : DirichletTrial Q) (b : V)
    (hb : HasResidual hg k ν t b) :
    trialCost hg k lam ν t = ENNReal.ofReal (lam.1⁻¹ * ‖load lam t‖ ^ 2 + ‖b‖ ^ 2) := by
  let P := gradient (ofH10Function t.1)
  let K := twoform_streamMultiplier hg k hQ
  have hJ : t.2.1.1 = ν.1 • P + K P + Real.sqrt ν.1 • b :=
    (hasResidual_iff hg k hQ ν t b).mp hb
  have hs := residual_square ν (t.2.1.1 - K P) P b (by rw [hJ]; abel)
  have hk : inner ℝ (K P) P = 0 := by
    have h : inner ℝ (K P) P = -inner ℝ (K P) P := twoform_stream_skew hg k hQ P P
    linarith only [h]
  have hw : inner ℝ t.2.1.1 P = inner ℝ t.2.1.2 (potential t) := by
    rw [show P = gradient (ofH10Function t.1) from rfl, twoform_current_pairing,
      toL2_ofH10Function]
    rfl
  rw [inner_sub_left, hk, sub_zero, hw] at hs
  have hl := lam.2
  have hn := ν.2
  rw [trialCost, twoform_currentEnergy_eq hg k hQ, ← ENNReal.ofReal_add (by positivity)
    (by positivity), load, load_square, hs]
  congr 1
  dsimp only [K, P]
  ring

end SpontaneousStochasticity.CurrentResults.Residuals
