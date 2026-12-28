module

public import SpontaneousStochasticity.Deductions.InterfacesRemarks
public import SpontaneousStochasticity.CurrentResults.Interfaces.Operators
import SpontaneousStochasticity.Rigidity.Energy
import SpontaneousStochasticity.CurrentResults.Residuals.Coordinates
import SpontaneousStochasticity.Twoform.Coupled
import SpontaneousStochasticity.Twoform.EnergySpace
import SpontaneousStochasticity.Twoform.Poisson
import SpontaneousStochasticity.Deductions.Current.Pairings
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeNullLagrangian

/-! # Trial energy and constant skew changes of the stream -/

public section

namespace SpontaneousStochasticity.Deductions.Trials

open Resolvent Homogenization CurrentResults Filter MeasureTheory TopologicalSpace Yaglom
open DivergenceFormProcess.Form ZeroTraceSobolev Twoform
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open scoped ENNReal NNReal Topology Distributions

private theorem balance (a b ε : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 < ε) :
    ∃ ν : PosReal, ν.1 * a ^ 2 + ν.1⁻¹ * b ^ 2 ≤ 2 * a * b + ε := by
  rcases ha.eq_or_lt with h|h
  · subst a
    refine ⟨⟨(1 + b ^ 2) / ε, by positivity⟩, ?_⟩
    simp [inv_div]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rcases hb.eq_or_lt with g|g
  · subst b
    refine ⟨⟨ε / a ^ 2, by positivity⟩, ?_⟩
    simp [div_mul_cancel₀ _ (pow_ne_zero 2 h.ne')]
  refine ⟨⟨b / a, div_pos g h⟩, ?_⟩
  change b / a * a ^ 2 + (b / a)⁻¹ * b ^ 2 ≤ _
  rw [inv_div, sq a, sq b, ← mul_assoc, div_mul_cancel₀ _ h.ne',
    ← mul_assoc, div_mul_cancel₀ _ g.ne']
  linarith

/-- Minimizing over positive viscosities gives twice the product of the norms. -/
theorem energyInfimum : energyInfimumStmt := by
  intro d γ hg k M Q μ p v
  let a := eLpNorm (fun x => WithLp.toLp 2 (v.grad x)) 2 μ
  let b := eLpNorm (currentResidual hg k v p.2) 2 μ
  refine le_antisymm ?_ (le_iInf fun ν => Rigidity.rigidity_product_le_currentEnergy hg k ν v p.2)
  have ha : a ≠ ⊤ :=
    (memHilbertVectorL2_hilbertifyVecField v.grad_memVectorL2).eLpNorm_ne_top
  have hb : b ≠ ⊤ := by
    unfold b
    rw [eLpNorm_congr_ae (twoform_residual_ae hg k (twoform_triadic_domain M) p.1 p.2)]
    exact (Lp.memLp _).eLpNorm_ne_top
  apply ENNReal.le_of_forall_pos_le_add
  intro ε he _
  have he' : 0 < (ε : ℝ) := by exact_mod_cast he
  obtain ⟨ν, h⟩ := balance a.toReal b.toReal ε ENNReal.toReal_nonneg ENNReal.toReal_nonneg he'
  refine (iInf_le _ ν).trans ?_
  have hv := ν.2
  have H := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hv.le,
    ENNReal.ofReal_mul (inv_nonneg.mpr hv.le), ENNReal.ofReal_inv_of_pos hv,
    ENNReal.ofReal_add (by positivity) he'.le, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at H
  simpa only [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal] using! H

variable {d : ℕ} {Q : Opens (Vec d)} {γ : ℝ}

/-- The fixed-viscosity excess is exactly the squared norm of the normalized
difference from the viscous current. -/
theorem squareIdentity (loads : loadsResidualsStmt) [NeZero d] (hd : 2 ≤ d)
    (hg : 0 < γ ∧ γ ≤ 1/32) (k : OmegaReg d γ) (M : ℕ+) (ν : PosReal)
    (p : DirichletTrial (triadicCube d M)) :
    ∃ b, HasResidual hg k ν p b ∧
      (currentEnergy hg k ν p.1.toH1Function p.2).toReal -
        2 * inner ℝ p.2.1.2 (potential p) = ‖b‖ ^ 2 := by
  obtain ⟨_, _, h, _⟩ := loads d hd γ hg k M ⟨1, one_pos⟩ ν
  obtain ⟨b, hb, _⟩ := h p
  refine ⟨b, hb, ?_⟩
  have hQ := twoform_triadic_domain (d := d) M
  let P := gradient (ofH10Function p.1)
  let K := twoform_streamMultiplier hg k hQ
  have hsk : inner ℝ (K P) P = 0 := by
    have hs : inner ℝ (K P) P = -inner ℝ (K P) P := twoform_stream_skew hg k hQ P P
    linarith
  have hw : inner ℝ p.2.1.1 P = inner ℝ p.2.1.2 (potential p) := by
    unfold P
    rw [twoform_current_pairing, toL2_ofH10Function]
    rfl
  have hj : Real.sqrt ν.1 • b = p.2.1.1 - K P - ν.1 • P := by
    rw [(Residuals.hasResidual_iff hg k hQ ν p b).mp hb]
    unfold K P
    abel
  have hv := ν.2
  have hs := congrArg (fun z => ‖z‖ ^ 2) hj
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hv.le,
    norm_sub_sq_real, real_inner_smul_right, inner_sub_left, hsk, sub_zero, hw,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hs
  rw [twoform_currentEnergy_eq hg k hQ, ENNReal.toReal_ofReal (by positivity)]
  apply mul_left_cancel₀ hv.ne'
  rw [hs, mul_sub, mul_add, mul_inv_cancel_left₀ hv.ne']
  unfold K P
  ring

/-- Equality in the energy bound characterizes the viscous current. -/
theorem energyEquality (loads : loadsResidualsStmt) [NeZero d] (hd : 2 ≤ d)
    (hg : 0 < γ ∧ γ ≤ 1/32) (k : OmegaReg d γ) (M : ℕ+) (ν : PosReal)
    (p : DirichletTrial (triadicCube d M)) :
    (currentEnergy hg k ν p.1.toH1Function p.2).toReal =
      2 * inner ℝ p.2.1.2 (potential p) ↔ HasResidual hg k ν p 0 := by
  obtain ⟨b, hb, hs⟩ := squareIdentity loads hd hg k M ν p
  obtain ⟨_, _, h, _⟩ := loads d hd γ hg k M ⟨1, one_pos⟩ ν
  rw [← sub_eq_zero, hs, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun he => he ▸ hb, fun hzero => (h p).unique hb hzero⟩

open scoped Distributions

local notation "μ" => volume.restrict (Q : Set (Vec d))

private theorem correction (c : Mat d) (hc : matTranspose c = -c)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (p : DirichletTrial Q) :
    ∃ q : DirichletTrial Q, q.1 = p.1 ∧ q.2.1.2 = p.2.1.2 ∧
      ∀ᵐ x ∂μ, q.2.1.1 x = p.2.1.1 x +
        WithLp.toLp 2 (matVecMul c (p.1.toH1Function.grad x)) := by
  let : IsFiniteMeasure (volumeMeasureOn (Q : Set (Vec d))) :=
    isFiniteMeasure_restrict.mpr hQ.volume_lt_top.ne
  let v := p.1.toH1Function
  let F (x : Vec d) : Vec d := fun i => p.2.1.1 x i
  let G (x : Vec d) := matVecMul c (v.grad x)
  have hF : MemVectorL2 (Q : Set (Vec d)) F :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (Lp.memLp p.2.1.1)
  have hG := memVectorL2_matVecMul_const c v.grad_memVectorL2
  have hs : IsSolenoidalOn (Q : Set (Vec d)) G :=
    isSolenoidalOn_matVecMul_of_isPotentialOn_of_transpose_eq_neg Q.isOpen hc ⟨v, rfl⟩
  have hJ : MemLp (fun x => WithLp.toLp 2 (F x + G x)) 2 μ :=
    memHilbertVectorL2_hilbertifyVecField (hF.add hG)
  let A := hJ.toLp _
  refine ⟨⟨p.1, ⟨(A, p.2.1.2), ?_⟩⟩, rfl, rfl, hJ.coeFn_toLp⟩
  intro φ
  let w := H10Function.ofContDiff Q.isOpen φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  have he : (∫ x in (Q : Set (Vec d)), ∑ i, A x i * fderiv ℝ (⇑φ) x (basisVec i)) =
      ∫ x in (Q : Set (Vec d)), vecDot (F x) (w.toH1Function.grad x) +
        vecDot (G x) (w.toH1Function.grad x) := by
    apply integral_congr_ae
    filter_upwards [hJ.coeFn_toLp] with x hx
    change A x = WithLp.toLp 2 (F x + G x) at hx
    rw [hx]
    exact vecDot_add_left _ _ _
  rw [he, integral_add (h10FluxIntegrable_of_memVectorL2 hF w)
    (h10FluxIntegrable_of_memVectorL2 hG w), hs w, add_zero]
  exact p.2.2 φ

private theorem undo (c : Mat d) (p q r : DirichletTrial Q)
    (hq : q.1 = p.1 ∧ q.2.1.2 = p.2.1.2 ∧
      ∀ᵐ x ∂μ, q.2.1.1 x = p.2.1.1 x + WithLp.toLp 2 (matVecMul c (p.1.toH1Function.grad x)))
    (hr : r.1 = q.1 ∧ r.2.1.2 = q.2.1.2 ∧
      ∀ᵐ x ∂μ, r.2.1.1 x = q.2.1.1 x + WithLp.toLp 2 (matVecMul (-c) (q.1.toH1Function.grad x))) :
    r = p := by
  refine Prod.ext (hr.1.trans hq.1) (Subtype.ext (Prod.ext (Lp.ext ?_)
    (hr.2.1.trans hq.2.1)))
  filter_upwards [hq.2.2, hr.2.2] with x hx hy
  have hn (z : Vec d) : matVecMul (-c) z = -matVecMul c z := by
    funext i
    simp [matVecMul, Finset.sum_neg_distrib]
  rw [hy, hx, hq.1, hn, WithLp.toLp_neg, add_neg_cancel_right]

/-- Opposite skew corrections are inverse because the potential is preserved. -/
theorem shiftEquiv (c : Mat d) (hc : matTranspose c = -c)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) :
    ∃ F : DirichletTrial Q ≃ DirichletTrial Q,
      ∀ p, (F p).1 = p.1 ∧ (F p).2.1.2 = p.2.1.2 ∧
        ∀ᵐ x ∂μ, (F p).2.1.1 x = p.2.1.1 x +
          WithLp.toLp 2 (matVecMul c (p.1.toH1Function.grad x)) := by
  have hn : matTranspose (-c) = - -c := by
    change -(matTranspose c) = _
    rw [hc]
  choose F hF using correction c hc hQ
  choose B hB using correction (-c) hn hQ
  refine ⟨⟨F, B, fun p => undo c p _ _ (hF p) (hB _), fun p => ?_⟩, hF⟩
  exact undo (-c) p _ _ (hB p) (by rw [neg_neg]; exact hF _)

/-- Testing the correction against a scalar test differentiates the test
along the corresponding row of the matrix. -/
theorem streamShift : streamShiftStmt := by
  intro d M c hc Q measureQ
  obtain ⟨F, hF⟩ := shiftEquiv (Q := Q) c hc (twoform_triadic_domain M)
  refine ⟨F, hF, ?_⟩
  intro p u hu i ψ
  let G (x : Vec d) : Vec d := fun l => c i l * ψ x
  have hG (l : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x => G x l) ∧
      HasCompactSupport (fun x => G x l) :=
    ⟨contDiff_const.mul ψ.contDiff,
      HasCompactSupport.smul_left (f := fun _ => c i l) ψ.hasCompactSupport⟩
  have hv : ∀ f : ScalarL2 (Q : Set (Vec d)),
      Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (p n).1.toH1Function.toFun x * f x)
        atTop (𝓝 (∫ x in (Q : Set (Vec d)), u x * f x)) := by
    intro f
    refine (hu f).congr fun n => integral_congr_ae ?_
    filter_upwards [(p n).1.toH1Function.coeFn_toScalarL2] with x hx
    rw [← hx]
    rfl
  have h := Current.smooth_limit (U := (Q : Set (Vec d))) Q.isOpen.measurableSet
    (G := G) hG (v := fun n => (p n).1) (u := u) hv
  have hd (l : Fin d) (x : Vec d) :
      fderiv ℝ (fun y => G y l) x = c i l • fderiv ℝ (⇑ψ) x :=
    fderiv_const_mul (ψ.contDiff.differentiable (by simp) x) _
  simp only [hd, smul_apply, smul_eq_mul] at h
  refine h.congr fun n => integral_congr_ae ?_
  filter_upwards [(hF (p n)).2.2] with x hx
  rw [hx]
  change vecDot _ _ = ((p n).2.1.1 x i + matVecMul c ((p n).1.toH1Function.grad x) i - (p n).2.1.1 x i) * ψ x
  rw [add_sub_cancel_left]
  simp only [vecDot, G, matVecMul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

open Filter

/-- Relaxation for a stream specified directly as a matrix field. -/
noncomputable def relaxation (A : Vec d → Mat d)
    (u w : ScalarL2 (Q : Set (Vec d))) : ℝ≥0∞ :=
  let R (p : DirichletTrial Q) (x : Vec d) :=
    p.2.1.1 x - WithLp.toLp 2 (matVecMul (A x) (p.1.toH1Function.grad x))
  sInf {a | ∃ p : ℕ → DirichletTrial Q,
    Tendsto (fun n => eLpNorm (fun x => (p n).1.toH1Function.toFun x - u x) 2 μ)
      atTop (𝓝 0) ∧
    Tendsto (fun n => (p n).2.1.2) atTop (𝓝 w) ∧
    Tendsto (fun n => eLpNorm (R (p n)) 2 μ) atTop (𝓝 0) ∧
    a = liminf (fun n =>
      eLpNorm (fun x => WithLp.toLp 2 ((p n).1.toH1Function.grad x)) 2 μ *
        eLpNorm (R (p n)) 2 μ) atTop}

private theorem transport (A B : Vec d → Mat d) (F : DirichletTrial Q → DirichletTrial Q)
    (hF : ∀ p, (F p).1 = p.1 ∧ (F p).2.1.2 = p.2.1.2 ∧
      (fun x => (F p).2.1.1 x - WithLp.toLp 2 (matVecMul (B x) ((F p).1.toH1Function.grad x)))
        =ᵐ[μ] fun x => p.2.1.1 x - WithLp.toLp 2 (matVecMul (A x) (p.1.toH1Function.grad x)))
    (u w : ScalarL2 (Q : Set (Vec d))) :
    relaxation (Q := Q) B u w ≤ relaxation (Q := Q) A u w := by
  refine le_sInf fun a ha => sInf_le ?_
  obtain ⟨p, hp⟩ := ha
  refine ⟨fun n => F (p n), ?_⟩
  have hr (t : DirichletTrial Q) := eLpNorm_congr_ae (p := 2) (hF t).2.2
  simp only [hr]
  simp only [fun t => (hF t).1, fun t => (hF t).2.1]
  exact hp

/-- A constant skew shift preserves the entire relaxation, including when
the class of approximating sequences is empty. -/
theorem relaxationShift (hg : 0 < γ ∧ γ ≤ 1/32) (k : OmegaReg d γ)
    (c : Mat d) (hc : matTranspose c = -c)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (u w : ScalarL2 (Q : Set (Vec d))) :
    relaxation (Q := Q) (fun x => anchoredStream hg k x + c) u w =
      currentRelaxation (Q := Q) hg k u w := by
  let A := anchoredStream hg k
  let B x := A x + c
  obtain ⟨F, hF⟩ := shiftEquiv c hc hQ
  have he (p : DirichletTrial Q) :
      (fun x => (F p).2.1.1 x - WithLp.toLp 2 (matVecMul (B x) ((F p).1.toH1Function.grad x)))
        =ᵐ[μ] fun x => p.2.1.1 x - WithLp.toLp 2 (matVecMul (A x) (p.1.toH1Function.grad x)) := by
    filter_upwards [(hF p).2.2] with x hx
    unfold B
    rw [hx, (hF p).1, add_matVecMul, WithLp.toLp_add, add_sub_add_right_eq_sub]
  refine le_antisymm (transport A B F (fun p => ⟨(hF p).1, (hF p).2.1, he p⟩) u w)
    (transport B A F.symm ?_ u w)
  intro p
  obtain ⟨t, rfl⟩ := F.surjective p
  rw [F.symm_apply_apply]
  exact ⟨(hF t).1.symm, (hF t).2.1.symm, (he t).symm⟩

end SpontaneousStochasticity.Deductions.Trials
