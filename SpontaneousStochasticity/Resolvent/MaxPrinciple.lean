module

public import SpontaneousStochasticity.Resolvent.Energy
public import Homogenization.Geometry.ConvexDomain
import Homogenization.Sobolev.Truncation.MatchedTrace
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PartDomainZeroTrace
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationCarrier
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Regularity.ScalarWeakMaximumPrinciple

/-!
# Scalar truncation and the weak maximum principle

On the set where a zero-trace solution exceeds a nonnegative level, its positive
part tests the weak equation with the original gradient. Outside that set the
test and its gradient vanish almost everywhere.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

variable {d : ℕ} {Q : Set (Vec d)}

/-- Truncating a zero-trace function above a nonnegative level preserves the
zero trace and gives the indicator-localized weak gradient. -/
theorem killedWeak_truncation (hQ : IsOpenBoundedConvexDomain Q)
    (u : H10Function Q) {M : ℝ} (hM : 0 ≤ M) :
    ∃ w : H10Function Q,
      w.toH1Function.toFun = (fun x => max (u.toH1Function.toFun x - M) 0) ∧
      (∀ᵐ x ∂volume.restrict Q,
        w.toH1Function.grad x =
          {y | M < u.toH1Function.toFun y}.indicator u.toH1Function.grad x) := by
  have hmatch : MemH10 Q (fun x => u.toH1Function.toFun x - (0 : H1Function Q).toFun x) :=
    ⟨u, by simp only [H1Function.zero_toFun, Pi.zero_apply, sub_zero]⟩
  obtain ⟨w, hw⟩ := memH10_max_sub_matched hQ u.toH1Function 0 hmatch M
  have hval : w.toH1Function.toFun = (fun x => max (u.toH1Function.toFun x - M) 0) := by
    simpa only [H1Function.zero_toFun, Pi.zero_apply, zero_sub, max_eq_right (neg_nonpos.mpr hM),
      sub_zero] using hw
  obtain ⟨v, hv, hvg⟩ := exists_h1_max_sub_const hQ u.toH1Function M
  have hsame := h1grad_ae_eq_of_toFun_ae_eq hQ.isOpen
    (u := w.toH1Function) (v := v) (Filter.Eventually.of_forall (congrFun (hval.trans hv.symm)))
  exact ⟨w, hval, hsame.trans hvg⟩

private theorem le_of_weak_nonpos_above [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    {k : CoeffField d} {nu M : ℝ} (hnu : 0 < nu)
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (u : H1Function Q) (g : Vec d → ℝ)
    (hu : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + k x) Q g u)
    (hg : ∀ᵐ x ∂volume.restrict Q, M < u.toFun x → g x ≤ 0)
    (htrace : MemH10 Q (fun x => max (u.toFun x - M) 0)) :
    ∀ᵐ x ∂volume.restrict Q, u.toFun x ≤ M := by
  obtain ⟨w, hw⟩ := htrace
  obtain ⟨v, hv, hvg⟩ := exists_h1_max_sub_const hQ u M
  have hwg := (h1grad_ae_eq_of_toFun_ae_eq hQ.isOpen
    (u := w.toH1Function) (v := v)
    (Filter.Eventually.of_forall (congrFun (hw.trans hv.symm)))).trans hvg
  have htest := hu.2 w
  have hp :
      (∫ x in Q, vecDot (matVecMul (nu • (1 : Mat d) + k x) (w.toH1Function.grad x))
          (w.toH1Function.grad x)) =
      ∫ x in Q, vecDot (matVecMul (nu • (1 : Mat d) + k x) (u.grad x))
        (w.toH1Function.grad x) := by
    apply integral_congr_ae
    filter_upwards [hwg] with x hx
    by_cases h : M < u.toFun x
    · simp only [hx, Set.indicator_of_mem (show x ∈ {y | M < u.toFun y} from h)]
    · simp only [hx, Set.indicator_of_notMem (show x ∉ {y | M < u.toFun y} from h),
        vecDot_zero_right]
  have hrhs : (∫ x in Q, g x * w.toH1Function.toFun x) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hg] with x hx
    change g x * w.toH1Function.toFun x ≤ 0
    rw [congrFun hw x]
    by_cases h : M < u.toFun x
    · exact mul_nonpos_of_nonpos_of_nonneg (hx h) (le_max_right _ _)
    · simp only [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero, le_refl]
  rw [← htest, ← hp, killedWeak_gradient_energy hk] at hrhs
  have hgn : ‖w.toH1Function.gradToHilbertVectorL2‖ = 0 := by
    have hsq := nonpos_of_mul_nonpos_right hrhs hnu
    exact (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  obtain ⟨C, -, hC⟩ := ZeroTraceSobolev.exists_poincare_constant hQ
  have hvalue := hC (ZeroTraceSobolev.ofH10Function w)
  rw [ZeroTraceSobolev.toL2_ofH10Function, ZeroTraceSobolev.gradient_ofH10Function,
    hgn, mul_zero] at hvalue
  have hz : w.toH1Function.toScalarL2 = 0 :=
    norm_eq_zero.mp (le_antisymm hvalue (norm_nonneg _))
  filter_upwards [w.toH1Function.coeFn_toScalarL2, Lp.coeFn_zero ℝ 2 (volume.restrict Q)]
    with x hx hx0
  rw [hz, hx0, congrFun hw x] at hx
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx.symm)

/-- The discounted upper maximum bound for any scalar weak solution. -/
theorem killedWeak_le_of_load_le [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    {k : CoeffField d} {nu lam M : ℝ} (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (u : H10Function Q) {f : Vec d → ℝ}
    (hu : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + k x) Q
      (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function)
    (hM : 0 ≤ M) (hf : ∀ᵐ x ∂volume.restrict Q, f x ≤ lam * M) :
    ∀ᵐ x ∂volume.restrict Q, u.toH1Function.toFun x ≤ M := by
  obtain ⟨w, hw, -⟩ := killedWeak_truncation hQ u hM
  apply le_of_weak_nonpos_above hQ hnu hk u.toH1Function _ hu _ ⟨w, hw⟩
  filter_upwards [hf] with x hx h
  exact sub_nonpos.mpr (hx.trans (mul_le_mul_of_nonneg_left h.le hlam))

private theorem neg_shifted_weak {a : CoeffField d} {f : Vec d → ℝ} {lam : ℝ}
    {u : H10Function Q}
    (hu : IsScalarForcedWeakSolution a Q (fun x => f x - lam * u.toH1Function.toFun x)
      u.toH1Function) :
    IsScalarForcedWeakSolution a Q (fun x => -f x - lam * (-u).toH1Function.toFun x)
      (-u).toH1Function := by
  have h : (fun x => -f x - lam * (-u).toH1Function.toFun x) =
      fun x => -(f x - lam * u.toH1Function.toFun x) := by
    funext x
    change -f x - lam * (-u.toH1Function).toFun x = _
    rw [H1Function.neg_toFun]
    ring
  rw [h]
  exact hu.neg

/-- Positivity of every scalar weak solution with nonnegative load, including
at zero discount. -/
theorem killedWeak_nonneg [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    {k : CoeffField d} {nu lam : ℝ} (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (u : H10Function Q) {f : Vec d → ℝ}
    (hu : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + k x) Q
      (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function)
    (hf : ∀ᵐ x ∂volume.restrict Q, 0 ≤ f x) :
    ∀ᵐ x ∂volume.restrict Q, 0 ≤ u.toH1Function.toFun x := by
  have h := killedWeak_le_of_load_le hQ hnu hlam hk (-u) (neg_shifted_weak hu)
    (M := 0) le_rfl (hf.mono fun x hx => by rw [mul_zero]; exact neg_nonpos.mpr hx)
  filter_upwards [h] with x hx
  change (-u.toH1Function).toFun x ≤ 0 at hx
  rw [H1Function.neg_toFun] at hx
  exact neg_nonpos.mp hx

/-- The two-sided scalar maximum bound for positive discount. -/
theorem killedWeak_abs_le [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    {k : CoeffField d} {nu lam F : ℝ} (hnu : 0 < nu) (hlam : 0 < lam)
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (u : H10Function Q) {f : Vec d → ℝ}
    (hu : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + k x) Q
      (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function)
    (hF : 0 ≤ F) (hf : ∀ᵐ x ∂volume.restrict Q, |f x| ≤ F) :
    ∀ᵐ x ∂volume.restrict Q, |u.toH1Function.toFun x| ≤ lam⁻¹ * F := by
  have hM : 0 ≤ lam⁻¹ * F := mul_nonneg (inv_nonneg.mpr hlam.le) hF
  have hscale : lam * (lam⁻¹ * F) = F := by rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  have hpos := killedWeak_le_of_load_le hQ hnu hlam.le hk u hu hM
    (hf.mono fun x hx => hscale.symm ▸ (le_abs_self (f x)).trans hx)
  have hneg := killedWeak_le_of_load_le hQ hnu hlam.le hk (-u) (neg_shifted_weak hu) hM
    (hf.mono fun x hx => hscale.symm ▸ (neg_le_abs (f x)).trans hx)
  filter_upwards [hpos, hneg] with x hp hn
  change (-u.toH1Function).toFun x ≤ lam⁻¹ * F at hn
  rw [H1Function.neg_toFun] at hn
  exact abs_le.mpr ⟨neg_le.mp hn, hp⟩

/-- The maximum bound in terms of essential supremum norms. -/
theorem killedWeak_linf_norm [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    {k : CoeffField d} {nu lam : ℝ} (hnu : 0 < nu) (hlam : 0 < lam)
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (u : H10Function Q) {f : Vec d → ℝ}
    (hu : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + k x) Q
      (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function)
    (hf : MemLp f ∞ (volume.restrict Q)) :
    MemLp u.toH1Function.toFun ∞ (volume.restrict Q) ∧
      (eLpNorm u.toH1Function.toFun ∞ (volume.restrict Q)).toReal ≤
        lam⁻¹ * (eLpNorm f ∞ (volume.restrict Q)).toReal := by
  let F := (eLpNorm f ∞ (volume.restrict Q)).toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hbound : ∀ᵐ x ∂volume.restrict Q, |f x| ≤ F := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict Q)] with x hx
    rw [← Real.norm_eq_abs, ← toReal_enorm]
    exact ENNReal.toReal_mono hf.eLpNorm_ne_top (by rwa [eLpNorm_exponent_top hf.aestronglyMeasurable])
  have h := killedWeak_abs_le hQ hnu hlam hk u hu hF hbound
  have hnorm : ∀ᵐ x ∂volume.restrict Q, ‖u.toH1Function.toFun x‖ ≤ lam⁻¹ * F := by
    simpa only [Real.norm_eq_abs] using h
  have hmem := memLp_top_of_bound u.toH1Function.memL2.aestronglyMeasurable _ hnorm
  refine ⟨hmem, ?_⟩
  have he := eLpNormEssSup_le_of_ae_bound hnorm
  rw [eLpNorm_exponent_top hmem.aestronglyMeasurable]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rwa [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hlam.le) hF)] at hreal

private theorem exists_ambient_positive_difference [NeZero d] {V : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) (hV : IsOpen V) (hVQ : V ⊆ Q)
    (u : H1Function Q) (v : H10Function V)
    (hu : ∀ᵐ x ∂volume.restrict Q, 0 ≤ u.toFun x) :
    ∃ W : H10Function Q,
      W.toH1Function.toFun = fun x => max (h10ZeroExtension v x - u.toFun x) 0 := by
  let vExt := h10ExtendToSuperset v hV.measurableSet hVQ
  let y := vExt.toH1Function - u
  let z := -u
  have hmatch : MemH10 Q (fun x => y.toFun x - z.toFun x) := by
    refine ⟨vExt, ?_⟩
    funext x
    simp only [y, z, H1Function.sub_toFun, H1Function.neg_toFun]
    ring
  obtain ⟨W, hW⟩ := memH10_max_sub_matched hQ y z hmatch 0
  obtain ⟨Y, hY, -⟩ := exists_h1_max_sub_const hQ y 0
  have hae : Y.toFun =ᵐ[volume.restrict Q] W.toH1Function.toFun := by
    filter_upwards [hu] with x hx
    rw [hY, hW]
    simp only [sub_zero, z, H1Function.neg_toFun, max_eq_right (neg_nonpos.mpr hx)]
  obtain ⟨P, hP⟩ := memH10_of_ae_eq_h10 hQ Y W hae
  refine ⟨P, ?_⟩
  rw [hP, hY]
  simp only [y, H1Function.sub_toFun, vExt, h10ExtendToSuperset_toFun, sub_zero]

/-- The positive difference with a nonnegative function on the ambient domain
is an admissible zero-trace test on the smaller cube. -/
theorem killedWeak_restricted_test [NeZero d] {V : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) (hV : IsOpenBoundedConvexDomain V)
    (hVne : V.Nonempty) (hVQ : V ⊆ Q)
    (u : H1Function Q) (v : H10Function V)
    (hu : ∀ᵐ x ∂volume.restrict Q, 0 ≤ u.toFun x) :
    MemH10 V (fun x => max (v.toH1Function.toFun x - u.toFun x) 0) := by
  obtain ⟨W, hW⟩ := exists_ambient_positive_difference hQ hV.isOpen hVQ u v hu
  let Z := ZeroTraceSobolev.ofH10Function W
  have hz : ∀ᵐ x ∂volume.restrict Q, x ∉ V → ZeroTraceSobolev.toL2 Z x = 0 := by
    filter_upwards [W.toH1Function.coeFn_toScalarL2, hu] with x hx hux hxV
    change W.toH1Function.toScalarL2 x = 0
    rw [hx, congrFun hW x, h10ZeroExtension_of_not_mem v hxV, zero_sub,
      max_eq_right (neg_nonpos.mpr hux)]
  obtain ⟨p, hp⟩ := exists_eq_extendByZeroToPartSuperset_of_ae_zero hV hVne hQ hVQ Z hz
  obtain ⟨P, hP, -⟩ := ZeroTraceSobolev.exists_h10Function hV p
  have hcoe := ZeroTraceSobolev.extendByZeroToPartSuperset_toL2 hV hQ.isOpen hVQ p
  rw [hp, ← hP] at hcoe
  have hae : W.toH1Function.toFun =ᵐ[volume.restrict V] P.toH1Function.toFun := by
    have hWcoe := ae_restrict_of_ae_restrict_of_subset hVQ W.toH1Function.coeFn_toScalarL2
    have hcoe' := ae_restrict_of_ae_restrict_of_subset hVQ hcoe
    filter_upwards [hcoe', hWcoe, P.toH1Function.coeFn_toScalarL2,
      ae_restrict_mem hV.isOpen.measurableSet] with x hx hxW hxP hxV
    change W.toH1Function.toScalarL2 x = V.indicator (fun y => P.toH1Function.toScalarL2 y) x at hx
    rw [Set.indicator_of_mem hxV, hxW, hxP] at hx
    exact hx
  let Y := v.toH1Function - u.restrict hV.isOpen hVQ
  obtain ⟨Ypos, hYpos, -⟩ := exists_h1_max_sub_const hV Y 0
  have hval : Ypos.toFun = (fun x => max (v.toH1Function.toFun x - u.toFun x) 0) := by
    simp only [hYpos, sub_zero, Y, H1Function.sub_toFun]
    rfl
  have hnew : Ypos.toFun =ᵐ[volume.restrict V] P.toH1Function.toFun := by
    filter_upwards [hae, ae_restrict_mem hV.isOpen.measurableSet] with x hx hxV
    rw [congrFun hval x]
    rwa [congrFun hW x, h10ZeroExtension_of_mem v hxV] at hx
  rw [← hval]
  exact memH10_of_ae_eq_h10 hV Ypos P hnew

/-- Domain comparison for two scalar weak solutions with the same nonnegative
load, restricted from the larger domain to the smaller one. -/
theorem killedWeak_domain_mono [NeZero d] {V : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) (hV : IsOpenBoundedConvexDomain V)
    (hVne : V.Nonempty) (hVQ : V ⊆ Q)
    {k : CoeffField d} {nu lam Lam : ℝ} (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (hEll : IsEllipticFieldOn nu Lam V (fun x => nu • (1 : Mat d) + k x))
    (u : H10Function Q) (v : H10Function V) {f : Vec d → ℝ}
    (hu : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + k x) Q
      (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function)
    (hv : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + k x) V
      (fun x => f x - lam * v.toH1Function.toFun x) v.toH1Function)
    (hf : ∀ᵐ x ∂volume.restrict Q, 0 ≤ f x) :
    ∀ᵐ x ∂volume.restrict V, 0 ≤ v.toH1Function.toFun x ∧
      v.toH1Function.toFun x ≤ u.toH1Function.toFun x := by
  have hkV := ae_restrict_of_ae_restrict_of_subset hVQ hk
  have hpos := killedWeak_nonneg hQ hnu hlam hk u hu hf
  have hposV := killedWeak_nonneg hV hnu hlam hkV v hv (ae_restrict_of_ae_restrict_of_subset hVQ hf)
  let Y := v.toH1Function - u.toH1Function.restrict hV.isOpen hVQ
  have hYval (x : Vec d) : Y.toFun x = v.toH1Function.toFun x - u.toH1Function.toFun x := by
    change (v.toH1Function - u.toH1Function.restrict hV.isOpen hVQ).toFun x = _
    rw [H1Function.sub_toFun]
    rfl
  have hY := hv.sub hEll (hu.restrictSubset hV.isOpen hVQ)
  have hg : ∀ᵐ x ∂volume.restrict V, 0 < Y.toFun x →
      (f x - lam * v.toH1Function.toFun x) - (f x - lam * u.toH1Function.toFun x) ≤ 0 := by
    exact Filter.Eventually.of_forall fun x hx => by
      have h := mul_nonneg hlam hx.le
      rw [hYval] at h
      linarith only [h]
  have htrace : MemH10 V (fun x => max (Y.toFun x - 0) 0) := by
    simp only [sub_zero, Y, H1Function.sub_toFun]
    exact killedWeak_restricted_test hQ hV hVne hVQ u.toH1Function v hpos
  have hle := le_of_weak_nonpos_above hV hnu hkV Y _ hY hg htrace
  filter_upwards [hposV, hle] with x hx h
  rw [hYval] at h
  exact ⟨hx, sub_nonpos.mp h⟩

end SpontaneousStochasticity.Resolvent
