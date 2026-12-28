module

public import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2
import SpontaneousStochasticity.Current.HolderPairing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Fourier derivatives of Dirichlet zero extensions

The weak integration by parts argument is adapted from
`CurrentOperatorLimit/DirichletSobolev.lean` for use at arbitrary orders. -/

public section

namespace SpontaneousStochasticity.Domain

open CurrentOperatorLimit Homogenization MeasureTheory TemperedDistribution
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal SchwartzMap LineDeriv Topology

private theorem domain_dirichlet_weak_smooth_test {d : ℕ} {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (hbounded : Bornology.IsBounded Q) (u : H10Function Q)
    (i : Fin d) (ψ : Vec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    (∫ x in Q, u.toH1Function.toFun x * fderiv ℝ ψ x (basisVec i)) =
      -(∫ x in Q, u.toH1Function.grad x i * ψ x) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Vec d)).1 hbounded
  let R := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  let χ : ContDiffBump (0 : Vec d) := ⟨R, R + 1, hR, by linarith⟩
  let η : Vec d → ℝ := fun x => χ x * ψ x
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := χ.contDiff.mul hψ
  have hηs : HasCompactSupport η := χ.hasCompactSupport.mul_right
  have he (x : Vec d) (hx : x ∈ Q) : η =ᶠ[𝓝 x] ψ := by
    have hx' : x ∈ Metric.ball 0 χ.rIn := Metric.ball_subset_ball (le_max_left _ _) (hr hx)
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hx'] with y hy
    change χ y = 1 at hy
    simp only [η, hy, one_mul]
  have h := Current.current_pair_weak_derivative hQ u i hη hηs
  have h' := congrArg Neg.neg h.symm
  rw [neg_neg] at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · exact setIntegral_congr_fun hQ fun x hx => by rw [(he x hx).fderiv_eq]
  · congr 1
    exact setIntegral_congr_fun hQ fun x hx => by rw [(he x hx).eq_of_nhds]

/-- The directional derivative of a zero-trace function extended by zero is
the zero extension of its weak gradient component. -/
theorem domain_dirichlet_fourier_derivative {d : ℕ} {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (hbounded : Bornology.IsBounded Q) (u : H10Function Q) (i : Fin d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      g x = Complex.ofReal (Q.indicator (fun y => u.toH1Function.grad y i) (WithLp.ofLp x))) :
    ∂_{EuclideanSpace.basisFun (Fin d) ℝ i}
        (oplimitZeroExtendL2 hQ u.toH1Function.toScalarL2 :
          𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) = g := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let e : Vec d ≃L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  let m := EuclideanSpace.basisFun (Fin d) ℝ i
  have hem : e (basisVec i) = m := by
    rw [show e (basisVec i) = WithLp.toLp 2 (basisVec i) from rfl,
      show m = _ from EuclideanSpace.basisFun_apply (Fin d) ℝ i]
    rfl
  let w := oplimitZeroExtendL2 hQ u.toH1Function.toScalarL2
  have hw : ∀ᵐ x ∂(volume : Measure E),
      w x = Complex.ofReal (Q.indicator u.toH1Function.toFun (WithLp.ofLp x)) := by
    have ha := (ae_eq_restrict_iff_indicator_ae_eq hQ).1 u.toH1Function.coeFn_toScalarL2
    have hh := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp ha
    filter_upwards [oplimitZeroExtendL2_ae hQ u.toH1Function.toScalarL2, hh] with x hx hxe
    exact hx.trans (congrArg Complex.ofReal hxe)
  ext φ
  rw [lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  let D : 𝓢(E, ℂ) := ∂_{m} φ
  change (∫ x : E, (-D) x • w x) = ∫ x : E, φ x • g x
  have hmi : Integrable (fun x : E => (-D) x • w x) :=
    ((-D).memLp 2 volume).integrable_mul (Lp.memLp w)
  have hgi : Integrable (fun x : E => φ x • g x) :=
    (φ.memLp 2 volume).integrable_mul (Lp.memLp g)
  have hpart (L : ℂ →L[ℝ] ℝ) :
      L (∫ x : E, (-D) x • w x) = L (∫ x : E, φ x • g x) := by
    rw [← L.integral_comp_comm hmi, ← L.integral_comp_comm hgi]
    let em := MeasurableEquiv.toLp 2 (Vec d)
    have hpres : MeasurePreserving em volume volume := PiLp.volume_preserving_toLp (Fin d)
    let ψ : Vec d → ℝ := L ∘ (⇑φ ∘ e)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := L.contDiff.comp (φ.smooth'.comp e.contDiff)
    have hψd (x : Vec d) : fderiv ℝ ψ x (basisVec i) = L (D (e x)) := by
      have hh := (L.hasFDerivAt.comp x ((φ.smooth'.differentiable (by simp) (e x)).hasFDerivAt.comp x
        e.hasFDerivAt)).fderiv
      rw [show fderiv ℝ ψ x = _ from hh]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hem]
      rfl
    have hl : (∫ x : E, L ((-D) x • w x)) =
        -(∫ x in Q, u.toH1Function.toFun x * fderiv ℝ ψ x (basisVec i)) := by
      rw [← hpres.integral_comp' (fun x : E => L ((-D) x • w x)), ← integral_neg,
        ← integral_indicator hQ]
      apply integral_congr_ae
      filter_upwards [hpres.quasiMeasurePreserving.ae_eq_comp hw] with x hx
      change w (e x) = Complex.ofReal (Q.indicator u.toH1Function.toFun x) at hx
      change L ((-D) (e x) • w (e x)) = _
      rw [hx, neg_apply, smul_eq_mul, mul_comm, ← Complex.real_smul,
        map_smul, smul_eq_mul, map_neg, ← hψd, mul_neg]
      by_cases h : x ∈ Q <;> simp [h]
    have hr : (∫ x : E, L (φ x • g x)) =
        ∫ x in Q, u.toH1Function.grad x i * ψ x := by
      rw [← hpres.integral_comp' (fun x : E => L (φ x • g x)), ← integral_indicator hQ]
      apply integral_congr_ae
      filter_upwards [hpres.quasiMeasurePreserving.ae_eq_comp hg] with x hx
      change g (e x) = Complex.ofReal (Q.indicator (fun y => u.toH1Function.grad y i) x) at hx
      change L (φ (e x) • g (e x)) = _
      rw [hx, smul_eq_mul, mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul]
      by_cases h : x ∈ Q <;> simp [h, ψ]
    rw [hl, hr, domain_dirichlet_weak_smooth_test hQ hbounded u i ψ hψ, neg_neg]
  exact Complex.ext (hpart Complex.reCLM) (hpart Complex.imCLM)

end SpontaneousStochasticity.Domain
