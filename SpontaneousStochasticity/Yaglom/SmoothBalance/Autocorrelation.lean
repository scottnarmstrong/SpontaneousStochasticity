module

public import SpontaneousStochasticity.Yaglom.SmoothBalance.Radial
import SpontaneousStochasticity.Yaglom.SmoothBalance.DivergenceTest
import SpontaneousStochasticity.Yaglom.SmoothBalance.SmoothDictionary
import SpontaneousStochasticity.Yaglom.SmoothScalar.Multiplier
import SpontaneousStochasticity.Yaglom.Translation.Fourier
import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Yaglom.Translation.L2
import SpontaneousStochasticity.Yaglom.Translation.Derivative
import SpontaneousStochasticity.Yaglom.Translation.Density
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Integral

/-! The autocorrelation Laplacian as the weak divergence of the squared-increment gradient. -/

public section

namespace SpontaneousStochasticity.Yaglom

open Filter Homogenization MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

theorem balance_translate_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u v : Lp F 2 (volume.restrict (Set.univ : Set (Vec d)))) (y : EVec d) :
    inner ℝ u (balanceTranslate y v) = inner ℝ (balanceTranslate (-y) u) v := by
  rw [L2.inner_def, L2.inner_def, setIntegral_univ, setIntegral_univ]
  calc
    _ = ∫ x, inner ℝ (u x) (v (x + WithLp.ofLp y)) :=
      integral_congr_ae ((balance_translate_ae v y).mono fun x hx => congrArg (inner ℝ (u x)) hx)
    _ = ∫ x, inner ℝ (u (x + WithLp.ofLp (-y))) (v x) := by
      conv_rhs => rw [← integral_add_right_eq_self _ (WithLp.ofLp y)]
      congr 1
      funext x
      change inner ℝ (u x) (v (x + WithLp.ofLp y)) =
        inner ℝ (u (x + WithLp.ofLp y + (-WithLp.ofLp y))) (v (x + WithLp.ofLp y))
      rw [add_neg_cancel_right]
    _ = _ := integral_congr_ae
      ((balance_translate_ae u (-y)).mono fun x hx => congrArg (fun z => inner ℝ z (v x)) hx.symm)

theorem balance_direction_translate (z y : EVec d)
    (v : Lp (EVec d) 2 (volume.restrict (Set.univ : Set (Vec d)))) :
    balanceDirection z (balanceTranslate y v) = balanceTranslate y (balanceDirection z v) := by
  apply Lp.ext
  have hm := measurePreserving_add_right (volume : Measure (Vec d)) (WithLp.ofLp y)
  have he : (⇑(balanceDirection z (balanceTranslate y v))) =ᵐ[volume]
      (⇑(balanceTranslate y (balanceDirection z v))) := by
    filter_upwards [balance_direction_ae z (balanceTranslate y v), balance_translate_ae v y,
      balance_translate_ae (balanceDirection z v) y,
      hm.quasiMeasurePreserving.ae_eq_comp (balance_direction_ae z v)] with x he hv ht hd
    rw [he, hv, ht]
    exact hd.symm
  simpa only [Measure.restrict_univ, Filter.EventuallyEq] using he

/-- The gradient of the squared-increment profile, represented by the adjoint of the translation derivative. -/
@[expose] def balanceProfileGradient (w : H1Pair d) (y : EVec d) : EVec d :=
  WithLp.toLp 2 (fun i => -2 * inner ℝ (balanceTranslate (-y) w.1)
    (balanceDirection (WithLp.toLp 2 (basisVec i)) (balanceGrad w.2)))

/-- The autocorrelation of the gradient, with the factor from differentiating the squared increment. -/
@[expose] def balanceProfileLaplacian (w : H1Pair d) (y : EVec d) : ℝ :=
  2 * inner ℝ (balanceGrad w.2) (balanceTranslate y (balanceGrad w.2))

private theorem balance_coord_direction (v : EVec d) (i : Fin d) :
    inner ℝ (WithLp.toLp 2 (basisVec i) : EVec d) v = v i := by
  rw [smoothScalar_inner_eq_vecDot]
  simp [vecDot, basisVec, Pi.single_apply, Finset.sum_ite_eq']

private theorem sum_direction_inner
    (u v : Lp (EVec d) 2 (volume.restrict (Set.univ : Set (Vec d)))) :
    (∑ i : Fin d, inner ℝ (balanceDirection (WithLp.toLp 2 (basisVec i)) u)
      (balanceDirection (WithLp.toLp 2 (basisVec i)) v)) = inner ℝ u v := by
  have hi (i : Fin d) : Integrable (fun x => u x i * v x i) ∧
      inner ℝ (balanceDirection (WithLp.toLp 2 (basisVec i)) u)
        (balanceDirection (WithLp.toLp 2 (basisVec i)) v) = ∫ x, u x i * v x i :=
    balance_inner_ae ((balance_direction_ae _ u).mono fun x hx => hx.trans (balance_coord_direction _ _))
      ((balance_direction_ae _ v).mono fun x hx => hx.trans (balance_coord_direction _ _))
  simp only [fun i => (hi i).2]
  rw [← integral_finsetSum _ (fun i _ => (hi i).1), L2.inner_def, setIntegral_univ]
  congr 1
  funext x
  rw [smoothScalar_inner_eq_vecDot]
  rfl

theorem balance_profileGradient_continuous (w : H1Pair d) : Continuous (balanceProfileGradient w) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have ht : Continuous (fun y : EVec d => balanceTranslate (-y) w.1) :=
    (translateL2_continuous_norm w.1).1.comp continuous_neg
  exact continuous_const.mul (ht.inner continuous_const)

theorem balance_profileLaplacian_continuous (w : H1Pair d) : Continuous (balanceProfileLaplacian w) :=
  continuous_const.mul (continuous_const.inner (continuous_translateWholeLp (balanceGrad w.2)))

private theorem profile_partial (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x)))
    (i : Fin d) (y : EVec d) :
    HasDerivAt (fun t : ℝ => balanceProfileGradient w (y + t • (WithLp.toLp 2 (basisVec i) : EVec d)) i)
      (2 * inner ℝ
        (balanceDirection (WithLp.toLp 2 (basisVec i)) (balanceTranslate (-y) (balanceGrad w.2)))
        (balanceDirection (WithLp.toLp 2 (basisVec i)) (balanceGrad w.2))) 0 := by
  let b : EVec d := WithLp.toLp 2 (basisVec i)
  obtain ⟨D, hD, hDir⟩ := balance_translate_hasFDerivAt w hw
  have hline : HasDerivAt (fun t : ℝ => -(y + t • b)) (-b) 0 := by
    have h : HasDerivAt (fun t : ℝ => y + t • b) b 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add y
    exact h.neg
  have hn := (hD (-(y + (0 : ℝ) • b))).comp_hasDerivAt 0 hline
  have ht : HasDerivAt (fun t : ℝ => balanceTranslate (-(y + t • b)) w.1) (-(D (-y) b)) 0 := by
    simpa only [zero_smul, add_zero, map_neg, Function.comp_def] using hn
  have h := (HasDerivAt.inner ℝ ht
    (hasDerivAt_const (0 : ℝ) (balanceDirection b (balanceGrad w.2)))).const_mul (-2)
  change HasDerivAt (fun t : ℝ => -2 * inner ℝ (balanceTranslate (-(y + t • b)) w.1)
      (balanceDirection b (balanceGrad w.2))) _ _
  have he : -2 * (inner ℝ (balanceTranslate (-(y + (0 : ℝ) • b)) w.1) 0 +
      inner ℝ (-(D (-y) b)) (balanceDirection b (balanceGrad w.2))) =
      2 * inner ℝ (balanceDirection b (balanceTranslate (-y) (balanceGrad w.2)))
        (balanceDirection b (balanceGrad w.2)) := by
    rw [inner_zero_right, zero_add, inner_neg_left, hDir]
    ring
  rw [← he]
  exact h

/-- The normalized ball identity can consume this continuous weak divergence. -/
theorem balance_profile_weakDivergence (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x)))
    (ψ : EVec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    (∫ y, balanceProfileLaplacian w y * ψ y) =
      -(∫ y, fderiv ℝ ψ y (balanceProfileGradient w y)) := by
  let b (i : Fin d) : EVec d := WithLp.toLp 2 (basisVec i)
  let F (i : Fin d) (y : EVec d) := balanceProfileGradient w y i
  let G (i : Fin d) (y : EVec d) :=
    2 * inner ℝ (balanceDirection (b i) (balanceTranslate (-y) (balanceGrad w.2)))
      (balanceDirection (b i) (balanceGrad w.2))
  have hF (i : Fin d) : Continuous (F i) :=
    (PiLp.continuous_apply 2 _ i).comp (balance_profileGradient_continuous w)
  have hG (i : Fin d) : Continuous (G i) := by
    have hg : Continuous (fun y : EVec d => balanceTranslate (-y) (balanceGrad w.2)) :=
      (continuous_translateWholeLp (balanceGrad w.2)).comp continuous_neg
    have hd : Continuous (fun y : EVec d => balanceDirection (b i)
        (balanceTranslate (-y) (balanceGrad w.2))) :=
      ((innerSL ℝ (b i)).compLpL 2 _).continuous.comp hg
    exact continuous_const.mul (hd.inner continuous_const)
  have hsum (y : EVec d) : (∑ i, G i y) = balanceProfileLaplacian w y := by
    simp only [G, b, ← Finset.mul_sum, sum_direction_inner, balanceProfileLaplacian]
    rw [balance_translate_inner (balanceGrad w.2) (balanceGrad w.2) y]
  have hsumF (y : EVec d) : (∑ i, F i y • b i) = balanceProfileGradient w y :=
    balance_euclidean_basis_sum _
  simpa only [hsum, hsumF] using
    balance_sum_integration_by_parts (μ := volume) b F G hF hG (profile_partial w hw) hψ hc

end

end SpontaneousStochasticity.Yaglom
