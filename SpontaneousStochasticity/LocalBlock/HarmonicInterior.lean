module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderInteriorHess
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative
import Mathlib.Analysis.Calculus.MeanValue

/-! # Interior bounds for the harmonic replacement in a local block cell -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Metric InnerProductSpace
open Homogenization Set
open Algsuperdiff.Section4.Support (IsWeaklyHarmonicOn)
open Homogenization.Book.Ch01 (meanSquareDeviationOn)
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder

private theorem localBlock_ball_average_le_sq {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : Continuous u)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {c M : ℝ} (hM : 0 ≤ M) (hbound : ∀ y ∈ ball x r, |u y - c| ≤ M) :
    Real.sqrt (meanSquareDeviationOn (euclideanBall (toEuc.symm x) r) (u ∘ toEuc) c) ≤ M := by
  rw [meanSquareDeviationOn_euclideanBall_eq u x hr c]
  apply (Real.sqrt_le_iff).2
  refine ⟨hM, ?_⟩
  have hInt : IntegrableOn (fun y => (u y - c) ^ 2) (ball x r) volume :=
    (((hu.sub continuous_const).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hle : (∫ y in ball x r, (u y - c) ^ 2 ∂volume) ≤
      (∫ _ in ball x r, M ^ 2 ∂volume) := by
    refine setIntegral_mono_on hInt (integrableOn_const measure_ball_lt_top.ne)
      measurableSet_ball fun y hy => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound y hy) _
  rw [setIntegral_const, smul_eq_mul, measureReal_def] at hle
  have hv : 0 < (volume (ball x r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  calc
    _ ≤ (volume (ball x r)).toReal⁻¹ * ((volume (ball x r)).toReal * M ^ 2) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hv.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]

/-- Interior estimates for harmonic functions.
A bounded oscillation on a ball of radius `R` controls the slope at the
center and the Hessian on the ball of radius `R / 4`. -/
theorem localBlock_harmonicInterior (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
        (c M R : ℝ), ContDiff ℝ 2 u → 0 ≤ M → 0 < R →
        HarmonicOnNhd u (ball x R) → (∀ y ∈ ball x R, |u y - c| ≤ M) →
        ‖fderiv ℝ u x‖ ≤ C * M / R ∧
          ∀ y ∈ ball x (R / 4), ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ C * M / R ^ 2 := by
  obtain ⟨A, hA, hess⟩ := interiorSecondDerivEstimateL2_ball d
  refine ⟨16 + 4 * A, by linarith only [hA], ?_⟩
  intro u x c M R hu hM hR hharm hosc
  let S := ball x (R / 4)
  have hhalf : 0 < R / 2 := by linarith only [hR]
  have hsub : ball x (R / 2) ⊆ ball x R := ball_subset_ball (by linarith only [hR])
  have hav := localBlock_ball_average_le_sq u hu.continuous x hhalf
    hM (fun y hy => hosc y (hsub hy))
  let B := 4 * A * M / R ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ S) :
      ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ B := by
    have hy' : y ∈ ball x ((R / 2) / 2) := by
      rw [show R / 2 / 2 = R / 4 by ring]
      exact hy
    calc
      _ ≤ A * (R / 2)⁻¹ * (R / 2)⁻¹ *
          Real.sqrt (meanSquareDeviationOn (euclideanBall (toEuc.symm x) (R / 2))
            (u ∘ toEuc) c) :=
        hess u x (R := R) c hhalf (by linarith only [hR]) hharm y hy'
      _ ≤ A * (R / 2)⁻¹ * (R / 2)⁻¹ * M :=
        mul_le_mul_of_nonneg_left hav (by positivity)
      _ = B := by dsimp [B]; field_simp; ring
  have hx : x ∈ S := mem_ball_self (by linarith only [hR])
  have hfd : Differentiable ℝ (fderiv ℝ u) := by
    exact (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hconv : Convex ℝ S := convex_ball x _
  refine ⟨?_, fun y hy => (hD y hy).trans ?_⟩
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    let y := x + (R / 8) • v
    have hyx : y - x = (R / 8) • v := add_sub_cancel_left x _
    have hyn : ‖y - x‖ = R / 8 := by
      rw [hyx, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hy : y ∈ S := by
      change dist y x < R / 4
      rw [dist_eq_norm, hyn]
      linarith only [hR]
    have hdiff (w : EuclideanSpace ℝ (Fin d)) (hw : w ∈ S) :
        ‖fderiv ℝ u w - fderiv ℝ u x‖ ≤ B * (R / 4) := by
      have hw' : ‖w - x‖ ≤ R / 4 := by
        rw [← dist_eq_norm]
        exact (mem_ball.mp hw).le
      exact (hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun w _ => hfd w) hD hx hw).trans (mul_le_mul_of_nonneg_left hw' hB)
    have hrem := hconv.norm_image_sub_le_of_norm_fderiv_le'
      (fun w _ => hu.differentiable (by norm_num) w) hdiff hx hy
    have hosc' : ‖u y - u x‖ ≤ 2 * M := by
      rw [show u y - u x = (u y - c) - (u x - c) by ring]
      have hinc : S ⊆ ball x R := ball_subset_ball (by linarith only [hR])
      exact (norm_sub_le _ _).trans (by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        linarith only [hosc y (hinc hy), hosc x (hinc hx)])
    have hob :
        ‖fderiv ℝ u x (y - x)‖ ≤ 2 * M + B * (R / 4) * (R / 8) := by
      calc
        _ = ‖(u y - u x) - (u y - u x - fderiv ℝ u x (y - x))‖ := by ring_nf
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hosc' (hrem.trans_eq (by rw [hyn])))
    rw [hyx, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hob
    have hscaled : (2 * M + B * (R / 4) * (R / 8)) / (R / 8) ≤ (16 + 4 * A) * M / R := by
      rw [div_le_iff₀ (by positivity)]
      dsimp [B]
      field_simp
      nlinarith only [mul_nonneg hA hM]
    exact ((le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hob)).trans hscaled
  · dsimp [B]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only : 4 * A ≤ 16 + 4 * A) hM) (sq_nonneg _)

private theorem localBlock_continuous_bound_of_ae {d : ℕ} {S : Set (Vec d)}
    (hS : IsOpen S) {v : Vec d → ℝ} (hv : Continuous v) {M c : ℝ}
    (h : ∀ᵐ y ∂volume.restrict S, |v y - c| ≤ M) :
    ∀ x ∈ S, |v x - c| ≤ M := by
  intro x hx
  by_contra! hbad
  let T := S ∩ {y | M < |v y - c|}
  have hT : IsOpen T := hS.inter (isOpen_lt continuous_const (hv.sub continuous_const).abs)
  have he : T ⊆ S := inter_subset_left
  have hn : volume T = 0 := by
    have hr : volume.restrict S T = 0 :=
      measure_mono_null (fun _ hy => not_le.mpr hy.2) (ae_iff.mp h)
    rwa [Measure.restrict_apply hT.measurableSet, inter_eq_left.mpr he] at hr
  exact (hT.measure_pos volume ⟨x, hx, hbad⟩).ne' hn

private theorem localBlock_toEuc_ball_subset {d : ℕ} {z y : Vec d} {R : ℝ}
    (hR : 0 < R) (hy : y ∈ openCube z (R / 3)) :
    ball (toEuc y) (R / 6) ⊆ (toEuc : Vec d → EuclideanSpace ℝ (Fin d)) '' openCube z (2 * R / 3) := by
  intro w hw
  refine ⟨toEuc.symm w, ?_, toEuc.apply_symm_apply w⟩
  rw [Classical.openCube_eq_supBall z (by positivity)] at hy ⊢
  have hw' : ‖toEuc.symm w - y‖ ≤ dist w (toEuc y) := by
    rw [dist_eq_norm]
    have h := norm_le_norm_toEuc (toEuc.symm w - y)
    rwa [map_sub, ContinuousLinearEquiv.apply_symm_apply] at h
  have ht := dist_triangle (toEuc.symm w) y z
  rw [mem_ball, dist_eq_norm] at hy ⊢
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at ht
  have hd := mem_ball.mp hw
  linarith only [hw', ht, hy, hd]

/-- A weakly harmonic function with a bounded oscillation has a smooth
representative on a buffered cube. Its slope at the center and its Hessian on
the inner third have dimension-only estimates. The derivatives use Euclidean
coordinates, so the first operator norm is the length of the slope. -/
theorem localBlock_weakHarmonicInterior (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (R c M : ℝ), 0 < R → 0 ≤ M →
      ∀ u : H1Function (openCube z R), IsWeaklyHarmonicOn (openCube z R) u →
      (∀ᵐ y ∂volume.restrict (openCube z R), |u y - c| ≤ M) →
      ∃ v : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
        v =ᵐ[volume.restrict (openCube z (2 * R / 3))] u.toFun ∧
        let vE := v ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d)
        ‖fderiv ℝ vE (toEuc z)‖ ≤ C * M / R ∧
          ∀ y ∈ openCube z (R / 3), ‖fderiv ℝ (fderiv ℝ vE) (toEuc y)‖ ≤ C * M / R ^ 2 := by
  obtain ⟨C, hC, hest⟩ := localBlock_harmonicInterior d
  refine ⟨36 * C, by positivity, ?_⟩
  intro z R c M hR hM u hu huM
  let W := openCube z (2 * R / 3)
  have hQ : openCube z R = ball z (R / 2) := Classical.openCube_eq_supBall z hR
  have hW : W = ball z (2 * R / 3 / 2) := Classical.openCube_eq_supBall z (by positivity)
  have hWo : IsOpen W := hW ▸ isOpen_ball
  have hsub : W ⊆ openCube z R := by
    rw [hW, hQ]
    exact ball_subset_ball (by linarith only [hR])
  have hbuffer : W ⊆ innerRegion (openCube z R) (R / 12) := by
    intro x hx y hy
    rw [hW, mem_ball] at hx
    rw [mem_closedBall] at hy
    rw [hQ, mem_ball]
    linarith only [dist_triangle y x z, hx, hy, hR]
  obtain ⟨v, hv, hharm, heq⟩ := exists_harmonicRepresentative_on (hQ ▸ isOpen_ball)
    hu (by positivity : 0 < R / 12) hWo.measurableSet hbuffer
  have hM' : ∀ᵐ x ∂volume.restrict W, |v x - c| ≤ M := by
    filter_upwards [heq, ae_mono (Measure.restrict_mono hsub le_rfl) huM] with x hx hxM
    rwa [hx]
  have hb := localBlock_continuous_bound_of_ae hWo hv.continuous hM'
  let vE := v ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d)
  have hvE : ContDiff ℝ 2 vE := (hv.of_le (by simp)).comp
    toEuc.symm.contDiff
  have hlocal (y : Vec d) (hy : y ∈ openCube z (R / 3)) :=
    hest vE (toEuc y) c M (R / 6) hvE hM (by positivity)
      (hharm.mono (localBlock_toEuc_ball_subset hR hy))
      (fun w hw => by
        obtain ⟨q, hq, rfl⟩ := localBlock_toEuc_ball_subset hR hy hw
        simpa only [vE, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hb q hq)
  have hz : z ∈ openCube z (R / 3) := by
    rw [Classical.openCube_eq_supBall z (by positivity)]
    exact mem_ball_self (by positivity)
  refine ⟨v, hv, heq, ?_, ?_⟩
  · exact (hlocal z hz).1.trans (by
      field_simp
      linarith only [hM])
  · intro y hy
    exact ((hlocal y hy).2 (toEuc y) (mem_ball_self (by positivity))).trans_eq (by field_simp; ring)

end SpontaneousStochasticity.LocalBlock
