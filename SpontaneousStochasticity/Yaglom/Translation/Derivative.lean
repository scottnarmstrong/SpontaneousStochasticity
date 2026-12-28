module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.H1Pair
public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
public import SpontaneousStochasticity.Statements.Defs.Yaglom.UnitSphere
public import Homogenization.Sobolev.WeakDerivatives
import SpontaneousStochasticity.Yaglom.Translation.L2
import SpontaneousStochasticity.Yaglom.Translation.WeakConvolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Fréchet differentiation of the L² translation orbit of a weak H¹ pair. -/

public section

namespace SpontaneousStochasticity.Yaglom

open Asymptotics Filter Homogenization MeasureTheory Set
open scoped Convolution ENNReal Interval Topology

variable {d : ℕ}

private theorem translate_mp (y : EVec d) :
    MeasurePreserving (fun x : Vec d => x + WithLp.ofLp y) (volume.restrict (univ : Set (Vec d))) (volume.restrict (univ : Set (Vec d))) := by
  simpa only [Measure.restrict_univ] using
    measurePreserving_add_right (volume : Measure (Vec d)) (WithLp.ofLp y)

private noncomputable def orbit {F : Type*} [NormedAddCommGroup F] (u : Lp F 2 (volume.restrict (univ : Set (Vec d))))
    (y : EVec d) : Lp F 2 (volume.restrict (univ : Set (Vec d))) :=
  Lp.compMeasurePreserving _ (translate_mp y) u

private theorem orbit_ae {F : Type*} [NormedAddCommGroup F] (u : Lp F 2 (volume.restrict (univ : Set (Vec d)))) (y : EVec d) :
    ⇑(orbit u y) =ᵐ[volume] fun x => u (x + WithLp.ofLp y) := by
  simpa only [Measure.restrict_univ, orbit, Filter.EventuallyEq, Function.comp_apply] using
    Lp.coeFn_compMeasurePreserving u (translate_mp y)

private theorem orbit_zero (u : WholeL2 d) : orbit u 0 = u := by
  apply Lp.ext
  simpa only [Measure.restrict_univ] using
    (orbit_ae u 0).trans (.of_forall fun x => by
      change u (x + 0) = u x
      rw [add_zero])

private noncomputable def restrictedGrad (w : H1Pair d) : Lp (EVec d) 2 (volume.restrict (univ : Set (Vec d))) :=
  ((Lp.memLp w.2).restrict univ).toLp (⇑w.2)

private theorem restrictedGrad_ae (w : H1Pair d) : ⇑(restrictedGrad w) =ᵐ[volume] ⇑w.2 := by
  simpa only [Measure.restrict_univ, restrictedGrad] using
    ((Lp.memLp w.2).restrict univ).coeFn_toLp

private noncomputable def orbitDerivative (w : H1Pair d) (y : EVec d) :
    EVec d →L[ℝ] WholeL2 d :=
  ((innerSL ℝ : EVec d →L[ℝ] EVec d →L[ℝ] ℝ).compLpL₂ 2 (volume.restrict (univ : Set (Vec d)))).flip
    (orbit (restrictedGrad w) y)

private theorem continuous_orbitDerivative (w : H1Pair d) : Continuous (orbitDerivative w) :=
  (((innerSL ℝ : EVec d →L[ℝ] EVec d →L[ℝ] ℝ).compLpL₂ 2 (volume.restrict (univ : Set (Vec d)))).flip).continuous.comp
    (continuous_translateWholeLp (restrictedGrad w))

private theorem orbitDerivative_ae (w : H1Pair d) (y z : EVec d) :
    ⇑(orbitDerivative w y z) =ᵐ[volume] fun x => inner ℝ z (w.2 (x + WithLp.ofLp y)) := by
  have hc := (innerSL ℝ z).coeFn_compLp (orbit (restrictedGrad w) y)
  have he : ⇑(orbitDerivative w y z) =ᵐ[volume]
      (innerSL ℝ z) ∘ ⇑(orbit (restrictedGrad w) y) := by
    simpa only [orbitDerivative, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compLpL₂_apply_apply,
      Measure.restrict_univ, Filter.EventuallyEq, Function.comp_apply] using hc
  have hm := (measurePreserving_add_right (volume : Measure (Vec d)) (WithLp.ofLp y))
  filter_upwards [he, orbit_ae (restrictedGrad w) y,
    hm.quasiMeasurePreserving.ae_eq_comp (restrictedGrad_ae w)] with x h₁ h₂ h₃
  rw [h₁, Function.comp_apply, h₂]
  exact congrArg (inner ℝ z) h₃

private noncomputable def testPairing (φ : Vec d → ℝ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) : WholeL2 d →L[ℝ] ℝ :=
  innerSL ℝ (((hφ.memLp_of_hasCompactSupport hc).restrict univ).toLp φ)

private theorem testPairing_apply {φ : Vec d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (u : WholeL2 d) :
    testPairing φ hφ hc u = ∫ x, φ x * u x := by
  let hmem : MemLp φ 2 (volume.restrict (univ : Set (Vec d))) := (hφ.memLp_of_hasCompactSupport hc).restrict univ
  change inner ℝ (hmem.toLp φ) u = _
  rw [L2.inner_def]
  simp only [Measure.restrict_univ]
  have hcoe : ⇑(hmem.toLp φ) =ᵐ[volume] φ := by
    simpa only [Measure.restrict_univ] using hmem.coeFn_toLp
  apply integral_congr_ae
  filter_upwards [hcoe] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

private theorem testPairing_separates (u v : WholeL2 d)
    (h : ∀ (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      testPairing φ hφ.continuous hc u = testPairing φ hφ.continuous hc v) : u = v := by
  have hloc (z : WholeL2 d) : LocallyIntegrable (⇑z) volume := by
    simpa only [Measure.restrict_univ] using (Lp.memLp z).locallyIntegrable (by norm_num)
  apply Lp.ext
  have he := ae_eq_of_integral_contDiff_smul_eq (hloc u) (hloc v) fun φ hφ hc => by
    simpa only [testPairing_apply, smul_eq_mul] using h φ hφ hc
  simpa only [Measure.restrict_univ, Filter.EventuallyEq] using he

private theorem orbitPairing_eq_convolution {φ : Vec d → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (u : WholeL2 d) (y : EVec d) :
    testPairing φ hφ hc (orbit u y) =
      (⇑u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun x => φ (-x))) (WithLp.ofLp y) := by
  rw [testPairing_apply, convolution_def]
  calc
    _ = ∫ x, φ x * u (x + WithLp.ofLp y) :=
      integral_congr_ae ((orbit_ae u y).mono fun x hx => congrArg (φ x * ·) hx)
    _ = ∫ x, u x * φ (-(WithLp.ofLp y - x)) := by
      conv_rhs => rw [← integral_add_right_eq_self _ (WithLp.ofLp y)]
      apply integral_congr_ae
      exact .of_forall fun x => by simp [mul_comm]

private theorem gradientPairing_eq_integral {φ : Vec d → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (w : H1Pair d) (y z : EVec d) :
    testPairing φ hφ hc (orbitDerivative w y z) =
      ∫ x, (inner ℝ z (w.2 x)) * φ (-(WithLp.ofLp y - x)) := by
  rw [testPairing_apply]
  calc
    _ = ∫ x, φ x * inner ℝ z (w.2 (x + WithLp.ofLp y)) :=
      integral_congr_ae ((orbitDerivative_ae w y z).mono fun x hx => congrArg (φ x * ·) hx)
    _ = _ := by
      conv_rhs => rw [← integral_add_right_eq_self _ (WithLp.ofLp y)]
      apply integral_congr_ae
      exact .of_forall fun x => by simp [mul_comm]

private theorem testOrbit_hasDerivAt (w : H1Pair d)
    (hw : HasWeakGradientOn univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x)))
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (y z : EVec d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => testPairing φ hφ.continuous hc (orbit w.1 (y + t • z)))
      (testPairing φ hφ.continuous hc (orbitDerivative w (y + t • z) z)) t := by
  let ψ : Vec d → ℝ := fun x => φ (-x)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp contDiff_id.neg
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.neg _)
  have hloc : LocallyIntegrable (⇑w.1) volume := by
    simpa only [Measure.restrict_univ] using (Lp.memLp w.1).locallyIntegrable (by norm_num)
  let a : Vec d := WithLp.ofLp (y + t • z)
  let F : Vec d → ℝ := (⇑w.1) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ
  have hF : DifferentiableAt ℝ F a :=
    (hψc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hloc (hψ.of_le (by simp) : ContDiff ℝ 1 ψ) a).differentiableAt
  let k : EVec d →L[ℝ] Vec d := (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap
  have ht₀ : HasDerivAt (fun t : ℝ => y + t • z) z t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const z).const_add y
  have ht : HasDerivAt (fun t : ℝ => WithLp.ofLp (y + t • z)) (WithLp.ofLp z) t :=
    k.hasFDerivAt.comp_hasDerivAt t ht₀
  have hd := hF.hasFDerivAt.comp_hasDerivAt t ht
  have hcoeff : (∑ i : Fin d, (WithLp.ofLp z i) • basisVec i) = WithLp.ofLp z := by
    ext j
    simp [basisVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have hval : fderiv ℝ F a (WithLp.ofLp z) =
      testPairing φ hφ.continuous hc (orbitDerivative w (y + t • z) z) := by
    rw [gradientPairing_eq_integral, ← hcoeff, map_sum]
    simp only [map_smul, smul_eq_mul]
    have hpart (i : Fin d) : fderiv ℝ F a (basisVec i) =
        ∫ x, (WithLp.ofLp (w.2 x) i) * ψ (a - x) := by
      simpa only [F, convolution_def, ContinuousLinearMap.mul_apply'] using
        yaglom_weakPartial_fderiv_convolution_apply hloc (hw i) hψ hψc a
    simp_rw [hpart, ← integral_const_mul]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      exact .of_forall fun x => by
        dsimp only
        rw [PiLp.inner_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [RCLike.inner_apply, conj_trivial]
        ring
    · intro i _
      have hcoord : MemLp (fun x => WithLp.ofLp (w.2 x) i) 2 volume :=
        (EuclideanSpace.proj i : EVec d →L[ℝ] ℝ).comp_memLp' (Lp.memLp w.2)
      have hk := hψ.continuous.memLp_of_hasCompactSupport (μ := (volume : Measure (Vec d))) (p := 2) hψc
      have hk' : MemLp (fun x => ψ (a - x)) 2 volume :=
        hk.comp_measurePreserving ((volume : Measure (Vec d)).measurePreserving_sub_left a)
      exact ((hcoord.integrable_mul hk').const_mul _)
  rw [← hval]
  convert hd using 1
  funext b
  exact orbitPairing_eq_convolution hφ.continuous hc w.1 (y + b • z)

private theorem orbit_sub_eq_integral (w : H1Pair d)
    (hw : HasWeakGradientOn univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x))) (y z : EVec d) :
    orbit w.1 (y + z) - orbit w.1 y =
      ∫ t : ℝ in (0 : ℝ)..1, orbitDerivative w (y + t • z) z := by
  apply testPairing_separates
  intro φ hφ hc
  let L := testPairing φ hφ.continuous hc
  have hc' : Continuous (fun t : ℝ => orbitDerivative w (y + t • z) z) :=
    ((continuous_orbitDerivative w).comp (by fun_prop)).clm_apply continuous_const
  have hi := hc'.intervalIntegrable (μ := (volume : Measure ℝ)) 0 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => testOrbit_hasDerivAt w hw hφ hc y z t)
    ((L.continuous.comp hc').intervalIntegrable 0 1)
  change L (orbit w.1 (y + z) - orbit w.1 y) = L (∫ t : ℝ in (0 : ℝ)..1, _)
  rw [← L.intervalIntegral_comp_comm hi, map_sub, he]
  simp only [one_smul, zero_smul, add_zero, L]

private theorem orbit_hasFDerivAt (w : H1Pair d)
    (hw : HasWeakGradientOn univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x))) (y : EVec d) :
    HasFDerivAt (orbit w.1) (orbitDerivative w y) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  have hD := ((continuous_orbitDerivative w).continuousAt (x := y))
  have hnear : ∀ᶠ u in 𝓝 y, dist (orbitDerivative w u) (orbitDerivative w y) < c :=
    hD (Metric.ball_mem_nhds _ hc)
  obtain ⟨δ, hδ, hnear'⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  filter_upwards [Metric.ball_mem_nhds (0 : EVec d) hδ] with z hz
  have hnorm : ‖z‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hc' : Continuous (fun t : ℝ => orbitDerivative w (y + t • z) z) :=
    ((continuous_orbitDerivative w).comp (by fun_prop)).clm_apply continuous_const
  have hconst : (∫ _ : ℝ in (0 : ℝ)..1, orbitDerivative w y z) = orbitDerivative w y z := by
    simp
  rw [orbit_sub_eq_integral w hw y z, ← hconst,
    ← intervalIntegral.integral_sub (hc'.intervalIntegrable 0 1) intervalIntegrable_const]
  have hb : ∀ t ∈ Ι (0 : ℝ) 1,
      ‖orbitDerivative w (y + t • z) z - orbitDerivative w y z‖ ≤ c * ‖z‖ := by
    intro t ht
    have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
    have hy : y + t • z ∈ Metric.ball y δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht'.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht'.2).trans_lt hnorm
    have hbound := hnear' _ hy
    rw [dist_eq_norm] at hbound
    rw [← sub_apply]
    exact ((orbitDerivative w (y + t • z) - orbitDerivative w y).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hbound.le (norm_nonneg z))
  simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hb

/-- Weak gradients give the operator-norm continuous derivative of real L² translations. -/
theorem translateL2_hasFDerivAt {d : ℕ} (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x))) :
    let T := fun y : EVec d => Lp.compMeasurePreserving (μ := volume.restrict (Set.univ : Set (Vec d)))
      (fun x : Vec d => x + WithLp.ofLp y)
      (by simpa only [Measure.restrict_univ] using
        measurePreserving_add_right (volume : Measure (Vec d)) (WithLp.ofLp y)) w.1
    ∃ D : EVec d → EVec d →L[ℝ] WholeL2 d, Continuous D ∧
      (∀ y, HasFDerivAt T (D y) y) ∧
      (∀ y z, (⇑(D y z)) =ᵐ[volume] fun x => inner ℝ z (w.2 (x + WithLp.ofLp y))) ∧
      ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
        ∀ (r : PosReal) (e : UnitSphere d), r.1 < delta →
          ‖r.1⁻¹ • (T (r.1 • e.1) - w.1) - D 0 e.1‖ < eps := by
  refine ⟨orbitDerivative w, continuous_orbitDerivative w, orbit_hasFDerivAt w hw,
    orbitDerivative_ae w, ?_⟩
  intro eps heps
  have h := (isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp
    (orbit_hasFDerivAt w hw 0))) (c := eps / 2) (by positivity)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨δ, hδ, fun r e hr => ?_⟩
  have hn : ‖e.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.2
  have hp : 0 < r.1 := r.2
  have hnorm : ‖r.1 • e.1‖ = r.1 := by
    rw [norm_smul, Real.norm_of_nonneg hp.le, hn, mul_one]
  have hrem := hnear _ (show r.1 • e.1 ∈ Metric.ball (0 : EVec d) δ by
    simpa only [Metric.mem_ball, dist_zero_right, hnorm] using hr)
  rw [zero_add, orbit_zero, map_smul, hnorm] at hrem
  change ‖r.1⁻¹ • (orbit w.1 (r.1 • e.1) - w.1) - orbitDerivative w 0 e.1‖ < eps
  have heq : r.1⁻¹ • (orbit w.1 (r.1 • e.1) - w.1) - orbitDerivative w 0 e.1 =
      r.1⁻¹ • (orbit w.1 (r.1 • e.1) - w.1 - r.1 • orbitDerivative w 0 e.1) := by
    rw [smul_sub (r.1⁻¹) (orbit w.1 (r.1 • e.1) - w.1), smul_smul,
      inv_mul_cancel₀ hp.ne', one_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ r.1⁻¹ * (eps / 2 * r.1) := mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr hp.le)
    _ = eps / 2 := by rw [mul_comm (eps / 2) r.1, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    _ < eps := by linarith

end SpontaneousStochasticity.Yaglom
