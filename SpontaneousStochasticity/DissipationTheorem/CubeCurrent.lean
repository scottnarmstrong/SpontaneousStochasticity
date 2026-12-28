module

public import SpontaneousStochasticity.Statements.Defs.CurrentWithDivergence
public import SpontaneousStochasticity.Statements.Defs.IsViscousScalar
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Homogenization.Sobolev.H1.Definitions
public import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.DissipationTheorem.IntegratedEquation
import SpontaneousStochasticity.Gauge.Covariance
import SpontaneousStochasticity.Viscous.Data.Series
import Homogenization.Sobolev.H1.BasicLemmas
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Restricting the scalar time primitive and its physical current to a cube -/

public section

namespace SpontaneousStochasticity.DissipationTheorem

open Filter Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal

private theorem dissipation_current_memLp {d : ℕ} {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (hcQ : IsCompact (closure Q))
    {A : Vec d → Mat d} (hA : Continuous A)
    (W : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    MemLp (fun x => WithLp.toLp 2 (matVecMul (A x) (WithLp.ofLp (W x)))) 2
      (volume.restrict Q) := by
  let E := EuclideanSpace ℝ (Fin d)
  let C : Mat d →ₗ[ℝ] E →L[ℝ] E :=
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E)).toLinearMap.comp
      Matrix.toEuclideanLin.toLinearMap
  have hC : Continuous (fun x => C (A x)) := C.continuous_of_finiteDimensional.comp hA
  obtain ⟨K, hK⟩ := hcQ.exists_bound_of_continuousOn hC.continuousOn
  have hW : MemLp (⇑W) 2 (volume.restrict Q) := (Lp.memLp W).restrict Q
  apply (hW.norm.const_smul K).mono'
  · have hc : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable₂ hC.aestronglyMeasurable hW.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hQ] with x hx
    change ‖C (A x) (W x)‖ ≤ K * ‖W x‖
    exact ((C (A x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hK x (subset_closure hx)) (norm_nonneg _))

/-- The time primitive and its physical current satisfy the rigidity
carriers on every centered triadic cube. The source norm is bounded
by the global L² norm of the initial datum minus the retained scalar. -/
theorem dissipation_integrated_cube_current {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (flow : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) (s : ℝ≥0) (hs : 0 < s) (M : ℕ+)
    {f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))} {theta} {D : ScalarGradient d}
    (h : IsViscousScalar hg flow nu f theta D) :
    let Q := SpontaneousStochasticity.triadicCube d M
    let μ := volume.restrict (Q : Set (Vec d))
    let v := ∫ t in (0 : ℝ)..(s : ℝ), theta t.toNNReal
    let W := ∫ t in (0 : ℝ)..(s : ℝ), D.1 t
    ∃ (V : H1Function (Q : Set (Vec d))) (J : CurrentWithDivergence Q),
      V.toFun = ⇑v ∧ V.grad = (fun x => WithLp.ofLp (W x)) ∧
      (∀ᵐ x ∂μ, J.1.1 x = nu.1 • WithLp.toLp 2 (V.grad x) +
        WithLp.toLp 2 (matVecMul
          (anchoredStream hg (Gauge.negateOmegaReg flow) x) (V.grad x))) ∧
      ‖J.1.2‖ ≤ ‖f - theta s‖ := by
  intro Q μ v W
  let A (x : Vec d) := nu.1 • (1 : Mat d) - anchoredStream hg flow x
  let flux (x : Vec d) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (matVecMul (A x) (WithLp.ofLp (W x)))
  have hA : Continuous A := continuous_const.sub (Viscous.anchoredStream_continuous hg flow)
  have hcQ : IsCompact (closure (Q : Set (Vec d))) := by
    change IsCompact (closure (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))))
    rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall _ (by positivity)]
    exact isCompact_closedBall _ _
  have hμ : μ ≤ (volume.restrict (univ : Set (Vec d))) :=
    Measure.restrict_mono (subset_univ _) le_rfl
  have hflux : MemLp flux 2 μ := dissipation_current_memLp Q.isOpen.measurableSet hcQ hA W
  let F := hflux.toLp flux
  have hload : MemLp (⇑(f - theta s)) 2 μ := (Lp.memLp _).mono_measure hμ
  let U := hload.toLp (⇑(f - theta s))
  obtain ⟨hw, heq⟩ := dissipation_integrated_equation hg flow nu s hs h
  let V : H1Function (Q : Set (Vec d)) :=
    ⟨⇑v, fun x => WithLp.ofLp (W x), (Lp.memLp v).mono_measure hμ, fun i => by
      let π : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj _ _ i
      exact (π.comp_memLp W).restrict _, hw.restrict Q.isOpen (subset_univ _)⟩
  have hU : ∀ᵐ x ∂μ, U x = f x - theta s x :=
    hload.coeFn_toLp.trans (hμ.absolutelyContinuous.ae_eq (Lp.coeFn_sub f (theta s)))
  have hweak : ∀ phi : 𝓓(Q, ℝ),
      (∫ x in (Q : Set (Vec d)), ∑ i : Fin d, F x i * fderiv ℝ (⇑phi) x (basisVec i)) =
        ∫ x in (Q : Set (Vec d)), U x * phi x := by
    intro phi
    let ψ : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
      ⟨⇑phi, phi.contDiff, phi.hasCompactSupport, subset_univ _⟩
    have hsupport (x : Vec d) (hx : x ∉ (Q : Set (Vec d))) :
        x ∉ tsupport (⇑phi) := fun hmem => hx (phi.tsupport_subset hmem)
    have hderiv (x : Vec d) (hx : x ∉ (Q : Set (Vec d))) :
        fderiv ℝ (⇑phi) x = 0 := fderiv_of_notMem_tsupport ℝ (hsupport x hx)
    have hleft :
        (∫ x in (Q : Set (Vec d)), ∑ i : Fin d, F x i * fderiv ℝ (⇑phi) x (basisVec i)) =
        ∫ x, vecDot (matVecMul (A x) (WithLp.ofLp (W x)))
          (fun i => fderiv ℝ (⇑phi) x (basisVec i)) := by
      calc
        _ = ∫ x in (Q : Set (Vec d)), ∑ i : Fin d, flux x i * fderiv ℝ (⇑phi) x (basisVec i) := by
          apply integral_congr_ae
          filter_upwards [hflux.coeFn_toLp] with x hx
          change F x = flux x at hx
          rw [hx]
        _ = _ := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
            simp only [hderiv x hx, zero_apply, mul_zero, Finset.sum_const_zero])]
          rfl
    have hright :
        (∫ x in (Q : Set (Vec d)), U x * phi x) =
        (∫ x, f x * ψ x) - ∫ x, theta s x * ψ x := by
      calc
        _ = ∫ x in (Q : Set (Vec d)), (f x - theta s x) * phi x := by
          apply integral_congr_ae
          filter_upwards [hU] with x hx
          rw [hx]
        _ = ∫ x, (f x - theta s x) * ψ x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
            rw [image_eq_zero_of_notMem_tsupport (hsupport x hx), mul_zero])]
          rfl
        _ = _ := by
          simp only [sub_mul]
          have hm : MemLp (⇑ψ) 2 (volume.restrict (univ : Set (Vec d))) :=
            ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
          let hψ := hm.toLp (⇑ψ)
          have hi (g : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) :
              Integrable (fun x => g x * ψ x) (volume : Measure (Vec d)) := by
            have hi : Integrable (fun x => g x * ψ x) (volume.restrict (univ : Set (Vec d))) := by
              apply (L2.integrable_inner (𝕜 := ℝ) hψ g).congr
              filter_upwards [hm.coeFn_toLp] with x hx
              rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
              change g x * ((hm.toLp (⇑ψ)) x) = g x * ψ x
              exact congrArg (g x * ·) hx
            simpa only [Measure.restrict_univ] using hi
          exact integral_sub (hi f) (hi (theta s))
    exact hleft.trans ((heq ψ).trans hright.symm)
  refine ⟨V, ⟨(F, U), hweak⟩, rfl, rfl, ?_, ?_⟩
  · filter_upwards [hflux.coeFn_toLp] with x hx
    change F x = flux x at hx
    rw [hx]
    change flux x = nu.1 • W x + WithLp.toLp 2
      (matVecMul (anchoredStream hg (Gauge.negateOmegaReg flow) x) (WithLp.ofLp (W x)))
    rw [Gauge.anchoredStream_negate_omegaReg]
    apply WithLp.ofLp_injective 2
    change matVecMul (A x) (WithLp.ofLp (W x)) =
      nu.1 • WithLp.ofLp (W x) + matVecMul (-anchoredStream hg flow x) (WithLp.ofLp (W x))
    rw [show A x = nu.1 • (1 : Mat d) + -anchoredStream hg flow x from sub_eq_add_neg _ _]
    change Matrix.mulVec (nu.1 • (1 : Mat d) + -anchoredStream hg flow x) (WithLp.ofLp (W x)) =
      nu.1 • WithLp.ofLp (W x) + Matrix.mulVec (-anchoredStream hg flow x) (WithLp.ofLp (W x))
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  · change ‖U‖ ≤ _
    rw [Lp.norm_def U, Lp.norm_def (f - theta s), eLpNorm_congr_ae hload.coeFn_toLp]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμ)

end SpontaneousStochasticity.DissipationTheorem
