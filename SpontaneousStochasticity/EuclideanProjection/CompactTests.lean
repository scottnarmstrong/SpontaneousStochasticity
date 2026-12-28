module

public import SpontaneousStochasticity.EuclideanProjection.Exhaustion
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Compactly supported tests of the Euclidean gradient projection

The projected field is curl-free and the residual is divergence-free,
as distributions tested against smooth compactly supported functions.
-/

public section

namespace SpontaneousStochasticity.EuclideanProjection

open Homogenization MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem projection_exists_cube_of_isCompact {d : ℕ} {K : Set (Vec d)}
    (hK : IsCompact K) : ∃ n, K ⊆ openCubeSet (projectionCube d n) := by
  classical
  have hcover : K ⊆ ⋃ n, openCubeSet (projectionCube d n) := by
    rw [projectionCube_iUnion]
    exact Set.subset_univ _
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover _ (fun n => isOpen_openCubeSet (projectionCube d n)) hcover
  refine ⟨s.sup id, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨hns, hxn⟩ := Set.mem_iUnion.mp hn
  exact projectionCube_mono d (Finset.le_sup (f := id) hns) hxn

private theorem projection_mem_euclideanGradientSpace {d n : ℕ}
    (u : H10Function (openCubeSet (projectionCube d n))) :
    dirichletGradient (measurableSet_openCubeSet (projectionCube d n)) u ∈
      euclideanGradientSpace d := by
  apply Submodule.le_topologicalClosure _
  apply Submodule.mem_iSup_of_mem n
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self u))

private theorem projection_dirichletGradient_ofContDiff_ae {d : ℕ}
    {U : Set (Vec d)} (hU : IsOpen U) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcs : HasCompactSupport φ) (hsub : tsupport φ ⊆ U) :
    dirichletGradient hU.measurableSet (H10Function.ofContDiff hU hφ hcs hsub) =ᵐ[volume]
      fun x => HilbertVec.ofVec (fun i => fderiv ℝ φ x (basisVec i)) := by
  filter_upwards [coe_dirichletGradient hU.measurableSet (H10Function.ofContDiff hU hφ hcs hsub)]
    with x hx
  rw [hx]
  by_cases hxU : x ∈ U
  · rw [Set.indicator_of_mem hxU]
    rfl
  · rw [Set.indicator_of_notMem hxU]
    have hz : fderiv ℝ φ x = 0 :=
      Function.notMem_support.mp (fun h => hxU (hsub (support_fderiv_subset ℝ h)))
    rw [hz]
    rfl

/-- The L² residual of the whole-space projection has zero divergence on real compact tests. -/
theorem integral_projectionResidual_div_eq_zero {d : ℕ} (f : SpatialVectorL2 d)
    (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ) :
    ∫ x, ∑ i : Fin d, (f - euclideanGradientProjection d f) x i *
      fderiv ℝ φ x (basisVec i) ∂volume = 0 := by
  obtain ⟨n, hn⟩ := projection_exists_cube_of_isCompact hcs.isCompact
  let U := openCubeSet (projectionCube d n)
  have hU : IsOpen U := isOpen_openCubeSet _
  let u := H10Function.ofContDiff hU hφ hcs hn
  have hu := projection_mem_euclideanGradientSpace u
  have hzero := (euclideanGradientSpace d : Submodule ℝ (SpatialVectorL2 d)).starProjection_inner_eq_zero
    f _ hu
  rw [L2.inner_def] at hzero
  refine (integral_congr_ae ?_).trans hzero
  filter_upwards [projection_dirichletGradient_ofContDiff_ae hU hφ hcs hn] with x hx
  rw [hx, HilbertVec.inner_def]
  rfl

private theorem integral_extension_curl_eq_zero {d : ℕ} {U : Set (Vec d)} (hU : MeasurableSet U)
    (u : H10Function U) (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcs : HasCompactSupport φ) (i j : Fin d) :
    ∫ x, u.zeroExtensionGrad x i * fderiv ℝ φ x (basisVec j) ∂volume =
      ∫ x, u.zeroExtensionGrad x j * fderiv ℝ φ x (basisVec i) ∂volume := by
  let ψ (k : Fin d) := fun x => fderiv ℝ φ x (basisVec k)
  have hs (k : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hcompact (k : Fin d) : HasCompactSupport (ψ k) :=
    hcs.fderiv_apply (𝕜 := ℝ) _
  have hid (a b : Fin d) :
      ∫ x, u.zeroExtension x * fderiv ℝ (ψ b) x (basisVec a) ∂volume =
        -∫ x, u.zeroExtensionGrad x a * ψ b x ∂volume := by
    simpa only [Measure.restrict_univ] using
      u.hasWeakGradientOn_univ_zeroExtension hU a (ψ b) (hs b) (hcompact b) (Set.subset_univ _)
  have he (x : Vec d) (a b : Fin d) :
      fderiv ℝ (ψ b) x (basisVec a) = fderiv ℝ (fderiv ℝ φ) x (basisVec a) (basisVec b) := by
    have hf : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by simp)
    have hderiv := (hf.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (basisVec b) x)
    rw [hderiv.fderiv]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  have hmixed (x : Vec d) :
      fderiv ℝ (ψ j) x (basisVec i) = fderiv ℝ (ψ i) x (basisVec j) := by
    rw [he x i j, he x j i]
    exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  apply neg_injective
  rw [← hid i j, ← hid j i]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg (u.zeroExtension x * ·) (hmixed x))

private def curlTestField {d : ℕ} (φ : Vec d → ℝ) (i j : Fin d) (x : Vec d) :
    HilbertVec d :=
  HilbertVec.ofVec
    (fderiv ℝ φ x (basisVec j) • basisVec i - fderiv ℝ φ x (basisVec i) • basisVec j)

private theorem inner_curlTestField {d : ℕ} {φ : Vec d → ℝ} {i j : Fin d}
    (h : MemLp (curlTestField φ i j) 2 volume) (v : SpatialVectorL2 d) :
    ⟪v, h.toLp _⟫_ℝ =
      ∫ x, (v x i * fderiv ℝ φ x (basisVec j) - v x j * fderiv ℝ φ x (basisVec i)) ∂volume := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, curlTestField, HilbertVec.inner_def, HilbertVec.toVec_ofVec, sub_eq_add_neg, vecDot_add_right, vecDot_neg_right,
    vecDot_smul_right, vecDot_smul_right, vecDot_basisVec_right, vecDot_basisVec_right]
  ring

/-- The whole-space projection has zero curl on real compact tests. -/
theorem integral_projectedGradient_curl_eq_zero {d : ℕ} (f : SpatialVectorL2 d)
    (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ) (i j : Fin d) :
    ∫ x, ((euclideanGradientProjection d f) x i * fderiv ℝ φ x (basisVec j) -
      (euclideanGradientProjection d f) x j * fderiv ℝ φ x (basisVec i)) ∂volume = 0 := by
  let g := curlTestField φ i j
  have hc : Continuous g := by
    apply (HilbertVec.ofVecL d).continuous.comp
    exact (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      continuous_const).sub (((hφ.continuous_fderiv (by simp)).clm_apply
      continuous_const).smul continuous_const)
  have hs : HasCompactSupport g := by
    apply hcs.mono'
    intro x hx
    by_contra hnot
    have hz : fderiv ℝ φ x = 0 :=
      Function.notMem_support.mp (fun h => hnot (support_fderiv_subset ℝ h))
    exact hx (by simp [g, curlTestField, hz])
  have hg := hc.memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞)) (μ := volume) hs
  let v : SpatialVectorL2 d := hg.toLp g
  have hv (n : ℕ) (u : H10Function (openCubeSet (projectionCube d n))) :
      ⟪dirichletGradient (measurableSet_openCubeSet (projectionCube d n)) u, v⟫_ℝ = 0 := by
    let U := openCubeSet (projectionCube d n)
    have hU : MeasurableSet U := measurableSet_openCubeSet _
    rw [inner_curlTestField hg]
    have hae : (fun x =>
      dirichletGradient hU u x i * fderiv ℝ φ x (basisVec j) -
      dirichletGradient hU u x j * fderiv ℝ φ x (basisVec i)) =ᵐ[volume]
        fun x => u.zeroExtensionGrad x i * fderiv ℝ φ x (basisVec j) -
          u.zeroExtensionGrad x j * fderiv ℝ φ x (basisVec i) := by
      filter_upwards [coe_dirichletGradient hU u] with x hx
      rw [hx]
      by_cases h : x ∈ U
      · rw [Set.indicator_of_mem h, u.zeroExtensionGrad_apply_of_mem h]
        rfl
      · simp only [Set.indicator_of_notMem h, u.zeroExtensionGrad_apply_of_not_mem h,
          WithLp.ofLp_zero, Pi.zero_apply, zero_mul, sub_self]
    rw [integral_congr_ae hae, integral_sub, sub_eq_zero]
    · exact integral_extension_curl_eq_zero hU u φ hφ hcs i j
    all_goals
      apply MemLp.integrable_mul (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
      · exact by simpa only [MemLpOn, Measure.restrict_univ] using u.gradMemLp_zeroExtensionGrad hU u.gradMemL2 _
      · exact ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (hcs.fderiv_apply (𝕜 := ℝ) _)
  have horth : v ∈ (euclideanGradientSpace d : Submodule ℝ (SpatialVectorL2 d))ᗮ := by
    change v ∈ (⨆ n, (cubeProjectionSpace d n : Submodule ℝ
      (SpatialVectorL2 d))).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro n
    change v ∈ (Submodule.span ℝ (Set.range (dirichletGradient
      (measurableSet_openCubeSet (projectionCube d n))))).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨u, rfl⟩
      exact hv n u
    · exact inner_zero_left _
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [inner_smul_left, ha, mul_zero]
  have hproj := (euclideanGradientSpace d : Submodule ℝ (SpatialVectorL2 d)).starProjection_apply_mem f
  exact (inner_curlTestField hg _).symm.trans (horth _ hproj)

end

end SpontaneousStochasticity.EuclideanProjection
