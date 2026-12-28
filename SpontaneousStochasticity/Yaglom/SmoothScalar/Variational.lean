module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsSmoothResolvent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.ScalarProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Matrix.Normed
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
import SpontaneousStochasticity.Energyform.WeakOperators
import SpontaneousStochasticity.Viscous.Assembly.Coercive
import Homogenization.Sobolev.H1.BasicLemmas
import Homogenization.CoarseGraining.ThetaEllipticity

/-! # The whole-space weak resolvent and its energy estimates -/

public section

namespace SpontaneousStochasticity.Yaglom

open Homogenization MeasureTheory TopologicalSpace Filter
open scoped Distributions ENNReal Matrix.Norms.Elementwise Topology

noncomputable section

variable {d : ℕ}

private abbrev GradientL2 (d : ℕ) := Lp (EVec d) 2 (volume : Measure (Vec d))

private def matrixAction (A : Mat d) : EVec d →ₗ[ℝ] EVec d where
  toFun v := WithLp.toLp 2 (matVecMul A (WithLp.ofLp v))
  map_add' u v := by
    apply WithLp.ofLp_injective
    exact matVecMul_add A _ _
  map_smul' c v := by
    apply WithLp.ofLp_injective
    exact matVecMul_smul A _ _

private theorem matrixAction_measurable (A : Vec d → Mat d) (hA : Continuous A)
    (u : GradientL2 d) : AEStronglyMeasurable (fun x => matrixAction (A x) (u x)) volume := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have he : AEStronglyMeasurable (fun x => WithLp.ofLp (u x)) volume :=
    e.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  let a : Vec d → (Fin d → Fin d → ℝ) := fun x i j => A x i j
  have ha : Continuous a :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_pi_iff.mp (continuous_pi_iff.mp hA i) j
  have hc : Continuous (fun p : (Fin d → Fin d → ℝ) × Vec d => matVecMul p.1 p.2) := by
    unfold matVecMul
    fun_prop
  have hm : AEStronglyMeasurable a volume := ha.aestronglyMeasurable
  exact e.symm.continuous.comp_aestronglyMeasurable
    (hc.comp_aestronglyMeasurable (hm.prodMk he))

private def matrixMultiplier (A : Vec d → Mat d) (hA : Continuous A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x z, ‖matrixAction (A x) z‖ ≤ C * ‖z‖) : GradientL2 d →L[ℝ] GradientL2 d :=
  smoothScalar_multiplier (fun x => matrixAction (A x)) hC (matrixAction_measurable A hA) hbound

private theorem matrixMultiplier_ae (A : Vec d → Mat d) (hA : Continuous A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x z, ‖matrixAction (A x) z‖ ≤ C * ‖z‖) (u : GradientL2 d) :
    (⇑(matrixMultiplier A hA hC hbound u)) =ᵐ[volume]
      fun x => WithLp.toLp 2 (matVecMul (A x) (WithLp.ofLp (u x))) :=
  smoothScalar_multiplier_ae _ _ _ _ _

private theorem matrixMultiplier_bound (A : Vec d → Mat d) (hA : Continuous A)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x z, ‖matrixAction (A x) z‖ ≤ C * ‖z‖)
    (u : GradientL2 d) :
    ‖matrixMultiplier A hA hC hbound u‖ ≤ C * ‖u‖ :=
  smoothScalar_multiplier_bound _ _ _ _ _

private theorem stream_bounded (h : SmoothStream d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖h.1 x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.2.2.1.exists_bound_of_continuous h.2.1.continuous
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

private def streamMultiplier (h : SmoothStream d) : GradientL2 d →L[ℝ] GradientL2 d :=
  matrixMultiplier h.1 h.2.1.continuous
    (mul_nonneg (Nat.cast_nonneg _) (Classical.choose_spec (stream_bounded h)).1)
    (fun x z => (smoothScalar_matVec_norm_le _ _).trans (by
      gcongr
      exact (Classical.choose_spec (stream_bounded h)).2 x))

private theorem streamMultiplier_ae (h : SmoothStream d) (u : GradientL2 d) :
    (⇑(streamMultiplier h u)) =ᵐ[volume]
      fun x => WithLp.toLp 2 (matVecMul (h.1 x) (WithLp.ofLp (u x))) :=
  matrixMultiplier_ae _ _ _ _ _

private theorem skew_diagonal (h : SmoothStream d) (u : GradientL2 d) :
    inner ℝ (streamMultiplier h u) u = 0 := by
  rw [MeasureTheory.L2.inner_def, ← integral_zero (α := Vec d) (μ := volume) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [streamMultiplier_ae h u] with x hx
  rw [hx, smoothScalar_inner_eq_vecDot]
  change vecDot (matVecMul (h.1 x) (WithLp.ofLp (u x))) (WithLp.ofLp (u x)) = 0
  set v := WithLp.ofLp (u x)
  have he : vecDot (matVecMul (h.1 x) v) v = -vecDot (matVecMul (h.1 x) v) v := by
    calc
      _ = vecDot v (matVecMul (matTranspose (h.1 x)) v) :=
        (vecDot_matVecMul_transpose v v (h.1 x)).symm
      _ = _ := by rw [h.2.2.2 x, neg_matVecMul, vecDot_neg_right, vecDot_comm v]
  linarith only [he]

private def smoothForm (h : SmoothStream d) (nu lam : PosReal) :
    H1Pair d →L[ℝ] H1Pair d →L[ℝ] ℝ :=
  let B := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := WholeL2 d)).toContinuousLinearMap
  let D := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := GradientL2 d)).toContinuousLinearMap
  let P := ContinuousLinearMap.fst ℝ (WholeL2 d) (GradientL2 d)
  let Q := ContinuousLinearMap.snd ℝ (WholeL2 d) (GradientL2 d)
  lam.1 • B.bilinearComp P P + nu.1 • D.bilinearComp Q Q -
    D.bilinearComp ((streamMultiplier h).comp Q) Q

private theorem smoothForm_apply (h : SmoothStream d) (nu lam : PosReal) (w v : H1Pair d) :
    smoothForm h nu lam w v =
      lam.1 * inner ℝ w.1 v.1 + nu.1 * inner ℝ w.2 v.2 -
        inner ℝ (streamMultiplier h w.2) v.2 := by
  simp only [smoothForm, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.bilinearComp_apply,
    IsBoundedBilinearMap.toContinuousLinearMap_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  rfl

private theorem smoothForm_diagonal (h : SmoothStream d) (nu lam : PosReal) (w : H1Pair d) :
    smoothForm h nu lam w w = lam.1 * ‖w.1‖ ^ 2 + nu.1 * ‖w.2‖ ^ 2 := by
  rw [smoothForm_apply, skew_diagonal, sub_zero, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Pairing real L² functions agrees with their pointwise product integral. -/
theorem smoothScalar_scalar_inner (u v : WholeL2 d) :
    inner ℝ u v = ∫ x, u x * v x := by
  rw [MeasureTheory.L2.inner_def, setIntegral_univ]
  apply integral_congr_ae
  exact .of_forall fun x => mul_comm (v x) (u x)

private theorem scalarRight (f : WholeL2 d) :
    Continuous (fun v : H1Pair d => inner ℝ f v.1) :=
  continuous_const.inner continuous_fst

private theorem weak_eq_form (h : SmoothStream d) (nu lam : PosReal)
    (f : WholeL2 d) (w v : H1Pair d) (phi : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (hv : (⇑v.1) =ᵐ[volume] (⇑phi))
    (hg : (fun x => WithLp.ofLp (v.2 x)) =ᵐ[volume]
      fun x i => fderiv ℝ (⇑phi) x (basisVec i)) :
    (smoothForm h nu lam w v = inner ℝ f v.1) ↔
      lam.1 * (∫ x, w.1 x * phi x) +
        (∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) - h.1 x) (WithLp.ofLp (w.2 x)))
          (fun i => fderiv ℝ (⇑phi) x (basisVec i))) = ∫ x, f x * phi x := by
  have he (u : WholeL2 d) : inner ℝ u v.1 = ∫ x, u x * phi x := by
    rw [smoothScalar_scalar_inner]
    exact integral_congr_ae (hv.mono fun x hx => congrArg (u x * ·) hx)
  have hflux : inner ℝ (nu.1 • w.2 - streamMultiplier h w.2) v.2 =
      ∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) - h.1 x) (WithLp.ofLp (w.2 x)))
        (fun i => fderiv ℝ (⇑phi) x (basisVec i)) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (nu.1 • w.2) (streamMultiplier h w.2), Lp.coeFn_smul nu.1 w.2,
      streamMultiplier_ae h w.2, hg] with x hsub hsmul hx hgx
    simp only [Pi.sub_apply, Pi.smul_apply] at hsub hsmul
    rw [hsub, hsmul, hx, smoothScalar_inner_eq_vecDot, hgx, sub_matVecMul, matVecMul_smul_one]
    rfl
  rw [smoothForm_apply, he, add_sub_assoc, ← real_inner_smul_left, ← inner_sub_left, hflux, he]

private theorem smoothForm_eq_of_resolvent (h : SmoothStream d) (nu lam : PosReal)
    (f : WholeL2 d) (w v : H1Pair d) (hw : IsSmoothResolvent h nu lam f w)
    (hv : HasWeakGradientOn Set.univ (⇑v.1) (fun x => WithLp.ofLp (v.2 x))) :
    smoothForm h nu lam w v = inner ℝ f v.1 := by
  obtain ⟨phi, vSeq, hlim, hae⟩ := exists_smooth_h1Pair_tendsto v hv
  have he (n : ℕ) : smoothForm h nu lam w (vSeq n) = inner ℝ f (vSeq n).1 :=
    (weak_eq_form h nu lam f w (vSeq n) (phi n) (hae n).1 (hae n).2).2 (hw.2 (phi n))
  exact tendsto_nhds_unique (((smoothForm h nu lam w).continuous.tendsto v).comp hlim)
    (((scalarRight f).tendsto v).comp hlim |>.congr fun n => (he n).symm)

private abbrev RestrictedPair (d : ℕ) :=
  WholeL2 d × HilbertVectorL2 (Set.univ : Set (Vec d))

private def graphSubmodule (d : ℕ) : ClosedSubmodule ℝ (WithLp 2 (RestrictedPair d)) :=
  (h1GraphClosedSubmodule (U := (Set.univ : Set (Vec d)))).comap
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

private abbrev Graph (d : ℕ) := (graphSubmodule d).toSubmodule

private instance graphComplete : CompleteSpace (Graph d) :=
  (graphSubmodule d).isClosed.completeSpace_coe

private def graphPair : Graph d →L[ℝ] H1Pair d :=
  ((ContinuousLinearMap.fst ℝ (WholeL2 d) _).prod
    (Energyform.wholeGradientIso.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (WholeL2 d) _))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      (Graph d).subtypeL)

private theorem graphPair_fst (v : Graph d) : (graphPair v).1 = v.1.fst := rfl
private theorem graphPair_snd (v : Graph d) :
    (graphPair v).2 = Energyform.wholeGradientIso v.1.snd := rfl

private theorem graphPair_gradient (v : Graph d) :
    HasWeakGradientOn Set.univ (⇑(graphPair v).1) (fun x => WithLp.ofLp ((graphPair v).2 x)) :=
  (Energyform.wholeWeakGradient_iff_graph (WithLp.ofLp v.1)).2 v.2

private def graphOfPair (v : H1Pair d)
    (hv : HasWeakGradientOn Set.univ (⇑v.1) (fun x => WithLp.ofLp (v.2 x))) : Graph d :=
  ⟨WithLp.toLp 2 (v.1, Energyform.wholeGradientIso.symm v.2),
    (Energyform.wholeWeakGradient_iff_graph (v.1, Energyform.wholeGradientIso.symm v.2)).1
      (by simpa only [LinearIsometryEquiv.apply_symm_apply] using hv)⟩

private theorem graphPair_graphOfPair (v : H1Pair d) (hv) :
    graphPair (graphOfPair v hv) = v := by
  apply Prod.ext
  · rfl
  · exact Energyform.wholeGradientIso.apply_symm_apply _

private def graphTest (phi : 𝓓((⊤ : Opens (Vec d)), ℝ)) : Graph d :=
  let v : H1Function (Set.univ : Set (Vec d)) :=
    H1Function.ofContDiff isOpen_univ (phi.contDiff.of_le (by simp)) phi.hasCompactSupport
  ⟨WithLp.toLp 2 (v.toScalarL2, v.gradToHilbertVectorL2),
    h1_pair_mem_h1GraphClosedSubmodule v⟩

private theorem graphTest_ae (phi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    let v := graphPair (graphTest phi)
    (⇑v.1) =ᵐ[volume] (⇑phi) ∧ (fun x => WithLp.ofLp (v.2 x)) =ᵐ[volume]
      (fun x i => fderiv ℝ (⇑phi) x (basisVec i)) := by
  let v : H1Function (Set.univ : Set (Vec d)) :=
    H1Function.ofContDiff isOpen_univ (phi.contDiff.of_le (by simp)) phi.hasCompactSupport
  constructor
  · change (⇑v.toScalarL2) =ᵐ[volume] v.toFun
    simpa only [volumeMeasureOn, Measure.restrict_univ] using v.coeFn_toScalarL2
  · have he := v.coeFn_gradToHilbertVectorL2
    change _ =ᵐ[volume.restrict (Set.univ : Set (Vec d))] _ at he
    rw [Measure.restrict_univ] at he
    exact ((Energyform.wholeGradientIso_ae v.gradToHilbertVectorL2).trans he).mono fun _ hx =>
      congrArg WithLp.ofLp hx

private def graphForm (h : SmoothStream d) (nu lam : PosReal) :
    Graph d →L[ℝ] Graph d →L[ℝ] ℝ :=
  (smoothForm h nu lam).bilinearComp graphPair graphPair

private theorem graphForm_coercive (h : SmoothStream d) (nu lam : PosReal) :
    IsCoercive (graphForm h nu lam) := by
  refine ⟨min lam.1 nu.1, lt_min lam.2 nu.2, fun v => ?_⟩
  have hn : ‖v‖ ^ 2 = ‖(graphPair v).1‖ ^ 2 + ‖(graphPair v).2‖ ^ 2 := by
    rw [graphPair_fst, graphPair_snd, LinearIsometryEquiv.norm_map]
    exact WithLp.prod_norm_sq_eq_of_L2 v.1
  change _ ≤ smoothForm h nu lam (graphPair v) (graphPair v)
  rw [mul_assoc, ← pow_two, hn, smoothForm_diagonal]
  exact (mul_add _ _ _).le.trans (add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))

/-- The smooth whole-space resolvent has a unique weak value and gradient. -/
theorem existsUnique_isSmoothResolvent {d : ℕ} (h : SmoothStream d) (nu lam : PosReal)
    (f : WholeL2 d) : ∃! w : H1Pair d, IsSmoothResolvent h nu lam f w := by
  let P := (ContinuousLinearMap.fst ℝ (WholeL2 d) (GradientL2 d)).comp (graphPair (d := d))
  let F := P.adjoint f
  let v := Viscous.coerciveFormSolution (graphForm_coercive h nu lam) F
  have hv (t : Graph d) : graphForm h nu lam v t = inner ℝ f (graphPair t).1 := by
    rw [Viscous.coerciveFormSolution_spec, ContinuousLinearMap.adjoint_inner_left]
    rfl
  refine ⟨graphPair v, ⟨graphPair_gradient v, ?_⟩, ?_⟩
  · intro phi
    exact (weak_eq_form h nu lam f _ _ phi (graphTest_ae phi).1 (graphTest_ae phi).2).1
      (hv (graphTest phi))
  · intro w hw
    let u := graphOfPair w hw.1
    have hu : u = v := by
      apply Viscous.coerciveFormSolution_unique (graphForm_coercive h nu lam)
      intro t
      change smoothForm h nu lam (graphPair u) (graphPair t) = inner ℝ (P.adjoint f) t
      rw [ContinuousLinearMap.adjoint_inner_left, graphPair_graphOfPair]
      exact smoothForm_eq_of_resolvent h nu lam f w (graphPair t) hw (graphPair_gradient t)
    exact (graphPair_graphOfPair w hw.1).symm.trans (congrArg graphPair hu)

/-- Testing with the solution cancels the skew term and bounds its L² norm. -/
theorem isSmoothResolvent_energy {d : ℕ} (h : SmoothStream d) (nu lam : PosReal)
    (f : WholeL2 d) (w : H1Pair d) (hw : IsSmoothResolvent h nu lam f w) :
    Integrable (fun x => f x * w.1 x) ∧
    lam.1 * ‖w.1‖^2 + nu.1 * ‖w.2‖^2 = scalarProduct (⇑f) (⇑w.1) ∧
    ‖w.1‖ ≤ ‖f‖ / lam.1 := by
  have he := smoothForm_eq_of_resolvent h nu lam f w w hw hw.1
  rw [smoothForm_diagonal] at he
  refine ⟨?_, he.trans (smoothScalar_scalar_inner f w.1), ?_⟩
  · have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) f w.1
    simpa only [Real.inner_apply] using (integrableOn_univ.mp hi)
  · by_cases hw0 : ‖w.1‖ = 0
    · rw [hw0]
      exact div_nonneg (norm_nonneg _) lam.2.le
    have hle : lam.1 * ‖w.1‖ ^ 2 ≤ ‖f‖ * ‖w.1‖ := by
      calc
        _ ≤ _ + nu.1 * ‖w.2‖ ^ 2 := le_add_of_nonneg_right (mul_nonneg nu.2.le (sq_nonneg _))
        _ = inner ℝ f w.1 := he
        _ ≤ _ := real_inner_le_norm f w.1
    apply (le_div_iff₀ lam.2).2
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0))
    convert hle using 1
    ring

private theorem streamMultiplier_difference (h h' : SmoothStream d) (M : ℝ) (hM : 0 ≤ M)
    (hcoeff : ∀ (x : Vec d) (z : EVec d),
      ‖(WithLp.toLp 2 (matVecMul (h.1 x - h'.1 x) (WithLp.ofLp z)) : EVec d)‖ ≤ M * ‖z‖)
    (u : GradientL2 d) : ‖streamMultiplier h u - streamMultiplier h' u‖ ≤ M * ‖u‖ := by
  let A := fun x => h.1 x - h'.1 x
  have hA : Continuous A := h.2.1.continuous.sub h'.2.1.continuous
  have he : streamMultiplier h u - streamMultiplier h' u = matrixMultiplier A hA hM hcoeff u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (streamMultiplier h u) (streamMultiplier h' u),
      streamMultiplier_ae h u, streamMultiplier_ae h' u, matrixMultiplier_ae A hA hM hcoeff u]
      with x hsub hx hx' hA'
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hx, hx', hA']
    change _ = WithLp.toLp 2 (matVecMul (h.1 x - h'.1 x) (WithLp.ofLp (u x)))
    rw [sub_matVecMul, WithLp.toLp_sub]
  rw [he]
  exact matrixMultiplier_bound _ _ _ _ _

/-- Only the coefficient difference enters the energy estimate for the difference of solutions. -/
theorem isSmoothResolvent_coefficient_stability {d : ℕ} (h h' : SmoothStream d) (nu lam : PosReal)
    (f : WholeL2 d) (w w' : H1Pair d) (hw : IsSmoothResolvent h nu lam f w)
    (hw' : IsSmoothResolvent h' nu lam f w') (M : ℝ) (hM : 0 ≤ M)
    (hcoeff : ∀ (x : Vec d) (z : EVec d),
      ‖(WithLp.toLp 2 (matVecMul (h.1 x - h'.1 x) (WithLp.ofLp z)) : EVec d)‖ ≤ M * ‖z‖) :
    lam.1 * ‖w.1 - w'.1‖^2 + nu.1 * ‖w.2 - w'.2‖^2 ≤
      M * ‖w'.2‖ * ‖w.2 - w'.2‖ := by
  let t := graphOfPair w hw.1 - graphOfPair w' hw'.1
  have ht : graphPair t = w - w' := by
    rw [show t = graphOfPair w hw.1 - graphOfPair w' hw'.1 by rfl, map_sub,
      graphPair_graphOfPair, graphPair_graphOfPair]
  have hg := graphPair_gradient t
  rw [ht] at hg
  have he := smoothForm_eq_of_resolvent h nu lam f w (w - w') hw hg
  have he' := smoothForm_eq_of_resolvent h' nu lam f w' (w - w') hw' hg
  have hdiff : smoothForm h nu lam (w - w') (w - w') =
      inner ℝ (streamMultiplier h w'.2 - streamMultiplier h' w'.2) (w.2 - w'.2) := by
    have hlin := congrArg (fun L : H1Pair d →L[ℝ] ℝ => L (w - w'))
      (map_sub (smoothForm h nu lam) w w')
    rw [hlin, sub_apply, he, ← he', smoothForm_apply, smoothForm_apply, inner_sub_left]
    change _ = inner ℝ (streamMultiplier h w'.2) (w - w').2 -
      inner ℝ (streamMultiplier h' w'.2) (w - w').2
    ring
  rw [smoothForm_diagonal] at hdiff
  change lam.1 * ‖(w - w').1‖ ^ 2 + nu.1 * ‖(w - w').2‖ ^ 2 ≤ _
  rw [hdiff]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (streamMultiplier_difference h h' M hM hcoeff _) (norm_nonneg _))

/-- Entrywise uniform coefficient control implies the Euclidean operator estimate. -/
theorem isSmoothResolvent_elementwise_stability {d : ℕ} (h h' : SmoothStream d) (nu lam : PosReal)
    (f : WholeL2 d) (w w' : H1Pair d) (hw : IsSmoothResolvent h nu lam f w)
    (hw' : IsSmoothResolvent h' nu lam f w') (M : ℝ) (hM : 0 ≤ M)
    (hcoeff : ∀ x : Vec d, ‖h.1 x - h'.1 x‖ ≤ M) :
    lam.1 * ‖w.1 - w'.1‖^2 + nu.1 * ‖w.2 - w'.2‖^2 ≤
      ((d : ℝ) * M) * ‖w'.2‖ * ‖w.2 - w'.2‖ := by
  apply isSmoothResolvent_coefficient_stability h h' nu lam f w w' hw hw' ((d : ℝ) * M)
    (mul_nonneg (Nat.cast_nonneg _) hM)
  intro x z
  exact (smoothScalar_matVec_norm_le _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoeff x) (Nat.cast_nonneg _))
      (norm_nonneg _))

end

end SpontaneousStochasticity.Yaglom
