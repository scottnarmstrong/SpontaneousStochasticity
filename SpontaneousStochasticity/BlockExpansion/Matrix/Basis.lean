module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
import SpontaneousStochasticity.LocalBlock.TranslatedCellMatrix
import SpontaneousStochasticity.LocalBlock.MatrixPairing
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Resolvent.Energy
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Blocks.CutoffMoments
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderExcess

/-! # The cell matrix as a bilinear form on arbitrary slopes -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Matrix

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open Interfaces.Dirmean Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem transpose_coeff (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (ω : ShellSequence d) :
    (fun x => (coeff ν m false ω x).transpose) = coeff ν m true ω := by
  funext x
  simp only [coeff, signedSkew, Bool.false_eq_true, ite_false, ite_true,
    _root_.Matrix.transpose_add, _root_.Matrix.transpose_smul, _root_.Matrix.transpose_one,
    Blocks.retainedShellSum_skew]

theorem signed_skew (m : ℤ) (b : Bool) (ω : ShellSequence d) (x : Vec d) :
    matTranspose (signedSkew m b ω x) = -signedSkew m b ω x := by
  cases b <;> simp [matTranspose, signedSkew, Blocks.retainedShellSum_skew]

theorem elliptic (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (m j : ℤ)
    (y : Vec d) (ω : ShellSequence d) (b : Bool) :
    ∃ L, IsEllipticFieldOn ν.1 L (cube y j) (coeff ν m b ω) := by
  apply Resolvent.killed_exists_viscous_ellipticity (Resolvent.killed_openCube_domain y _)
    ν.2 (signed_skew m b ω)
  have hc := (Blocks.retainedShellSum_cutoff_isStationarySkewField hP m).2.1 ω
  cases b
  · exact hc.continuousOn
  · exact hc.neg.continuousOn

private theorem gradient_sum {Q : Set (Vec d)} {A : CoeffField d} {ν L : ℝ}
    (hν : 0 < ν) (ha : IsEllipticFieldOn ν L Q A)
    (k : CoeffField d) (hk : ∀ x, matTranspose (k x) = -k x)
    (hA : ∀ x, A x = ν • (1 : Mat d) + k x)
    {p : Vec d} {w : H1Function Q} (hw : isDirichletCellPotential Q A p w)
    {u : Fin d → H1Function Q} (hu : ∀ i, isDirichletCellPotential Q A (basisVec i) (u i)) :
    w.grad =ᵐ[volume.restrict Q] fun x => ∑ i, p i • (u i).grad x := by
  classical
  obtain ⟨⟨a, _, ha', W, _, hW⟩, hw'⟩ := hw
  choose b _ hb V _ hV using fun i => (hu i).1
  have hs (S : Finset (Fin d)) : ∃ U : H10Function Q,
      ∀ x, U.toH1Function.grad x = ∑ i ∈ S, p i • (V i).toH1Function.grad x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun x => Finset.sum_empty.symm⟩
    | insert i S hi ih =>
      obtain ⟨U, hU⟩ := ih
      refine ⟨p i • V i + U, fun x => ?_⟩
      rw [Finset.sum_insert hi, ← hU]
      rfl
  obtain ⟨U, hU⟩ := hs Finset.univ
  let T := W - U
  have hT (x : Vec d) :
      T.toH1Function.grad x = w.grad x - ∑ i, p i • (u i).grad x := by
    change W.toH1Function.grad x + (-1 : ℝ) • U.toH1Function.grad x = _
    rw [neg_one_smul, ← sub_eq_add_neg]
    simp only [hW, ha', hV, hb, smul_add, Finset.sum_add_distrib, hU,
      Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.sum_smul_basisVec, add_sub_add_left_eq_sub]
  let F : H1Function Q →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x in Q, vecDot (matVecMul (A x) (f.grad x)) (T.toH1Function.grad x)
    map_add' := by
      intro f g
      simp only [H1Function.add_grad, matVecMul_add, vecDot_add_left]
      exact integral_add
        (integrableOn_vecDot_of_memVectorL2
          (memVectorL2_matVecMul_of_isEllipticFieldOn ha f.grad_memVectorL2)
          T.toH1Function.grad_memVectorL2)
        (integrableOn_vecDot_of_memVectorL2
          (memVectorL2_matVecMul_of_isEllipticFieldOn ha g.grad_memVectorL2)
          T.toH1Function.grad_memVectorL2)
    map_smul' := by
      intro c f
      simp only [H1Function.smul_grad, matVecMul_smul, vecDot_smul_left, integral_const_mul,
        RingHom.id_apply, smul_eq_mul] }
  have hz (f : H1Function Q) (hf : IsDivFormWeakSolutionOn A Q f 0) : F f = 0 := by
    simpa only [F, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hf T
  have eq : F T.toH1Function = F (w - ∑ i, p i • u i) := by
    have hg (x : Vec d) (S : Finset (Fin d)) :
        (∑ i ∈ S, p i • u i).grad x = ∑ i ∈ S, p i • (u i).grad x := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih => simp only [Finset.sum_insert hi,
          H1Function.add_grad, H1Function.smul_grad, ih]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      simp only [H1Function.sub_grad, hg, hT]
  have hzero : F T.toH1Function = 0 := by
    rw [eq, map_sub, hz w hw', map_sum]
    simp only [map_smul, hz _ (hu _).2, smul_zero, Finset.sum_const_zero, sub_zero]
  have he := Resolvent.killedWeak_gradient_energy (nu := ν) (Q := Q)
    (Filter.Eventually.of_forall hk) T.toH1Function
  simp_rw [← hA] at he
  have hn : T.toH1Function.gradToHilbertVectorL2 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (he.symm.trans hzero)).resolve_left hν.ne'))
  have hh := T.toH1Function.coeFn_gradToHilbertVectorL2
  rw [hn] at hh
  filter_upwards [hh, Lp.coeFn_zero (HilbertVec d) 2 (volumeMeasureOn Q)] with x hx hx'
  apply sub_eq_zero.mp
  rw [← hT]
  exact congrArg HilbertVec.toVec (hx.symm.trans hx')

theorem raw_measurable [NeZero d] (m : ℤ) (ν s : Set.Ioi (0 : ℝ)) (B : ℝ)
    (χ : Vec d → ℝ) (hχ : isDirichletCellBump (m+0) B χ) (y : Vec d) :
    @Measurable _ _ (Shell.lowerSigma m (cube y (m+2))) _
      (fun ω => LocalBlock.localBlock_cellMatrix m 0 ν s B χ hχ (ShellField.translateSequence y ω)) := by
  have hh :=
    LocalBlock.localBlock_cellMatrix_indicator_translate_measurable m 0 ν s B χ hχ y
      Set.univ MeasurableSet.univ
  rw [Set.indicator_univ, add_zero m] at hh
  exact hh

/-- The basis formula of Proposition 5.3 holds on a single event for all slopes. -/
theorem bilinear [NeZero d] (hγ : 0 < γ) (hP : ShellLaw d γ cstar P)
    (m : ℤ) (ν s : Set.Ioi (0 : ℝ)) (B : ℝ)
    (χ : Vec d → ℝ) (hχ : isDirichletCellBump (m+0) B χ) (y : Vec d) :
    let M := fun ω => LocalBlock.localBlock_cellMatrix m 0 ν s B χ hχ (ShellField.translateSequence y ω)
    ∀ᵐ ω ∂P.toMeasure, ∀ (p q : Vec d) (u v : H1Function (cube y (m+2))),
      isDirichletCellPotential (cube y (m+2)) (coeff ν m false ω) p u →
      isDirichletCellPotential (cube y (m+2)) (coeff ν m true ω) q v →
      let f := fun x => χ (x - y) * vecDot (u.grad x) (v.grad x)
      IntegrableOn f (cube y m) ∧
        vecDot p (matVecMul (M ω) q) = (ν.1 / s.1) * volumeAverage (cube y m) f := by
  intro M
  have hfull : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  filter_upwards [hfull] with ω hω
  have hphys :=
    LocalBlock.localBlock_translatedCellMatrix_agree hγ m 0 ν s B χ hχ ⟨ω,hω⟩ y
  dsimp only at hphys
  rw [add_zero m] at hphys
  obtain ⟨a,b,ha,hb,hM⟩ := hphys
  have hA : (fun x => ν.1 • (1 : Mat d) + Algsuperdiff.Section3.Cutoff.cutoff m
      (Gauge.cutoffSampleOfOmegaReg hγ ⟨ω,hω⟩) x) = coeff ν m false ω := by
    funext x
    rw [← Blocks.retainedShellSum_eq_abk_cutoff]
    rfl
  rw [hA] at ha
  have heq (x : Vec d) := congrFun hA x
  simp_rw [heq] at hb
  rw [transpose_coeff] at hb
  have hsub : cube y m ⊆ cube y (m+2) := Dirmean.dirichlet_openCube_mono y (by omega)
  obtain ⟨K,hK⟩ := hχ.2.1.exists_bound_of_continuous hχ.1.continuous
  have hi (u v : H1Function (cube y (m+2))) :
      IntegrableOn (fun x => χ (x-y) * vecDot (u.grad x) (v.grad x)) (cube y m) :=
    ((integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 v.grad_memVectorL2).mono_set hsub).bdd_mul
      (hχ.1.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hK (x-y))
  intro p q u v hu hv f
  obtain ⟨_,h₁⟩ := elliptic hP ν m (m+2) y ω false
  obtain ⟨_,h₂⟩ := elliptic hP ν m (m+2) y ω true
  have hu' := gradient_sum ν.2 h₁ _ (signed_skew m false ω) (fun _ => rfl) hu ha
  have hv' := gradient_sum ν.2 h₂ _ (signed_skew m true ω) (fun _ => rfl) hv hb
  have he : M ω = fun i j => (ν.1 / s.1) * volumeAverage (cube y m)
      (fun x => χ (x-y) * vecDot ((a i).grad x) ((b j).grad x)) := funext fun i => funext (hM i)
  refine ⟨hi u v, ?_⟩
  rw [he, ← LocalBlock.localBlock_matrixPairing_eq (cube y m) p q (fun i => (a i).grad)
    (fun j => (b j).grad) (fun x => χ (x-y)) _ (fun i j => hi (a i) (b j))]
  unfold volumeAverage
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hu',
    ae_restrict_of_ae_restrict_of_subset hsub hv'] with x hx hy
  simp only [f, hx, hy]

end SpontaneousStochasticity.BlockExpansion.Matrix
