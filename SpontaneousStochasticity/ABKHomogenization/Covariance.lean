module

public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.ABKHomogenization.CoarseScaling
import SpontaneousStochasticity.CoarseObservables.Model
import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Algsuperdiff.Section3.Provider.Homogenization.RelativeLimitLoadBridge
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.Closure.AnnealedLimitPassage
import Algsuperdiff.Section5.Support.DirichletSolvability
import Homogenization.CoarseGraining.OriginCubeOpenBridge

/-! # Exact scale covariance of the effective diffusivity

Dilation preserves the shell law and shifts the spatial side of the
variational problem. The amplitude change acts homogeneously on the
potential quadratic form, so the two annealed limits obey the same identity.
-/

public section

namespace SpontaneousStochasticity.ABKHomogenization

open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Homogenization
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.Closure
open Algsuperdiff.Section5.Support
open Homogenization Homogenization.Book MeasureTheory Filter
open SpontaneousStochasticity.CoarseObservables SpontaneousStochasticity.Gauge
open scoped Topology

noncomputable section

variable {d : ℕ} {gamma cstar : ℝ}

private theorem covariance_map_regular
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P) :
    Measure.map (Subtype.val : OmegaReg d gamma → ShellSequence d)
        (Measure.comap Subtype.val P.toMeasure) = P.toMeasure := by
  rw [map_comap_subtype_coe (Model.omegaReg_measurableSet gamma)]
  exact Measure.restrict_eq_self_of_ae_mem
    ((mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).2
      (Model.omegaReg_measure_eq_one P hP))

private theorem covariance_map_cutoff {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) (nu : {x : ℝ // 0 < x})
    (f : OmegaReg d gamma → CutoffSample d) (D : ShellSequence d → ShellSequence d)
    (hD : MeasurePreserving D P.toMeasure P.toMeasure)
    (hf : ∀ j, (f j).1 = D j.1) :
    let mu : Measure (OmegaReg d gamma) := Measure.comap Subtype.val P.toMeasure
    Measurable f ∧ Measure.map f mu = (cutoffSampleLaw (cutoffABKModel P hP nu)).toMeasure := by
  intro mu
  have he := MeasurableEmbedding.subtype_coe (measurableSet_lowerTailGoodSet d)
  have heq : (Subtype.val : CutoffSample d → ShellSequence d) ∘ f =
      D ∘ (Subtype.val : OmegaReg d gamma → ShellSequence d) := funext hf
  have hm := he.measurable_comp_iff.mp
    (heq ▸ hD.measurable.comp measurable_subtype_coe : Measurable (Subtype.val ∘ f))
  refine ⟨hm, ?_⟩
  have hmap : Measure.map (Subtype.val : CutoffSample d → ShellSequence d)
      (Measure.map f mu) = P.toMeasure := by
    calc
      _ = Measure.map ((Subtype.val : CutoffSample d → ShellSequence d) ∘ f) mu :=
        Measure.map_map he.measurable hm
      _ = Measure.map D (Measure.map (Subtype.val : OmegaReg d gamma → ShellSequence d) mu) := by
        rw [heq]
        exact (Measure.map_map hD.measurable measurable_subtype_coe).symm
      _ = P.toMeasure := by rw [covariance_map_regular P hP, hD.map_eq]
  have hmap' := hmap.trans (map_cutoffSampleLaw_val (cutoffABKModel P hP nu)).symm
  have hh := congrArg (Measure.comap (Subtype.val : CutoffSample d → ShellSequence d)) hmap'
  exact (he.comap_map _).symm.trans (hh.trans (he.comap_map _))

private theorem covariance_coefficient (hgamma : 0 < gamma) (m : ℤ)
    (nu : ℝ) (j : OmegaReg d gamma) :
    let t := (3 : ℝ) ^ (-gamma * (m : ℝ))
    (coefficientCutoff (t * nu) 0 (cutoffSampleOfOmegaReg hgamma (dilateOmegaReg m j))).toFun =
      fun x => t • (dilateReg (-m)
        (coefficientCutoff nu m (cutoffSampleOfOmegaReg hgamma j))) x := by
  intro t
  funext x
  rw [Ch04.dilateReg_toFun]
  change coefficientCutoff (t * nu) 0 (cutoffSampleOfOmegaReg hgamma (dilateOmegaReg m j)) x =
    t • coefficientCutoff nu m (cutoffSampleOfOmegaReg hgamma j) (Ch02.undilateVec (-m) x)
  rw [coefficientCutoff_apply, coefficientCutoff_apply, cutoff_dilate_omegaReg,
    zero_add, smul_add, smul_smul]
  simp only [Ch02.undilateVec, Ch02.triadicDilationFactor, zpow_neg,
    inv_inv]
  rfl

private theorem covariance_potential_quadratic
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (hgamma : 0 < gamma) (nu : {v : ℝ // 0 < v}) (m n : ℤ) (p : Vec d) :
    let t := (3 : ℝ) ^ (-gamma * (m : ℝ))
    let M := cutoffABKModel P hP nu
    let M' := cutoffABKModel P hP ⟨t * nu.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) nu.2⟩
    let q := fun (Q : TriadicCube d) (a : RegCoeffField d) =>
      blockVecDot (p, 0) (blockMatVecMul (coarseBlockMatrix (cubeSet Q) a.toFun) (p, 0))
    ∀ j : OmegaReg d gamma,
      q (originCube d n)
          (coefficientCutoff M'.nu 0 (cutoffSampleOfOmegaReg hgamma (dilateOmegaReg m j))) =
        t * q (originCube d (n + m)) (coefficientCutoff M.nu m (cutoffSampleOfOmegaReg hgamma j)) := by
  intro t M M' q j
  let : NeZero d := Algsuperdiff.Section3.Provider.Orlicz.neZero_of_model M
  let a := coefficientCutoff M.nu m (cutoffSampleOfOmegaReg hgamma j)
  let a' := coefficientCutoff M'.nu 0 (cutoffSampleOfOmegaReg hgamma (dilateOmegaReg m j))
  let Q := originCube d n
  let U := openCubeSet Q
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have he : a'.toFun = fun x => t • (dilateReg (-m) a) x :=
    covariance_coefficient hgamma m nu.1 j
  have he' : (fun x => t⁻¹ • a'.toFun x) = (dilateReg (-m) a).toFun := by
    rw [he]
    funext x
    exact (smul_smul _ _ _).trans (by rw [inv_mul_cancel₀ ht.ne', one_smul])
  obtain ⟨Lam, hEll⟩ := exists_isEllipticFieldOn_cutoff M' 0 n 0
    (cutoffSampleOfOmegaReg hgamma (dilateOmegaReg m j))
  rw [cubeSetAt_zero_eq_openCubeSet] at hEll
  have hscale := coarseBlockMatrix_potential_quadratic_smul (inv_pos.mpr ht)
    (isOpen_openCubeSet Q) (isBoundedDomain_openCubeSet Q) (Ch02.openCubeSet_nonempty Q) hEll p
  have hdilate := coarseBlockMatrix_cubeSet_dilateReg_of_aelocallyUniformlyElliptic
    (coefficientCutoff_aeLocallyUniformlyEllipticField M m (cutoffSampleOfOmegaReg hgamma j))
    (-m) Q
  have hQ : Ch02.dilateCube (- -m) Q = originCube d (n + m) := by
    rw [neg_neg]
    rfl
  change blockVecDot (p, 0)
    (blockMatVecMul (coarseBlockMatrix U (fun x => t⁻¹ • a'.toFun x)) (p, 0)) = _ at hscale
  rw [he', ← coarseBlockMatrix_cubeSet_originCube_eq_openCubeSet,
    hdilate, hQ, ← coarseBlockMatrix_cubeSet_originCube_eq_openCubeSet] at hscale
  change q (originCube d (n + m)) a = t⁻¹ * q Q a' at hscale
  rw [hscale, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

private theorem covariance_annealed_quadratic
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (hgamma : 0 < gamma) (nu : {v : ℝ // 0 < v}) (m n : ℤ) (p : Vec d) :
    let t := (3 : ℝ) ^ (-gamma * (m : ℝ))
    let M := cutoffABKModel P hP nu
    let M' := cutoffABKModel P hP ⟨t * nu.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) nu.2⟩
    let X : BlockVec d := (p, 0)
    blockVecDot X (blockMatVecMul (Ch04.annealedBlockMatrixAtScale (coefficientCutoffLaw M' 0) n) X) =
      t * blockVecDot X
        (blockMatVecMul (Ch04.annealedBlockMatrixAtScale (coefficientCutoffLaw M m) (n + m)) X) := by
  intro t M M' X
  rw [blockVecDot_annealedBlockMatrixAtScale_eq_integral_cutoffSampleLaw,
    blockVecDot_annealedBlockMatrixAtScale_eq_integral_cutoffSampleLaw]
  let mu : Measure (OmegaReg d gamma) := Measure.comap Subtype.val P.toMeasure
  let f := cutoffSampleOfOmegaReg (d := d) hgamma
  let g := f ∘ dilateOmegaReg m
  have hf := covariance_map_cutoff hP nu f id (MeasurePreserving.id _) (fun _ => rfl)
  have hg := covariance_map_cutoff hP (⟨M'.nu, M'.nu_pos⟩ : {v : ℝ // 0 < v}) g
    (Shell.dilate gamma m) (Shell.measurePreserving_dilate hP m) (fun _ => rfl)
  let q (l k : ℤ) (N : ABKModel d) (j : CutoffSample d) :=
    blockVecDot X (blockMatVecMul
      (coarseBlockMatrix (cubeSet (originCube d k)) (coefficientCutoff N.nu l j).toFun) X)
  have hq (l k : ℤ) (N : ABKModel d) :
      AEStronglyMeasurable (q l k N) (cutoffSampleLaw N).toMeasure := by
    exact (integrable_blockVecDot_coarseBlockMatrix N l (originCube d k) X X
      |>.comp_measurable (measurable_coefficientCutoff N.nu l)).aestronglyMeasurable
  have hfm : Measure.map f mu = (cutoffSampleLaw M).toMeasure := hf.2
  have hgm : Measure.map g mu = (cutoffSampleLaw M').toMeasure := hg.2
  change (∫ j, q 0 n M' j ∂(cutoffSampleLaw M').toMeasure) =
    t * ∫ j, q m (n + m) M j ∂(cutoffSampleLaw M).toMeasure
  have hqf : AEStronglyMeasurable (q m (n + m) M) (Measure.map f mu) := hfm.symm ▸ hq _ _ _
  have hqg : AEStronglyMeasurable (q 0 n M') (Measure.map g mu) := hgm.symm ▸ hq _ _ _
  rw [← hfm, ← hgm, integral_map hf.1.aemeasurable hqf, integral_map hg.1.aemeasurable hqg,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (covariance_potential_quadratic P hP hgamma nu m n p))

/-- The annealed-limit diffusivity has the exact covariance of the shell law. -/
theorem effectiveDiffusivity_scaling
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (nu : {v : ℝ // 0 < v}) :
    let nu' : {v : ℝ // 0 < v} := ⟨(3 : ℝ) ^ (-gamma * (m : ℝ)) * nu.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) nu.2⟩
    (effectiveDiffusivity P hP m nu : ℝ) =
      (3 : ℝ) ^ (gamma * (m : ℝ)) * (effectiveDiffusivity P hP 0 nu' : ℝ) := by
  intro nu'
  let M := cutoffABKModel P hP nu
  let M' := cutoffABKModel P hP nu'
  let t := (3 : ℝ) ^ (-gamma * (m : ℝ))
  have hd : 0 < d := Algsuperdiff.Section3.Provider.Orlicz.dim_pos_of_model M
  let p : Vec d := Pi.single ⟨0, hd⟩ 1
  let X : BlockVec d := (p, 0)
  have hp : vecNormSq p = 1 := by
    classical
    simp [p, vecNormSq, vecDot, Pi.single_apply]
  have hz : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
  let F (A : ABKModel d) (l k : ℤ) :=
    blockVecDot X (blockMatVecMul (Ch04.annealedBlockMatrixAtScale (coefficientCutoffLaw A l) k) X)
  have hlim (A : ABKModel d) (l : ℤ) :
      Tendsto (fun n : ℕ => F A l n) atTop (𝓝 (Annealed.sigmaBar A l : ℝ)) := by
    have h := tendsto_blockVecDot_annealedBlockMatrixAtScale A l X
    simpa only [F, X, annealedLimitBlock, blockVecDot_blockMatVecMul_blockDiag_smul_one,
      hp, hz, mul_one, mul_zero, add_zero] using h
  have hlim₀ : Tendsto (fun n : ℕ => F M' 0 ((n + (-m).toNat : ℕ) : ℤ)) atTop
      (𝓝 (Annealed.sigmaBar M' 0 : ℝ)) :=
    (tendsto_add_atTop_iff_nat (-m).toNat).mpr (hlim M' 0)
  have hlim₁ : Tendsto (fun n : ℕ => t * F M m ((n + m.toNat : ℕ) : ℤ)) atTop
      (𝓝 (t * (Annealed.sigmaBar M m : ℝ))) :=
    ((tendsto_add_atTop_iff_nat m.toNat).mpr (hlim M m)).const_mul t
  have hfun (n : ℕ) :
      F M' 0 ((n + (-m).toNat : ℕ) : ℤ) = t * F M m ((n + m.toNat : ℕ) : ℤ) := by
    have h := covariance_annealed_quadratic P hP M.shellPrefix.gamma_pos nu m
      ((n + (-m).toNat : ℕ) : ℤ) p
    have he : ((n + (-m).toNat : ℕ) : ℤ) + m = ((n + m.toNat : ℕ) : ℤ) := by omega
    rw [he] at h
    exact h
  rw [funext hfun] at hlim₀
  have he := tendsto_nhds_unique hlim₀ hlim₁
  rw [effectiveDiffusivity_eq_sigmaBar P hP m nu, effectiveDiffusivity_eq_sigmaBar P hP 0 nu', he,
    ← mul_assoc]
  have ht : (3 : ℝ) ^ (gamma * (m : ℝ)) * t = 1 := by
    dsimp only [t]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    rw [show gamma * (m : ℝ) + -gamma * (m : ℝ) = 0 by ring, Real.rpow_zero]
  rw [ht, one_mul]

end

end SpontaneousStochasticity.ABKHomogenization
