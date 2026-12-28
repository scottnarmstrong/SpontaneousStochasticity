module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import SpontaneousStochasticity.Statements.Defs.GaussianLaw
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
public import MarkovProcess.Examples.BrownianMotion
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Brownian motion in the shell coordinates

Use independent real Brownian paths, with time multiplied by `2σ`. The
increment variance in each coordinate is `2σ(t-s)`, as required for the
generator `σ Δ` in the constant-coefficient Dirichlet equation.
-/

public section

namespace SpontaneousStochasticity.Brown

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The variance rate corresponding to the generator `σ Δ`. -/
@[expose] def brownianVarianceRate (sigma : Set.Ioi (0 : ℝ)) : NNReal :=
  ⟨2 * sigma.1, mul_nonneg (by norm_num) sigma.property.le⟩

/-- Assemble the scaled real Brownian coordinate paths. -/
@[expose] def brownianCoordinatePath (sigma : Set.Ioi (0 : ℝ))
    (p : Fin d → ContinuousPath ℝ) : ContinuousPath (Vec d) where
  toFun t i := p i (brownianVarianceRate sigma * t)
  continuous_toFun := continuous_pi fun i =>
    (p i).continuous.comp (continuous_const.mul continuous_id)

theorem brownianCoordinatePath_continuous (sigma : Set.Ioi (0 : ℝ)) :
    Continuous (brownianCoordinatePath (d := d) sigma) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_pi fun i => Continuous.comp continuous_eval
    (((continuous_apply i).comp continuous_fst).prodMk (continuous_const.mul continuous_snd))

/-- The Brownian law started at `x` with diffusivity `σ`. -/
@[expose] noncomputable def brownianPathLaw (sigma : Set.Ioi (0 : ℝ)) (x : Vec d) : PathLaw d :=
  ⟨(Measure.pi fun i => brownianMotion (x i)).map (brownianCoordinatePath sigma),
    (Measure.isProbabilityMeasure_map_iff
      (brownianCoordinatePath_continuous sigma).measurable.aemeasurable).2 inferInstance⟩

/-- Brownian law at the deterministic effective diffusivity of scale `m`. -/
@[expose] noncomputable def homogenizedBrownianPathLaw {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (nu : Set.Ioi (0 : ℝ)) (x : Vec d) : PathLaw d :=
  brownianPathLaw (effectiveDiffusivity P hP m nu) x

/-- The time marginals are products of the real Gaussian marginals. -/
theorem brownianPathLaw_map_eval_pi (sigma : Set.Ioi (0 : ℝ)) (x : Vec d) (t : NNReal) :
    (brownianPathLaw sigma x).toMeasure.map (fun p => p t) =
      Measure.pi (fun i => gaussianReal (x i) (brownianVarianceRate sigma * t)) := by
  change ((Measure.pi fun i => brownianMotion (x i)).map
    (brownianCoordinatePath sigma)).map (fun p : ContinuousPath (Vec d) => p t) = _
  have hm : Measurable (fun p : ContinuousPath (Vec d) => p t) :=
    (ContinuousPath.continuous_eval t).measurable
  rw [Measure.map_map hm (brownianCoordinatePath_continuous sigma).measurable]
  change (Measure.pi fun i => brownianMotion (x i)).map
    (fun p i => p i (brownianVarianceRate sigma * t)) = _
  have hEval (i : Fin d) : Measurable (fun p : ContinuousPath ℝ => p (brownianVarianceRate sigma * t)) :=
    (ContinuousPath.continuous_eval _).measurable
  have hFinite (i : Fin d) : IsProbabilityMeasure ((brownianMotion (x i)).map
      (fun p => p (brownianVarianceRate sigma * t))) :=
    (Measure.isProbabilityMeasure_map_iff (hEval i).aemeasurable).2 inferInstance
  rw [Measure.pi_map_pi (fun i => (hEval i).aemeasurable)]
  simp_rw [brownianMotion_map_eval]

/-- Every increment has independent centered real Gaussian coordinates. -/
theorem brownianPathLaw_map_increment_pi (sigma : Set.Ioi (0 : ℝ)) (x : Vec d)
    (s t : NNReal) (hst : s ≤ t) :
    (brownianPathLaw sigma x).toMeasure.map (fun p => p t - p s) =
      Measure.pi (fun _ : Fin d => gaussianReal 0 (brownianVarianceRate sigma * (t - s))) := by
  change ((Measure.pi fun i => brownianMotion (x i)).map
    (brownianCoordinatePath sigma)).map (fun p : ContinuousPath (Vec d) => p t - p s) = _
  have hm : Measurable (fun p : ContinuousPath (Vec d) => p t - p s) :=
    ((ContinuousPath.continuous_eval t).sub (ContinuousPath.continuous_eval s)).measurable
  rw [Measure.map_map hm (brownianCoordinatePath_continuous sigma).measurable]
  change (Measure.pi fun i => brownianMotion (x i)).map
    (fun p i => p i (brownianVarianceRate sigma * t) - p i (brownianVarianceRate sigma * s)) = _
  have hEval : Measurable (fun p : ContinuousPath ℝ =>
      p (brownianVarianceRate sigma * t) - p (brownianVarianceRate sigma * s)) :=
    ((ContinuousPath.continuous_eval _).sub (ContinuousPath.continuous_eval _)).measurable
  have hFinite (i : Fin d) : IsProbabilityMeasure ((brownianMotion (x i)).map
      (fun p => p (brownianVarianceRate sigma * t) - p (brownianVarianceRate sigma * s))) :=
    (Measure.isProbabilityMeasure_map_iff hEval.aemeasurable).2 inferInstance
  rw [Measure.pi_map_pi (fun _ => hEval.aemeasurable)]
  have ht : brownianVarianceRate sigma * s ≤ brownianVarianceRate sigma * t :=
    mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ brownianVarianceRate sigma)
  simp_rw [brownianMotion_map_increment _ _ _ ht, mul_tsub]

/-- A product of real Gaussians of the same variance has scalar covariance. -/
theorem brownian_gaussianLaw_diagonal (x : Vec d) (v : NNReal)
    (hv : (Matrix.diagonal (fun _ : Fin d => (v : ℝ))).PosSemidef) :
    (gaussianLaw x (Matrix.diagonal (fun _ => (v : ℝ))) hv).toMeasure =
      Measure.pi (fun i => gaussianReal (x i) v) := by
  let mu := Measure.pi (fun i => gaussianReal (x i) v)
  have hc : Continuous (HilbertVec.ofVec : Vec d → HilbertVec d) := PiLp.continuous_toLp 2 _
  have hc' : Continuous (HilbertVec.toVec : HilbertVec d → Vec d) := PiLp.continuous_ofLp 2 _
  have h : mu.map HilbertVec.ofVec =
      multivariateGaussian (HilbertVec.ofVec x) (Matrix.diagonal (fun _ => (v : ℝ))) := by
    apply Measure.ext_of_charFun
    ext y
    rw [charFun_pi, charFun_multivariateGaussian hv]
    simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, Matrix.mulVec_diagonal,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_sub_distrib,
      Finset.sum_div, Finset.sum_mul, pow_two]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  change (multivariateGaussian (HilbertVec.ofVec x)
    (Matrix.diagonal (fun _ => (v : ℝ)))).map HilbertVec.toVec = mu
  rw [← h, Measure.map_map hc'.measurable hc.measurable]
  simp [Function.comp_def]

/-- At time `t` the Brownian law is Gaussian with mean its starting point
and covariance `2σt I`. -/
theorem brownianPathLaw_map_eval (sigma : Set.Ioi (0 : ℝ)) (x : Vec d) (t : NNReal) :
    let a := brownianVarianceRate sigma * t
    let V := Matrix.diagonal (fun _ : Fin d => (a : ℝ))
    let hV : V.PosSemidef := Matrix.PosSemidef.diagonal (fun _ => NNReal.coe_nonneg a)
    (brownianPathLaw sigma x).toMeasure.map (fun p => p t) = (gaussianLaw x V hV).toMeasure := by
  intro a V hV
  rw [brownian_gaussianLaw_diagonal x a hV]
  exact brownianPathLaw_map_eval_pi sigma x t

/-- The Brownian increment between `s` and `t` has covariance `2σ(t-s) I`. -/
theorem brownianPathLaw_map_increment (sigma : Set.Ioi (0 : ℝ)) (x : Vec d)
    (s t : NNReal) (hst : s ≤ t) :
    let a := brownianVarianceRate sigma * (t - s)
    let V := Matrix.diagonal (fun _ : Fin d => (a : ℝ))
    let hV : V.PosSemidef := Matrix.PosSemidef.diagonal (fun _ => NNReal.coe_nonneg a)
    (brownianPathLaw sigma x).toMeasure.map (fun p => p t - p s) =
      (gaussianLaw 0 V hV).toMeasure := by
  intro a V hV
  rw [brownian_gaussianLaw_diagonal 0 a hV]
  exact brownianPathLaw_map_increment_pi sigma x s t hst

end SpontaneousStochasticity.Brown
