module

public import SpontaneousStochasticity.Grad.SkewCoefficientLaw
import Homogenization.Probability.RegCoeffField.Laws
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Symmetries of the regular-field law

The evaluation law of a continuous sample path determines its compact-open
Borel law. This transfers signed-permutation and sign reversal invariance
to the regular coefficient law used by the annealed variational theory.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book MeasureTheory

local instance (d : ℕ) : SecondCountableTopology (Mat d) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem skewPath_measurableSpace_eq_comap :
    (inferInstance : MeasurableSpace C(Vec d, Mat d)) =
      (MeasurableSpace.pi : MeasurableSpace (Vec d → Mat d)).comap
        (fun k : C(Vec d, Mat d) => (k : Vec d → Mat d)) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  conv_rhs => rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, Function.comp_def]

private theorem map_skewPath_eq_of_map_eval_eq
    {μ ν : Measure C(Vec d, Mat d)}
    (h : @Measure.map _ _ _ MeasurableSpace.pi (fun k : C(Vec d, Mat d) => (k : Vec d → Mat d)) μ =
      @Measure.map _ _ _ MeasurableSpace.pi (fun k : C(Vec d, Mat d) => (k : Vec d → Mat d)) ν) :
    μ = ν := by
  let e (k : C(Vec d, Mat d)) : Vec d → Mat d := k
  have he : @Measurable _ _ _ MeasurableSpace.pi e := Measurable.of_comap_le skewPath_measurableSpace_eq_comap.ge
  ext s hs
  have hs' : MeasurableSet[(MeasurableSpace.pi : MeasurableSpace (Vec d → Mat d)).comap e] s :=
    skewPath_measurableSpace_eq_comap ▸ hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  have ht' := congrArg (fun m : @Measure (Vec d → Mat d) MeasurableSpace.pi => m t) h
  change (@Measure.map _ _ _ MeasurableSpace.pi e μ) t =
    (@Measure.map _ _ _ MeasurableSpace.pi e ν) t at ht'
  rwa [Measure.map_apply he ht, Measure.map_apply he ht] at ht'

private theorem law_skew_map_eq_of_eval_eq
    {f g : ShellSequence d → C(Vec d, Mat d)} (hf : Measurable f) (hg : Measurable g)
    (h : @Measure.map _ _ _ MeasurableSpace.pi (fun ω => (f ω : Vec d → Mat d)) P.toMeasure =
      @Measure.map _ _ _ MeasurableSpace.pi (fun ω => (g ω : Vec d → Mat d)) P.toMeasure) :
    Measure.map f P.toMeasure = Measure.map g P.toMeasure := by
  let e (k : C(Vec d, Mat d)) : Vec d → Mat d := k
  have he : @Measurable _ _ _ MeasurableSpace.pi e := Measurable.of_comap_le skewPath_measurableSpace_eq_comap.ge
  apply map_skewPath_eq_of_map_eval_eq
  rw [Measure.map_map he hf, Measure.map_map he hg]
  exact h

theorem shellSkewCoeffLaw_adjoint (ν : ℝ)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ) :
    Ch04.RestrictionAdjointInvariantLaw (shellSkewCoeffLaw P ν hκ) := by
  let f := shellSkewContinuous hκ.2.1
  let g (ω : ShellSequence d) : C(Vec d, Mat d) := ⟨fun x => -κ ω x, (hκ.2.1 ω).neg⟩
  have hf : Measurable f := measurable_shellSkewContinuous hκ
  have hg : Measurable g := ContinuousMap.measurable_iff_eval.2 fun x =>
    ((measurable_pi_apply x).comp hκ.1).neg
  have hfg : Measure.map g P.toMeasure = Measure.map f P.toMeasure :=
    law_skew_map_eq_of_eval_eq hg hf hκ.2.2.2.2.2.1
  have he : adjointReg ∘ (skewRegCoeff ν ∘ f) = skewRegCoeff ν ∘ g := by
    funext ω
    apply RegCoeffField.ext
    intro x
    change (ν • (1 : Mat d) + κ ω x).transpose = ν • (1 : Mat d) + -κ ω x
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hκ.2.2.1]
  change Measure.map adjointReg (Measure.map (skewRegCoeff ν ∘ f) P.toMeasure) =
    Measure.map (skewRegCoeff ν ∘ f) P.toMeasure
  rw [Measure.map_map measurable_adjointReg ((measurable_skewRegCoeff ν).comp hf), he,
    ← Measure.map_map (measurable_skewRegCoeff ν) hg, hfg, Measure.map_map (measurable_skewRegCoeff ν) hf]

theorem shellSkewCoeffLaw_isotropic (ν : ℝ)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ) :
    Ch04.RestrictionIsotropicLaw (shellSkewCoeffLaw P ν hκ) := by
  intro R hR
  let f := shellSkewContinuous hκ.2.1
  let g (ω : ShellSequence d) : C(Vec d, Mat d) :=
    ⟨fun x => R.transpose * κ ω (matVecMul R x) * R,
      (continuous_const.mul ((hκ.2.1 ω).comp (matContinuousLinearMap R).continuous)).mul continuous_const⟩
  have hf : Measurable f := measurable_shellSkewContinuous hκ
  have hg : Measurable g := ContinuousMap.measurable_iff_eval.2 fun x =>
    ((continuous_const.mul continuous_id).mul continuous_const : Continuous (fun k : Mat d => R.transpose * k * R)).measurable.comp
      ((measurable_pi_apply (matVecMul R x)).comp hκ.1)
  have hfg : Measure.map g P.toMeasure = Measure.map f P.toMeasure :=
    law_skew_map_eq_of_eval_eq hg hf (hκ.2.2.2.2.2.2.1 R hR)
  have he : rotateReg R hR ∘ (skewRegCoeff ν ∘ f) = skewRegCoeff ν ∘ g := by
    funext ω
    apply RegCoeffField.ext
    intro x
    change R.transpose * (ν • (1 : Mat d) + κ ω (matVecMul R x)) * R =
      ν • (1 : Mat d) + R.transpose * κ ω (matVecMul R x) * R
    rw [mul_add, add_mul, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc,
      show R.transpose * R = 1 from hR.transpose_mul_self]
  change Measure.map (rotateReg R hR) (Measure.map (skewRegCoeff ν ∘ f) P.toMeasure) =
    Measure.map (skewRegCoeff ν ∘ f) P.toMeasure
  rw [Measure.map_map (measurable_rotateReg R hR) ((measurable_skewRegCoeff ν).comp hf), he,
    ← Measure.map_map (measurable_skewRegCoeff ν) hg, hfg, Measure.map_map (measurable_skewRegCoeff ν) hf]

end SpontaneousStochasticity.Grad
