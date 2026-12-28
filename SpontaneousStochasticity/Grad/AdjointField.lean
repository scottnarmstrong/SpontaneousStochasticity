module

public import SpontaneousStochasticity.Blocks.FieldClass
import Mathlib.Probability.Independence.Basic

/-! # The adjoint preserves the stationary skew-field class -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions MeasureTheory ProbabilityTheory

variable {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem negField_measurable (X : Type*) :
    @Measurable (X → Mat d) (X → Mat d) MeasurableSpace.pi MeasurableSpace.pi
      (fun f x => -f x) := by
  let : MeasurableSpace (X → Mat d) := MeasurableSpace.pi
  exact measurable_pi_iff.mpr fun x => (measurable_pi_apply x).neg

private theorem skewSupNorm_neg (U : Set (Vec d)) (f : Vec d → Mat d) :
    Blocks.skewSupNorm U (fun x => -f x) = Blocks.skewSupNorm U f := by
  unfold Blocks.skewSupNorm
  congr 1
  funext x
  simp only [matrixOperatorNorm, map_neg, norm_neg]

theorem stationarySkewField_neg {κ : ShellSequence d → Vec d → Mat d}
    {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ) :
    Blocks.IsStationarySkewField P (fun ω x => -κ ω x) ρ := by
  obtain ⟨hm, hc, hskew, hs, hmoment, hneg, hiso, hind⟩ := hκ
  let neg (f : Vec d → Mat d) := fun x => -f x
  have hn : @Measurable _ _ MeasurableSpace.pi MeasurableSpace.pi neg :=
    negField_measurable _
  have hnκ := hn.comp hm
  refine ⟨hnκ, fun ω => (hc ω).neg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω x
    rw [Matrix.transpose_neg, hskew]
  · intro v ω x
    exact congrArg Neg.neg (hs v ω x)
  · intro p hp
    simp only [skewSupNorm_neg]
    exact hmoment p hp
  · simpa only [neg_neg] using hneg.symm
  · intro R hR
    let rot (ω : ShellSequence d) := fun x => R.transpose * κ ω (matVecMul R x) * R
    have hr : @Measurable _ _ _ MeasurableSpace.pi rot := by
      let : MeasurableSpace (Vec d → Mat d) := MeasurableSpace.pi
      refine measurable_pi_iff.mpr fun x => ?_
      exact ((continuous_const.mul continuous_id).mul continuous_const :
        Continuous (fun k : Mat d => R.transpose * k * R)).measurable.comp
          ((measurable_pi_apply (matVecMul R x)).comp hm)
    have h := congrArg (@Measure.map _ _ MeasurableSpace.pi MeasurableSpace.pi neg) (hiso R hR)
    change @Measure.map _ _ MeasurableSpace.pi MeasurableSpace.pi neg (@Measure.map _ _ _ MeasurableSpace.pi rot P.toMeasure) =
      @Measure.map _ _ MeasurableSpace.pi MeasurableSpace.pi neg (@Measure.map _ _ _ MeasurableSpace.pi κ P.toMeasure) at h
    rw [Measure.map_map hn hr, Measure.map_map hn hm] at h
    simpa only [Blocks.skewFieldLaw, Function.comp_def, neg, rot, mul_neg, neg_mul] using h
  · intro U V hU hV hsep
    let f (W : Set (Vec d)) (ω : ShellSequence d) (x : W) := κ ω x
    have hd : @IndepFun _ _ _ MeasurableSpace.pi MeasurableSpace.pi _
        (f U) (f V) P.toMeasure := hind U V hU hV hsep
    exact hd.comp (negField_measurable U) (negField_measurable V)

end SpontaneousStochasticity.Grad
