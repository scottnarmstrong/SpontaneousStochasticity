module

public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.SignInvariant
import SpontaneousStochasticity.Model.OmegaReg.Scaling
import Algsuperdiff.Section3.Cutoff.Symmetry
import Mathlib.Probability.Independence.InfinitePi

/-! # Triadic dilations, translations and sign changes on shell sequences -/

public section

namespace SpontaneousStochasticity.Shell

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization MeasureTheory ProbabilityTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- J0 on the canonical sequence carrier. -/
theorem marginal_scaling (hP : ShellLaw d gamma cstar P) (n : ℤ) :
    ShellField.shellMarginalLaw P n =
      (ShellField.zeroShellLaw P).map (ShellField.triadicScale gamma n) := by
  obtain ⟨h, _, _, _, _⟩ := hP
  exact h.marginal_scaling n

/-- View the sample from triadic scale `3 ^ l`. -/
@[expose] noncomputable def dilate (gamma : ℝ) (l : ℤ) (j : ShellSequence d) :
    ShellSequence d :=
  fun n => ShellField.triadicScale gamma (-l) (j (n + l))

theorem dilate_apply (gamma : ℝ) (l : ℤ) (j : ShellSequence d) (n : ℤ) (x : Vec d) :
    dilate gamma l j n x = (3 : ℝ) ^ (-gamma * (l : ℝ)) • j (n + l) ((3 : ℝ) ^ l • x) := by
  rw [dilate, ShellField.triadicScale_apply, Int.cast_neg, mul_neg, neg_mul,
    zpow_neg, inv_inv]
  rfl

theorem measurable_dilate (gamma : ℝ) (l : ℤ) : Measurable (dilate (d := d) gamma l) :=
  Measurable.of_eval fun n =>
    (ShellField.measurable_triadicScale gamma (-l)).comp
      (ShellField.measurable_shellCoordinate (n + l))

theorem dilate_zero (gamma : ℝ) (j : ShellSequence d) : dilate gamma 0 j = j := by
  funext n
  simp only [dilate, neg_zero, add_zero, Model.omegaReg_triadicScale_zero]

theorem dilate_dilate (gamma : ℝ) (l l' : ℤ) (j : ShellSequence d) :
    dilate gamma l (dilate gamma l' j) = dilate gamma (l + l') j := by
  funext n
  simp only [dilate, Model.omegaReg_triadicScale_add, neg_add, add_assoc]

theorem dilate_translate (gamma : ℝ) (l : ℤ) (v : Vec d) (j : ShellSequence d) :
    dilate gamma l (ShellField.translateSequence ((3 : ℝ) ^ l • v) j) =
      ShellField.translateSequence v (dilate gamma l j) := by
  funext n
  change ShellField.triadicScale gamma (-l) (ShellField.translate ((3 : ℝ) ^ l • v) (j (n + l))) =
    ShellField.translate v (ShellField.triadicScale gamma (-l) (j (n + l)))
  rw [Cutoff.triadicScale_translate, zpow_neg, inv_inv]

theorem translate_negate (v : Vec d) (j : ShellSequence d) :
    ShellField.translateSequence v (ShellField.negateSequence j) =
      ShellField.negateSequence (ShellField.translateSequence v j) := by
  funext n
  apply ShellField.ext
  intro x
  simp only [ShellField.translateSequence_apply, ShellField.negateSequence_apply,
    ShellField.translate_apply, ShellField.negate_apply]

theorem dilate_negate (gamma : ℝ) (l : ℤ) (j : ShellSequence d) :
    dilate gamma l (ShellField.negateSequence j) = ShellField.negateSequence (dilate gamma l j) := by
  funext n
  apply ShellField.ext
  intro x
  simp only [dilate, ShellField.negateSequence_apply, ShellField.triadicScale_apply,
    ShellField.negate_apply, smul_neg]

private theorem translate_leftInverse (v : Vec d) :
    Function.LeftInverse (ShellField.translateSequence (-v))
      (ShellField.translateSequence (d := d) v) := by
  intro j
  funext n
  apply ShellField.ext
  intro x
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc,
    neg_add_cancel, add_zero]

theorem bijective_translate (v : Vec d) :
    Function.Bijective (ShellField.translateSequence (d := d) v) := by
  refine ⟨(translate_leftInverse v).injective, ?_⟩
  exact (show Function.LeftInverse (ShellField.translateSequence v)
      (ShellField.translateSequence (-v)) by
    simpa only [neg_neg] using (translate_leftInverse (d := d) (-v))).surjective

private theorem dilate_leftInverse (gamma : ℝ) (l : ℤ) :
    Function.LeftInverse (dilate gamma (-l)) (dilate (d := d) gamma l) := by
  intro j
  rw [dilate_dilate, neg_add_cancel, dilate_zero]

theorem bijective_dilate (gamma : ℝ) (l : ℤ) : Function.Bijective (dilate (d := d) gamma l) := by
  refine ⟨(dilate_leftInverse gamma l).injective, ?_⟩
  exact (show Function.LeftInverse (dilate gamma l) (dilate (d := d) gamma (-l)) by
    simpa only [neg_neg] using (dilate_leftInverse gamma (-l))).surjective

theorem bijective_negate : Function.Bijective (ShellField.negateSequence (d := d)) := by
  apply Function.Involutive.bijective
  intro j
  funext n
  apply ShellField.ext
  intro x
  simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]

theorem measurePreserving_translate (hP : ShellLaw d gamma cstar P) (v : Vec d) :
    MeasurePreserving (ShellField.translateSequence v) P.toMeasure P.toMeasure := by
  obtain ⟨h, j1, j2, j3, j4, _⟩ := hP
  let M : ABKModel d := ⟨1, zero_lt_one, gamma, P, h, j1, j2, j3, j4⟩
  exact ⟨ShellField.measurable_translateSequence v, Cutoff.sequenceLaw_stationary M v⟩

theorem measurePreserving_negate (hP : ShellLaw d gamma cstar P) :
    MeasurePreserving ShellField.negateSequence P.toMeasure P.toMeasure := by
  obtain ⟨_, _, _, j3, _, _⟩ := hP
  exact ⟨ShellField.measurable_negateSequence, congrArg ProbabilityMeasure.toMeasure j3.negation⟩

private theorem dilate_marginal (hP : ShellLaw d gamma cstar P) (l n : ℤ) :
    Measure.map (fun j => dilate gamma l j n) P.toMeasure =
      (ShellField.shellMarginalLaw P n).toMeasure := by
  change Measure.map (ShellField.triadicScale gamma (-l) ∘ fun j => j (n + l)) P.toMeasure = _
  rw [← Measure.map_map (ShellField.measurable_triadicScale gamma (-l))
    (ShellField.measurable_shellCoordinate (n + l))]
  change Measure.map (ShellField.triadicScale gamma (-l))
    (ShellField.shellMarginalLaw P (n + l)).toMeasure = _
  rw [marginal_scaling hP (n + l), marginal_scaling hP n]
  change Measure.map (ShellField.triadicScale gamma (-l))
    (Measure.map (ShellField.triadicScale gamma (n + l)) (ShellField.zeroShellLaw P).toMeasure) = _
  rw [Measure.map_map (ShellField.measurable_triadicScale gamma (-l))
    (ShellField.measurable_triadicScale gamma (n + l))]
  congr 1
  funext j
  simp only [Function.comp_apply, Model.omegaReg_triadicScale_add]
  congr 1
  omega

theorem measurePreserving_dilate (hP : ShellLaw d gamma cstar P) (l : ℤ) :
    MeasurePreserving (dilate gamma l) P.toMeasure P.toMeasure := by
  refine ⟨measurable_dilate gamma l, ?_⟩
  have hm := dilate_marginal hP l
  obtain ⟨h, _, _, _, _⟩ := hP
  have hreindex := h.independent.precomp (g := fun n : ℤ => n + l) (add_left_injective l)
  have hind : iIndepFun (fun n (j : ShellSequence d) => dilate gamma l j n) P.toMeasure :=
    hreindex.comp (fun _ => ShellField.triadicScale gamma (-l))
      (fun _ => ShellField.measurable_triadicScale gamma (-l))
  calc
    _ = Measure.infinitePi (fun n => Measure.map (fun j => dilate gamma l j n) P.toMeasure) :=
      hind.map_fun_eq_infinitePi_map (fun n => (measurable_pi_apply n).comp (measurable_dilate gamma l))
    _ = Measure.infinitePi (fun n => Measure.map (fun j : ShellSequence d => j n) P.toMeasure) :=
      congrArg Measure.infinitePi (funext hm)
    _ = P.toMeasure := by
      have he := h.independent.map_fun_eq_infinitePi_map ShellField.measurable_shellCoordinate
      change Measure.map id P.toMeasure = _ at he
      rw [Measure.map_id] at he
      exact he.symm

/-- A sign-invariant sample event is fixed by the negation preimage. -/
theorem negate_preimage_of_signInvariant {A : Set (ShellSequence d)} (hA : SignInvariant A) :
    ShellField.negateSequence ⁻¹' A = A :=
  Set.ext hA

end SpontaneousStochasticity.Shell
