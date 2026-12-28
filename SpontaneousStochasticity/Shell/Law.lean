module

public import SpontaneousStochasticity.Shell.Actions
public import SpontaneousStochasticity.Shell.Restrictions
import SpontaneousStochasticity.Shell.SampleSpace
import SpontaneousStochasticity.Shell.WindowIndependence

/-! # Lemma 3.1: symmetries and independence of the shell law -/

public section

namespace SpontaneousStochasticity.Shell

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open MeasureTheory ProbabilityTheory

/-- Translations, triadic dilations and negation preserve the shell law.
The lower and upper shells are independent, and the lower shells have
finite-range dependence on every finite family of Borel windows. -/
theorem shell_law {d : ℕ} {gamma cstar : ℝ} (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) :
    (∀ v : Vec d, MeasurePreserving (ShellField.translateSequence v) P.toMeasure P.toMeasure ∧
      Function.Bijective (ShellField.translateSequence (d := d) v)) ∧
    (∀ l : ℤ, MeasurePreserving (dilate gamma l) P.toMeasure P.toMeasure ∧
      Function.Bijective (dilate (d := d) gamma l)) ∧
    (MeasurePreserving ShellField.negateSequence P.toMeasure P.toMeasure ∧
      Function.Bijective (ShellField.negateSequence (d := d))) ∧
    (∀ (l l' : ℤ) (j : ShellSequence d),
      dilate gamma l (dilate gamma l' j) = dilate gamma (l + l') j) ∧
    (∀ (v : Vec d) (l : ℤ) (j : ShellSequence d),
      dilate gamma l (ShellField.translateSequence ((3 : ℝ) ^ l • v) j) =
        ShellField.translateSequence v (dilate gamma l j)) ∧
    (∀ (v : Vec d) (j : ShellSequence d),
      ShellField.translateSequence v (ShellField.negateSequence j) =
        ShellField.negateSequence (ShellField.translateSequence v j)) ∧
    (∀ (l : ℤ) (j : ShellSequence d),
      dilate gamma l (ShellField.negateSequence j) = ShellField.negateSequence (dilate gamma l j)) ∧
    Measurable (fun p : ShellSequence d × Vec d => ShellField.translateSequence p.2 p.1) ∧
    ∀ r : ℤ, Indep (lowerSigma r (Set.univ : Set (Vec d))) (upperSigma r) P.toMeasure ∧
      ∀ (k : ℕ) (U : Fin k → Set (Vec d)), (∀ i, MeasurableSet (U i)) →
        (Pairwise fun i j =>
          ∀ ⦃x y⦄, x ∈ U i → y ∈ U j → Real.sqrt (d : ℝ) * (3 : ℝ) ^ r ≤ vecNorm (x - y)) →
        iIndep (fun i => lowerSigma r (U i)) P.toMeasure :=
  ⟨fun v => ⟨measurePreserving_translate hP v, bijective_translate v⟩,
    fun l => ⟨measurePreserving_dilate hP l, bijective_dilate gamma l⟩,
    ⟨measurePreserving_negate hP, bijective_negate⟩,
    dilate_dilate gamma, fun v l => dilate_translate gamma l v, translate_negate,
    dilate_negate gamma, measurable_translate_joint,
    fun r => ⟨indep_lowerSigma_upperSigma hP r, fun _ => iIndep_lowerSigma_of_separated hP r⟩⟩

end SpontaneousStochasticity.Shell
