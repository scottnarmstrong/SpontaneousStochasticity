module

public import SpontaneousStochasticity.CutoffRegularity.Separation
public import Algsuperdiff.Section4.Support.ErrorAtoms
import Algsuperdiff.Section4.Provider.MinimalScale.ZScores

/-! # Literal separation tests and their almost-everywhere representatives

The source tests use coefficient defects at each sample. ABK Proposition 4.8
uses measurable representatives. The countable windows, centers and cutoff
indices allow the comparison on one full event.
-/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Algsuperdiff Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.MinimalScale
open Algsuperdiff.Section4.Provider.Regularity Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The good event with the actual annular defects in its third test. -/
@[expose] noncomputable def literalGoodEvent (M : ABKModel d) (k : ℤ)
    (s : {s : ℝ // 0 < s}) (ep : ℝ) : Set (Cutoff.CutoffSample d) := by
  letI : NeZero d := Algsuperdiff.Section3.Provider.Orlicz.neZero_of_model M
  exact eventG0 M (cgEllipLowerConstant d) k ∩
    eventG1 M k (s : ℝ) ((s : ℝ) * ep * Real.sqrt (Disorder.cstar M) * (Real.sqrt M.gamma)⁻¹) ∩
    {ω | ENNReal.ofReal (s : ℝ) *
      (∑' j : {j : ℤ // j ≤ k}, ∑' n : {n : ℤ // n ≤ j.1 - 1},
        ENNReal.ofReal (Real.rpow 3 (-(1 / 4 : ℝ) * (s : ℝ) * ((k - n.1 : ℤ) : ℝ))) *
          ⨆ v : ↥(latticeAnnulusSet d n.1 j.1 (j.1 - 1)),
            ENNReal.ofReal (annularErrorAtom M n.1 (s : ℝ)
              (Cutoff.translateCutoffSample (triadicLatticePoint n.1 v.1) ω) ^ 2)) ≤
      ENNReal.ofReal (ep ^ 2)}

/-- The supremum over finite cutoffs of the actual recentered defects. -/
@[expose] noncomputable def literalErrorSup (M : ABKModel d) (k : ℤ)
    (s : {s : ℝ // 0 < s}) (ω : Cutoff.CutoffSample d) : ℝ≥0∞ := by
  letI : NeZero d := Algsuperdiff.Section3.Provider.Orlicz.neZero_of_model M
  exact ⨆ L : {L : ℤ // k ≤ L}, ENNReal.ofReal (fluxCorrectedError M L.1 k (s : ℝ) ω)

/-- The two tests from ABK (4.34) and (4.35) evaluated on a single sample. -/
@[expose] def LiteralScaleWindows (M : ABKModel d) (delta : ℝ) (n m : ℤ)
    (ω : Cutoff.CutoffSample d) : Prop :=
  let s := (⟨stepOneSEighth, stepOneSEighth_pos⟩ : {s : ℝ // 0 < s})
  let shift (v : ↥(latticeCubeSet d (n - 1) m)) := triadicLatticePoint (n - 1) v.1
  let G (k : ℤ) (v : ↥(latticeCubeSet d (n - 1) m)) :=
    Cutoff.translateCutoffSample (shift v) ⁻¹' literalGoodEvent M k s (stepOneSEighth * Real.sqrt delta)
  let weight := (((m - n).toNat : ℝ≥0∞) + 1)⁻¹
  (⨆ v : ↥(latticeCubeSet d (n - 1) m), weight *
      ∑ k ∈ Finset.Icc n m, (G k v).indicator
        (fun j => literalErrorSup M k s (Cutoff.translateCutoffSample (shift v) j)) ω) ≤
    ENNReal.ofReal delta ∧
  (⨆ v : ↥(latticeCubeSet d (n - 1) m), weight *
      ∑ k ∈ Finset.Icc n m, (G k v)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω) ≤
    ENNReal.ofReal delta

/-- The source's separation depth, with the floor at one and with tests
evaluated literally even on null sets. -/
@[expose] noncomputable def literalSeparationDepth (M : ABKModel d) (delta : ℝ) (m : ℤ)
    (ω : Cutoff.CutoffSample d) : ℕ∞ :=
  max 1 (Probability.minimalScaleEN (fun l ω =>
    1 ≤ l ∧ ¬ LiteralScaleWindows M delta (m - (l : ℤ)) m ω) ω)

private theorem ae_translate_cutoff (M : ABKModel d) (z : Vec d) {p : Cutoff.CutoffSample d → Prop}
    (h : ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure, p ω) :
    ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure, p (Cutoff.translateCutoffSample z ω) := by
  apply ae_of_ae_map (Cutoff.measurable_translateCutoffSample z).aemeasurable
  rwa [Cutoff.map_translateCutoffSample_cutoffSampleLaw]

private theorem literalErrorSup_ae_eq (M : ABKModel d) (k : ℤ) (s : {s : ℝ // 0 < s}) :
    literalErrorSup M k s =ᵐ[(Cutoff.cutoffSampleLaw M).toMeasure]
      fluxCorrectedErrorObservableSup M k s := by
  filter_upwards [ae_forall_fluxCorrectedError_eq_representative M k s] with ω hω
  unfold literalErrorSup fluxCorrectedErrorObservableSup
  exact congrArg iSup (funext fun L => congrArg ENNReal.ofReal (hω L))

private theorem literalGoodEvent_ae_eq (M : ABKModel d) (k : ℤ) (s : {s : ℝ // 0 < s})
    (ep : ℝ) :
    ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure,
      (ω ∈ literalGoodEvent M k s ep) = (ω ∈ goodEventBase M (cgEllipLowerConstant d) k s ep) := by
  let : NeZero d := Algsuperdiff.Section3.Provider.Orlicz.neZero_of_model M
  have h : ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure,
      ∀ (n : ℤ) (v : Fin d → ℤ),
        annularErrorAtom M n (s : ℝ)
            (Cutoff.translateCutoffSample (triadicLatticePoint n v) ω) =
          annularErrorObservable M n s
            (Cutoff.translateCutoffSample (triadicLatticePoint n v) ω) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun v => ?_
    exact ae_translate_cutoff M _ (annularErrorAtom_ae_eq_annularErrorObservable M n s)
  filter_upwards [h] with ω hω
  unfold literalGoodEvent goodEventBase eventG2
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hω]

/-- At fixed parameters, all the literal windows agree simultaneously with
ABK's measurable windows, almost surely under the cutoff-sample law. -/
theorem literalScaleWindows_ae_eq (M : ABKModel d) (delta : ℝ) :
    ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure, ∀ n m : ℤ,
      LiteralScaleWindows M delta n m ω =
        GoodScaleWindows M stepOneSEighth delta stepOneSEighth_pos n m ω := by
  let s := (⟨stepOneSEighth, stepOneSEighth_pos⟩ : {s : ℝ // 0 < s})
  let ep := stepOneSEighth * Real.sqrt delta
  have hG : ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure,
      ∀ (n k : ℤ) (v : Fin d → ℤ),
        ((Cutoff.translateCutoffSample (triadicLatticePoint (n - 1) v) ω) ∈
          literalGoodEvent M k s ep) =
        (ω ∈ Frozen.Section4.goodEventAt M (cgEllipLowerConstant d) k
          (triadicLatticePoint (n - 1) v) s ep) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun v => ?_
    exact ae_translate_cutoff M _ (literalGoodEvent_ae_eq M k s ep)
  have hD : ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure,
      ∀ (n k : ℤ) (v : Fin d → ℤ),
        literalErrorSup M k s (Cutoff.translateCutoffSample (triadicLatticePoint (n - 1) v) ω) =
          fluxCorrectedErrorObservableSup M k s
            (Cutoff.translateCutoffSample (triadicLatticePoint (n - 1) v) ω) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun v => ?_
    exact ae_translate_cutoff M _ (literalErrorSup_ae_eq M k s)
  filter_upwards [hG, hD] with ω hGω hDω n m
  classical
  dsimp only [s, ep] at hGω hDω
  unfold LiteralScaleWindows GoodScaleWindows
  simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_preimage, hGω, hDω]

/-- The ABK-representative depth agrees almost everywhere with the literal
depth. The equality is at the level of depths, before taking tails. -/
theorem literalSeparationDepth_ae_eq (M : ABKModel d) (delta : ℝ) (m : ℤ) :
    literalSeparationDepth M delta m =ᵐ[(Cutoff.cutoffSampleLaw M).toMeasure]
      separationDepth M delta m := by
  filter_upwards [literalScaleWindows_ae_eq M delta] with ω hω
  unfold literalSeparationDepth separationDepth Probability.minimalScaleEN
  congr 1
  apply iSup_congr
  intro l
  have h : LiteralScaleWindows M delta (m - (l : ℤ)) m ω ↔
      ¬ (badCesaro M stepOneSEighth delta stepOneSEighth_pos m l ω ∨
         badDensity M stepOneSEighth delta stepOneSEighth_pos m l ω) := by
    rw [hω]
    simp only [not_or, badCesaro, badDensity, not_lt, cesaroScore_eq_iSup, densityScore_eq_iSup]
    rfl
  simp only [h, not_not]

end SpontaneousStochasticity.CutoffRegularity
