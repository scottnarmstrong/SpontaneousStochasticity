module

public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
public import Algsuperdiff.Section4.Provider.Regularity.RootAssemblyParameters
import Algsuperdiff.Section4.Provider.MinimalScale.ZScores

/-! # The least literal depth and its common signed windows -/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Algsuperdiff Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.Regularity Homogenization MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The literal separation depth is the least positive extended natural
past which every finite window passes the two source tests. -/
theorem literalSeparationDepth_le_iff (M : ABKModel d) (delta : ℝ) (m : ℤ)
    (j : Cutoff.CutoffSample d) (Z : ℕ∞) :
    literalSeparationDepth M delta m j ≤ Z ↔
      1 ≤ Z ∧ ∀ l : ℕ, 1 ≤ l → Z ≤ (l : ℕ∞) →
        LiteralScaleWindows M delta (m - (l : ℤ)) m j := by
  simp only [literalSeparationDepth, max_le_iff]
  constructor
  · rintro ⟨hpos, hdepth⟩
    refine ⟨hpos, fun l hl hZ => of_not_not fun hbad => ?_⟩
    exact Probability.minimalScaleEN_not_bad_of_le (hdepth.trans hZ) ⟨hl, hbad⟩
  · rintro ⟨hpos, htests⟩
    refine ⟨hpos, ?_⟩
    unfold Probability.minimalScaleEN
    refine iSup₂_le fun l hbad => ?_
    by_contra! h
    obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h)
    have hKl : Z ≤ (l : ℕ∞) := by
      rw [← hK, Nat.cast_le]
      rw [← hK, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_lt] at h
      omega
    exact hbad.2 (htests l hbad.1 hKl)

/-- The literal depth is almost surely at most an ABK separation witness
with the floor at one. -/
theorem literalSeparationDepth_ae_le_of_windows (M : ABKModel d) (delta : ℝ) (m : ℤ)
    (Z : Cutoff.CutoffSample d → ℕ∞)
    (hZ : ∀ᵐ j ∂(Cutoff.cutoffSampleLaw M).toMeasure,
      ∀ n : ℤ, n ≤ m → Z j ≤ ((m - n).toNat : ℕ∞) →
        GoodScaleWindows M stepOneSEighth delta stepOneSEighth_pos n m j) :
    ∀ᵐ j ∂(Cutoff.cutoffSampleLaw M).toMeasure,
      literalSeparationDepth M delta m j ≤ max 1 (Z j) := by
  filter_upwards [literalSeparationDepth_ae_eq M delta m, hZ] with j hj hwin
  rw [hj]
  exact separationDepth_le_of_windows M delta m j hwin

/-- On the finite-depth event all the signed, translated samples are regular. -/
theorem literal_signed_translate_mem_omegaReg (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (m : ℤ)
    (y : Vec d) (j : ShellSequence d) (hj : j ∈ literalCutoffDepthEvent hP nu C1 alpha m y)
    (sign : Bool) :
    (if sign then ShellField.translateSequence y j
      else ShellField.negateSequence (ShellField.translateSequence y j)) ∈ OmegaReg d gamma := by
  classical
  have hpos := hj.1
  have hneg := hj.2
  cases sign
  · simp only [Bool.false_eq_true, ite_false]
    by_contra hb
    rw [literalOneSignDepth, dite_eq_right hb] at hneg
    exact (lt_irrefl _ hneg)
  · simp only [ite_true]
    by_contra hb
    rw [literalOneSignDepth, dite_eq_right hb] at hpos
    exact (lt_irrefl _ hpos)

/-- The common depth dominates each literal signed depth, including the
offset that pays for the excess-decay and nearby-good-scale steps. -/
theorem literal_signed_minimalScaleX_le_cutoffDepth (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (kC : ℕ) (m : ℤ)
    (y : Vec d) (j : ShellSequence d) (hj : j ∈ literalCutoffDepthEvent hP nu C1 alpha m y)
    (sign : Bool) :
    let j' := ShellField.translateSequence y j
    minimalScaleX (literalOneSignDepth hP nu C1 alpha m) kC
        (if sign then j' else ShellField.negateSequence j') ≤
      (literalCutoffDepth hP nu C1 alpha kC m y j : ℕ∞) := by
  classical
  let j' := ShellField.translateSequence y j
  let Z := literalOneSignDepth hP nu C1 alpha m
  let a := Z j'
  let b := Z (ShellField.negateSequence j')
  have hfin : a < ⊤ ∧ b < ⊤ := hj
  change minimalScaleX Z kC (if sign then j' else ShellField.negateSequence j') ≤
    ((if a < ⊤ ∧ b < ⊤ then max a.toNat b.toNat + kC + 3 else kC + 3 : ℕ) : ℕ∞)
  rw [ite_eq_left hfin, minimalScaleX_eq_add_cast]
  have ha := ENat.natCast_toNat_eq_self.2 (ne_of_lt hfin.1)
  have hb := ENat.natCast_toNat_eq_self.2 (ne_of_lt hfin.2)
  cases sign
  · change b + ((kC + 3 : ℕ) : ℕ∞) ≤ _
    rw [← hb, ← Nat.cast_add, Nat.cast_le]
    simpa only [Nat.add_assoc, ENat.toNat_natCast] using
      Nat.add_le_add_right (le_max_right a.toNat b.toNat) (kC + 3)
  · change a + ((kC + 3 : ℕ) : ℕ∞) ≤ _
    rw [← ha, ← Nat.cast_add, Nat.cast_le]
    simpa only [Nat.add_assoc, ENat.toNat_natCast] using
      Nat.add_le_add_right (le_max_left a.toNat b.toNat) (kC + 3)

/-- Every signed window below the paper's depth passes both literal tests
at every sample of the specified event. -/
theorem literalCutoffDepth_windows (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (kC : ℕ) (hkC : 11 ≤ kC) (m n : ℤ)
    (y : Vec d) (j : ShellSequence d) (hj : j ∈ literalCutoffDepthEvent hP nu C1 alpha m y)
    (hn : n ≤ m - (literalCutoffDepth hP nu C1 alpha kC m y j : ℤ)) (sign : Bool) :
    let M := CoarseObservables.cutoffABKModel P hP nu
    let j' := if sign then ShellField.translateSequence y j
      else ShellField.negateSequence (ShellField.translateSequence y j)
    LiteralScaleWindows M (stepOneDelta C1 alpha) n m
      (Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos
        ⟨j', literal_signed_translate_mem_omegaReg hP nu C1 alpha m y j hj sign⟩) := by
  intro M j'
  let ω := Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos
    ⟨j', literal_signed_translate_mem_omegaReg hP nu C1 alpha m y j hj sign⟩
  let Z := literalSeparationDepth M (stepOneDelta C1 alpha) m
  have hdom := literal_signed_minimalScaleX_le_cutoffDepth hP nu C1 alpha kC m y j hj sign
  have hZ : literalOneSignDepth hP nu C1 alpha m j' = Z ω := by
    rw [literalOneSignDepth,
      dite_eq_left (literal_signed_translate_mem_omegaReg hP nu C1 alpha m y j hj sign)]
  have hX : minimalScaleX Z kC ω ≤ ((m - n).toNat : ℕ∞) := by
    have hDepth : literalCutoffDepth hP nu C1 alpha kC m y j ≤ (m - n).toNat := by omega
    change minimalScaleX (literalOneSignDepth hP nu C1 alpha m) kC j' ≤ _ at hdom
    rw [minimalScaleX_eq_add_cast, hZ] at hdom
    rw [minimalScaleX_eq_add_cast]
    exact hdom.trans (Nat.cast_le.mpr hDepth)
  have hZh := (literalSeparationDepth_le_iff M (stepOneDelta C1 alpha) m ω _).1 le_rfl
  have hlen : 1 ≤ (m - n).toNat := by
    have := fourteen_le_window Z hkC ω hX
    omega
  have htest := hZh.2 (m - n).toNat hlen ((le_minimalScaleX Z kC ω).trans hX)
  rwa [Algsuperdiff.Section4.Provider.MinimalScale.sub_toNat_sub_cancel (by omega : n ≤ m)] at htest

end SpontaneousStochasticity.CutoffRegularity
