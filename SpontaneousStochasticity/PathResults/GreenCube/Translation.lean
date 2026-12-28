module

public import SpontaneousStochasticity.PathResults.Interfaces.Cubes
import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.Gauge.Covariance
import Algsuperdiff.Section5.Support.Translation
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift

/-! # Transport of the all-load comparison under signed translations -/

public section

namespace SpontaneousStochasticity.PathResults.GreenCube

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Both choices of the sign preserve the law at each fixed center. -/
theorem signedShift_preserves (hP : ShellLaw d γ cstar P) (z : Vec d) (neg : Bool) :
    MeasurePreserving (signedShift z neg) P.toMeasure P.toMeasure := by
  cases neg
  · exact Shell.measurePreserving_translate hP z
  · exact (Shell.measurePreserving_negate hP).comp (Shell.measurePreserving_translate hP z)

private theorem cube_translate (z : Vec d) (r : ℝ) :
    openCube z r = translateSet z (openCube 0 r) := by
  ext x
  rw [mem_translateSet_iff_sub_mem]
  simp only [openCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
    Pi.sub_apply, Pi.zero_apply]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

private theorem load_translate {U : Set (Vec d)} {ν σ W : ℝ} {z : Vec d}
    {k b : CoeffField d} {c : Mat d} (hc : matTranspose c = -c)
    (he : ∀ x, b x = k (x + z) - c)
    (h : loadComparison U ν σ W b) :
    loadComparison (translateSet z U) ν σ W k := by
  intro g K hK hg u v hu hv
  have hm (x : Vec d) (hx : x ∈ U) : x + z ∈ translateSet z U := by
    rwa [mem_translateSet_iff_sub_mem, add_sub_cancel_right]
  have hg' (x : Vec d) (hx : x ∈ U) (y : Vec d) (hy : y ∈ U) :
      vecNorm (g (x + z) - g (y + z)) ≤ K * Real.sqrt (vecNorm (x - y)) := by
    simpa only [add_sub_add_right_eq_sub] using hg _ (hm x hx) _ (hm y hy)
  have hu' := isDivFormWeakSolutionOn_sub_const_of_skew hc
    ((isDivFormWeakSolutionOn_translateSet_iff z _ _ _).mp hu)
  have hv' := (isDivFormWeakSolutionOn_translateSet_iff z _ _ _).mp hv
  have hcoeff : (fun x => ν • (1 : Mat d) + k (x + z) - c) =
      fun x => ν • (1 : Mat d) + b x := by
    funext x
    rw [he, add_sub_assoc]
  rw [hcoeff] at hu'
  have hmeas := u.toH1Function.memL2.aestronglyMeasurable.sub
    v.toH1Function.memL2.aestronglyMeasurable
  refine (eLpNorm_comp_measurePreserving (p := ∞) hmeas
    (measurePreserving_addRight_restrict_translateSet z U)).symm.le.trans ?_
  exact h _ K hK hg' (H10Function.untranslate z u) (H10Function.untranslate z v) hu' hv'

/-- The anchoring constant cancels in the pulled-back weak equation for either sign. -/
theorem load_signedShift (hg : 0 < γ ∧ γ ≤ 1/32) (z : Vec d) (neg : Bool)
    (j : OmegaReg d γ) (hj : signedShift z neg j.1 ∈ OmegaReg d γ)
    {r ν σ W : ℝ}
    (h : loadComparison (openCube 0 r) ν σ W (anchoredStream hg ⟨_, hj⟩)) :
    loadComparison (openCube z r) ν σ W
      (if neg then -anchoredStream hg j else anchoredStream hg j) := by
  rw [cube_translate]
  let c : Mat d := ∑' n : ℕ, (j.1 ((n : ℤ) + 1) z - j.1 ((n : ℤ) + 1) 0)
  obtain ⟨hc, ht⟩ := Gauge.anchoredStream_translate_omegaReg hg j z
  cases neg
  · exact load_translate hc ht h
  · refine load_translate (c := -c) ?_ ?_ h
    · change (-c).transpose = - -c
      rw [Matrix.transpose_neg]
      exact congrArg Neg.neg hc
    · intro x
      change anchoredStream hg (Gauge.negateOmegaReg (Gauge.translateOmegaReg z j)) x =
        -anchoredStream hg j (x + z) - -c
      rw [Gauge.anchoredStream_negate_omegaReg, ht, neg_sub_neg, neg_sub]

end SpontaneousStochasticity.PathResults.GreenCube
