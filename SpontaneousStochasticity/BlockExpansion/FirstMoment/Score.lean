module

public import SpontaneousStochasticity.BlockExpansion.FirstMoment.Group
import SpontaneousStochasticity.Pairing.Characterization
import SpontaneousStochasticity.Blocks.CutoffMoments
import Algsuperdiff.Section5.Support.FieldSolutionMap

/-! # From simultaneous group bounds to the supremum defining the score -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.FirstMoment

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing PairingScaling
open Interfaces.Common Interfaces.Contract Interfaces.Dirmean Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem top_pair (hg : 0 < γ) (ω : OmegaReg d γ) (ν : Set.Ioi (0 : ℝ))
    (r : ℤ) (β t : ℝ) (adj : Bool) :
    let k := pairingLocalCutoffField r 0 ω.1
    ∀ u : LocalPairingSolution r β ν t (if adj then pairingAdjoint k else k),
      PairAt (coeff ν r adj ω.1) r β t u.1.1 u.1.2 := by
  intro k u
  obtain ⟨hc,hF,hb,hw⟩ := u.2
  refine ⟨hc,hF,hb.trans_lt ENNReal.one_lt_top, ?_⟩
  apply Algsuperdiff.Section5.Support.isDivFormWeakSolutionOn_congr_coeff
    (cube_open 0 (r+1)).measurableSet _ hw
  intro x hx
  have hx' := subset_closure hx
  have hk : k.1 ⟨x,hx'⟩ = Blocks.retainedShellSum r ∅ ∅ ω.1 x :=
    (pairingLocalCutoffField_apply_omegaReg hg r 0 ω ⟨x,hx'⟩).trans
      (Blocks.retainedShellSum_eq_abk_cutoff hg ω r x).symm
  unfold coeff signedSkew pairingSkewExtension
  rw [dite_eq_left hx']
  cases adj
  · exact congrArg (ν.1 • (1 : Mat d) + ·) hk
  · exact congrArg (ν.1 • (1 : Mat d) + ·) (congrArg Neg.neg hk)

variable {m h k l : ℤ} {I S : Finset (Vec d)} {G : Vec d → Finset (Vec d)}

/-- Exact partition identity for the chosen bump. -/
def Partition (m h : ℤ) (S : Finset (Vec d)) (χ : Vec d → ℝ) : Prop :=
  let V := cube (0 : Vec d) (m+h)
  ∀ f : Vec d → ℝ, IntegrableOn f V →
    volumeAverage V f = (3 : ℝ) ^ (-(d : ℤ) * h) *
      ∑ y ∈ S, volumeAverage (cube y m) (fun x => χ (x - y) * V.indicator f x)

private theorem regroup (hc : GroupCover m h k l I S G) (a : Vec d → ℝ) :
    ∑ y ∈ S, a y = ∑ x ∈ I, ∑ y ∈ G x, a y := by
  classical
  have he : S = I.biUnion G := Finset.ext fun y => (hc.2.2.2.1 y).trans
    Finset.mem_biUnion.symm
  rw [he, Finset.sum_biUnion]
  exact fun x hx y hy hxy => hc.2.2.1 x hx y hy hxy

private theorem partition_pair (hc : GroupCover m h k l I S G)
    {χ φ : Vec d → ℝ} (hp : Partition m h S χ)
    (hφ : IsLocalPairingTest (m+h) (cube 0 (m+h)) φ)
    (ν : Set.Ioi (0 : ℝ)) (s : ℝ) (u v : H1Function (cube (0 : Vec d) (m+h+1))) :
    ν.1 / s * volumeAverage (cube 0 (m+h)) (weighted φ u.grad v.grad) =
      (3 : ℝ) ^ (-(d : ℤ) * h) * ∑ x ∈ I, ∑ y ∈ G x, term ν m s χ φ u.grad v.grad y := by
  let V := cube (0 : Vec d) (m+h)
  let f := weighted φ u.grad v.grad
  have hf : IntegrableOn f V :=
    ((integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 v.grad_memVectorL2).mono_set
      (cube_mono 0 (by omega : m+h ≤ m+h+1))).bdd_mul hφ.1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using abs_test hφ x)
  have he : V.indicator f = f := by
    funext x
    by_cases hx : x ∈ V
    · exact Set.indicator_of_mem hx f
    rw [Set.indicator_of_notMem hx]
    have hz : φ x = 0 := by
      by_contra hn
      exact hx (hφ.2.2.1 (subset_tsupport _ hn))
    simp only [f, weighted, hz, zero_mul]
  rw [hp f hf, he, mul_left_comm, Finset.mul_sum, ← regroup hc]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  unfold term
  congr 2
  funext z
  exact (mul_assoc ..).symm

private theorem ratio_bound {a b s t w ν : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hn : 0 < ν) (hst : 1/2 ≤ t / s) (ha : |ν / s * a| ≤ w * b) :
    ν / t * |a| ≤ 2 * w * b := by
  rw [abs_mul, abs_of_pos (div_pos hn hs)] at ha
  have hb : 0 ≤ w*b := le_trans (by positivity) ha
  have hr : s / t ≤ 2 := (div_le_iff₀ ht).mpr (by linarith only [(le_div_iff₀ hs).mp hst])
  calc
    _ = s / t * (ν / s * |a|) := by field_simp
    _ ≤ 2 * (w * b) := (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ s/t)).trans
        (mul_le_mul_of_nonneg_right hr hb)
    _ = _ := (mul_assoc ..).symm

/-- The bound on a regular sample is independent of every test and pair. -/
theorem score_bound (hP : ShellLaw d γ cstar P) (hg : 0 < γ) (ω : OmegaReg d γ)
    (ν : Set.Ioi (0 : ℝ)) (R : ℝ) (hc : GroupCover m h k l I S G)
    {χ : Vec d → ℝ} (hp : Partition m h S χ)
    {b : Vec d → ℝ}
    (hst : 1/2 ≤ (effectiveDiffusivity P hP (m+h) ν : ℝ) / effectiveDiffusivity P hP m ν)
    (hb : ∀ x ∈ I, GroupBound ν m h ω.1 (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν)
      (effectiveDiffusivity P hP (m+h) ν) χ (G x) (b x)) :
    localPairingRandomScore hP R (m+h) ν 0 ω.1 ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ (-(d : ℤ) * h) * ∑ x ∈ I, b x) := by
  unfold localPairingRandomScore
  rw [localPairingScore_eq_iSup_ambient]
  refine iSup_le fun φ => iSup_le fun u => iSup_le fun v => ENNReal.ofReal_le_ofReal ?_
  apply ratio_bound (effectiveDiffusivity P hP m ν).2 (effectiveDiffusivity P hP (m+h) ν).2
    ν.2 hst
  have he := partition_pair hc hp φ.2 ν (effectiveDiffusivity P hP m ν) u.1.1 v.1.1
  refine (congrArg abs he).le.trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < (3 : ℝ) ^ (-(d : ℤ)*h))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun x hx => ?_)) (by positivity)
  exact hb x hx φ.1 u.1.1 v.1.1 u.1.2 v.1.2 φ.2 (top_pair hg ω ν _ _ _ false u)
    (top_pair hg ω ν _ _ _ true v) u.2.2.2.1 v.2.2.2.1

end SpontaneousStochasticity.BlockExpansion.FirstMoment
