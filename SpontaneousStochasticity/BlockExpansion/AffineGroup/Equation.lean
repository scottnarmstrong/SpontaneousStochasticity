module

public import SpontaneousStochasticity.BlockExpansion.AffineGroup.Carrier
public import SpontaneousStochasticity.Blocks.CutoffMoments
import all SpontaneousStochasticity.LocalBlock.FinePairing
import SpontaneousStochasticity.Perturb.SkewDivergence
import SpontaneousStochasticity.Perturb.SmoothLoad
import Homogenization.Sobolev.W1p.BasicLemmas
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # The signed equation with the load pinned at the cube center -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.AffineGroup

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing
open Interfaces.Dirmean Interfaces.Blocksetup Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Provider.ExcessDecay

theorem increment_smooth (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (m h : ℤ) (ω : ShellSequence d) :
    ContDiff ℝ 2 (increment hP ν m h ω) ∧
      ∀ x, (increment hP ν m h ω x).transpose = -increment hP ν m h ω x := by
  refine ⟨(LocalBlock.localBlock_contDiff_increment ω (m+0) (m+h)).const_smul _, ?_⟩
  intro x
  unfold increment Blocks.normalizedUpperBlock
  rw [Matrix.transpose_smul, finiteShellIncrement_skew, smul_neg]

theorem continuous_recentered {U : Set (Vec d)} (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (m h : ℤ) (ω : ShellSequence d) (b : Bool)
    {f : Vec d → ℝ} {F : Vec d → Vec d} (hf : ContinuousOn f U)
    (hF : ContinuousOn F U) (z : Vec d) :
    ContinuousOn (recentered hP ν m h ω b f F z) U := by
  apply hF.add
  apply (continuousOn_const.mul (hf.sub continuousOn_const)).smul
  apply Continuous.continuousOn
  apply continuous_pi
  intro j
  refine continuous_finsetSum _ (fun i _ => ?_)
  have hH := (increment_smooth hP ν m h ω).1
  exact ((contDiff_pi.mp (contDiff_pi.mp hH i) j).continuous_fderiv (by norm_num)).clm_apply
    continuous_const

theorem cutoff_sum (hP : ShellLaw d γ cstar P) (hγ : 0 < γ) (ν : Set.Ioi (0 : ℝ))
    (m h : ℤ) (hh : 0 ≤ h) (ω : OmegaReg d γ) (b : Bool) (x : Vec d) :
    coeff ν (m+h) b ω.val x = coeff ν m b ω.val x +
      (orientation b * (effectiveDiffusivity P hP m ν : ℝ)) • increment hP ν m h ω.val x := by
  let s := (effectiveDiffusivity P hP m ν : ℝ)
  let a := Gauge.cutoffSampleOfOmegaReg hγ ω
  have hs : s ≠ 0 := (effectiveDiffusivity P hP m ν).2.ne'
  have he : s • increment hP ν m h ω.val x = finiteShellIncrement ω.val m (m+h) x := by
    unfold increment Blocks.normalizedUpperBlock
    rw [add_zero]
    exact smul_inv_smul₀ hs _
  have hsum : cutoff m a x + finiteShellIncrement ω.val m (m+h) x = cutoff (m+h) a x :=
    congrArg (fun f : RegCoeffField d => f x) (cutoff_add_finiteShellIncrement a (by omega : m ≤ m+h))
  rw [mul_smul, he]
  unfold coeff signedSkew
  rw [Blocks.retainedShellSum_eq_abk_cutoff hγ ω, Blocks.retainedShellSum_eq_abk_cutoff hγ ω]
  change _ + (if b then -cutoff (m+h) a x else cutoff (m+h) a x) = _
  rw [← hsum]
  cases b <;> simp only [orientation, Bool.false_eq_true, ite_false, ite_true, one_smul,
    neg_one_smul, a] <;> abel

private theorem pin {U : Set (Vec d)} (dom : IsOpenBoundedConvexDomain U)
    (A H : CoeffField d) (hA : Continuous A) (hH : ContDiff ℝ 2 H)
    (hsk : ∀ x, (H x).transpose = -H x) (c t : ℝ)
    (w : H1Function U) (F : Vec d → Vec d) (hc : ContinuousOn F (closure U))
    (hf : IsDivFormWeakSolutionOn (fun x => A x + t • H x) U w F) :
    IsDivFormWeakSolutionOn A U w
      (fun x => F x + (t * (w.toFun x - c)) • blockColumnDivergence H x) := by
  let : IsFiniteMeasure (volume.restrict U) := dom.isFiniteMeasure_restrict_volume
  have hm := dom.isOpen.measurableSet
  have hk := dom.isBoundedDomain.isBounded.isCompact_closure
  have hF : MemVectorL2 U F :=
    (Perturb.perturb_memLp_top_of_continuousOn_closure hm hk hc).mono_exponent le_top
  have hA' (i j : Fin d) : MemLpOn U ∞ (fun x => A x i j) :=
    Perturb.perturb_memLp_top_of_continuousOn_closure hm hk
      (((continuous_apply j).comp ((continuous_apply i).comp hA)).continuousOn)
  let W (i j : Fin d) : W1pFunction U ∞ :=
    W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain dom
      (((contDiff_pi.mp (contDiff_pi.mp hH i) j).const_smul t).of_le (by norm_num))
  have hw : ∀ᵐ x ∂volume.restrict U, matTranspose (fun i j => W i j x) =
      -(show Mat d from fun i j => W i j x) := Filter.Eventually.of_forall fun x => by
    change (t • H x).transpose = -(t • H x)
    rw [Matrix.transpose_smul, hsk, smul_neg]
  have hdiv (x : Vec d) : (fun j => ∑ i, (W i j).grad x i) = t • blockColumnDivergence H x := by
    funext j
    change (∑ i, (W i j).grad x i) = t • ∑ i, fderiv ℝ (fun y => H y i j) x (basisVec i)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change fderiv ℝ (t • fun y => H y i j) x (basisVec i) = _
    rw [fderiv_const_smul (((contDiff_pi.mp (contDiff_pi.mp hH i) j).differentiable
      (by norm_num)) x)]
    rfl
  have hh := (Perturb.perturb_skew_divergence dom.isOpen dom.isBoundedDomain.isBounded W hw
    c w A F hA' hF).mp hf
  simpa only [hdiv, smul_smul, mul_comm t] using hh

/-- On any contained cube the upper band can be moved to the load with
the solution pinned at the center, in either orientation. -/
theorem equation (hP : ShellLaw d γ cstar P) (hγ : 0 < γ) (ν : Set.Ioi (0 : ℝ))
    (m h : ℤ) (hh : 0 ≤ h) (ω : OmegaReg d γ) (b : Bool)
    {V : Set (Vec d)} (f : H1Function V) (F : Vec d → Vec d)
    (hc : ContinuousOn F (closure V)) (hf : IsDivFormWeakSolutionOn (coeff ν (m+h) b ω.val) V f F)
    (z : Vec d) (j : ℤ) (hU : cube z j ⊆ V) :
    let dom := Resolvent.killed_openCube_domain z ((3 : ℝ)^j)
    IsDivFormWeakSolutionOn (coeff ν m b ω.val) (cube z j) (f.restrict dom.isOpen hU)
      (recentered hP ν m h ω.val b f.toFun F z) := by
  intro dom
  have hH := increment_smooth hP ν m h ω.val
  have hA : Continuous (coeff ν m b ω.val) :=
    continuous_const.add (signedContinuous m b ω.val)
  refine pin dom _ _ hA hH.1 hH.2 (f.toFun z) (orientation b * (effectiveDiffusivity P hP m ν : ℝ))
    _ _ (hc.mono (closure_mono hU)) ?_
  rw [← funext (cutoff_sum hP hγ ν m h hh ω b)]
  exact isDivFormWeakSolutionOn_restrict dom.isOpen hU hf

end SpontaneousStochasticity.BlockExpansion.AffineGroup
