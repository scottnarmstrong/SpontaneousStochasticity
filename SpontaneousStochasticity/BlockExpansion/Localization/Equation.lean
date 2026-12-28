module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
public import Algsuperdiff.Section3.Cutoff.Finite
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Perturb.SkewDivergence
import SpontaneousStochasticity.Perturb.SmoothLoad
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Homogenization.Sobolev.W1p.BasicLemmas
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import all SpontaneousStochasticity.LocalBlock.FinePairing

/-! # The weak equation on a subcube with the load pinned at its center -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Localization

open MeasureTheory Homogenization Pairing Interfaces.Blocksetup
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem transfer {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (A H : CoeffField d) (hA : ∀ i j, MemLpOn U ∞ (fun x => A x i j))
    (hH : ContDiff ℝ 2 H) (hk : ∀ x, (H x).transpose = -H x)
    (a c : ℝ) (u : H1Function U) (F : Vec d → Vec d) (hF : MemVectorL2 U F)
    (he : IsDivFormWeakSolutionOn (fun x => A x + a • H x) U u F) :
    IsDivFormWeakSolutionOn A U u
      (fun x => F x + (a * (u x - c)) • blockColumnDivergence H x) := by
  let W (i j : Fin d) : W1pFunction U ∞ :=
    W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain hU
      ((contDiff_pi.mp (contDiff_pi.mp hH i) j).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
        |>.const_smul a)
  have hW : ∀ᵐ x ∂volume.restrict U, matTranspose (fun i j => W i j x) =
      -(show Mat d from fun i j => W i j x) := by
    refine Filter.Eventually.of_forall fun x => ?_
    change (a • H x).transpose = -(a • H x)
    rw [Matrix.transpose_smul, hk, smul_neg]
  have hdiv (x : Vec d) : (fun j => ∑ i, (W i j).grad x i) = a • blockColumnDivergence H x := by
    funext j
    change (∑ i, (W i j).grad x i) =
      a * ∑ i, fderiv ℝ (fun y => H y i j) x (basisVec i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change fderiv ℝ (a • (fun y => H y i j)) x (basisVec i) = _
    rw [fderiv_const_smul (((contDiff_pi.mp (contDiff_pi.mp hH i) j).differentiable
      (by norm_num)) x)]
    rfl
  have hp := (Perturb.perturb_skew_divergence hU.isOpen hU.isBoundedDomain.isBounded
    W hW c u A F hA hF).mp he
  simpa only [hdiv, smul_smul, mul_comm a] using hp

theorem increment_regular (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (m h : ℤ) (ω : ShellSequence d) :
    ContDiff ℝ 2 (increment hP ν m h ω) ∧
      ∀ x, (increment hP ν m h ω x).transpose = -increment hP ν m h ω x := by
  unfold increment Blocks.normalizedUpperBlock
  rw [add_zero]
  refine ⟨(LocalBlock.localBlock_contDiff_increment ω m (m+h)).const_smul _, fun x => ?_⟩
  rw [Matrix.transpose_smul, finiteShellIncrement_skew, smul_neg]

private theorem split_coeff (hP : ShellLaw d γ cstar P) (hγ : 0 < γ) (ν : Set.Ioi (0 : ℝ))
    (m h : ℤ) (hh : 0 ≤ h) (ω : OmegaReg d γ) (adj : Bool) (x : Vec d) :
    coeff ν m adj ω.1 x + (orientation adj * (effectiveDiffusivity P hP m ν : ℝ)) •
      increment hP ν m h ω.1 x = ν.1 • (1 : Mat d) + orientation adj •
        cutoff (m+h) (Gauge.cutoffSampleOfOmegaReg hγ ω) x := by
  let Ω := Gauge.cutoffSampleOfOmegaReg hγ ω
  have he : cutoff m Ω x + finiteShellIncrement ω.1 m (m+h) x = cutoff (m+h) Ω x :=
    congrArg (fun f : RegCoeffField d => f x) (cutoff_add_finiteShellIncrement Ω (by omega : m ≤ m+h))
  have hs : signedSkew m adj ω.1 x = orientation adj • cutoff m Ω x := by
    cases adj <;> simp [signedSkew, orientation, Blocks.retainedShellSum_eq_abk_cutoff hγ ω, Ω]
  unfold coeff increment Blocks.normalizedUpperBlock
  rw [add_zero, hs, mul_smul, smul_inv_smul₀ (effectiveDiffusivity P hP m ν).2.ne',
    add_assoc, ← smul_add, he]

/-- Proposition 5.3. On every subcube the normalized increment can be
moved to the load with the sign of the equation and the center value of u. -/
theorem equation (hP : ShellLaw d γ cstar P) (hγ : 0 < γ) (ν : Set.Ioi (0 : ℝ))
    (m h : ℤ) (hh : 0 ≤ h) (ω : OmegaReg d γ) (adj : Bool) (β : ℝ)
    (j : ℤ) (y : Vec d) (hUV : cube y j ⊆ cube (0 : Vec d) (m+h+1))
    (u : H1Function (cube (0 : Vec d) (m+h+1))) (F : Vec d → Vec d)
    (hu : IsLocalPairingSolution (m+h) β ν (effectiveDiffusivity P hP (m+h) ν)
      (if adj then pairingAdjoint (pairingLocalCutoffField (m+h) 0 ω.1)
        else pairingLocalCutoffField (m+h) 0 ω.1) u F) :
    ∃ w : H1Function (cube y j), w.toFun = u.toFun ∧ w.grad = u.grad ∧
      IsDivFormWeakSolutionOn (coeff ν m adj ω.1) (cube y j) w
        (recentered hP ν m h ω.1 adj u.toFun F y) := by
  let U := cube y j
  let dom := Resolvent.killed_openCube_domain y ((3 : ℝ) ^ j)
  let w := u.restrict dom.isOpen hUV
  let H := increment hP ν m h ω.1
  let a := orientation adj * (effectiveDiffusivity P hP m ν : ℝ)
  let Ω := Gauge.cutoffSampleOfOmegaReg hγ ω
  have hA (i j : Fin d) : MemLpOn U ∞ (fun x => coeff ν m adj ω.1 x i j) := by
    apply Perturb.perturb_memLp_top_of_continuousOn_closure dom.isOpen.measurableSet
      dom.isBoundedDomain.isBounded.isCompact_closure
    have hc := continuous_cutoff_entry m Ω i j
    cases adj <;> simp only [coeff, signedSkew, Bool.false_eq_true, ite_false, ite_true,
      Blocks.retainedShellSum_eq_abk_cutoff hγ ω, Matrix.add_apply, Matrix.neg_apply]
    · exact (continuous_const.add hc).continuousOn
    · exact (continuous_const.add hc.neg).continuousOn
  let : IsFiniteMeasure (volume.restrict U) := dom.isFiniteMeasure_restrict_volume
  have hF : MemVectorL2 U F :=
    (Perturb.perturb_memLp_top_of_continuousOn_closure dom.isOpen.measurableSet
      dom.isBoundedDomain.isBounded.isCompact_closure
      (hu.2.1.mono (closure_mono hUV))).mono_exponent le_top
  obtain ⟨hH, hk⟩ := increment_regular hP ν m h ω.1
  refine ⟨w, rfl, rfl, transfer dom _ H hA hH hk a (u y) w F hF ?_⟩
  have he := isDivFormWeakSolutionOn_restrict dom.isOpen hUV hu.2.2.2
  intro φ
  refine (integral_congr_ae ?_).trans (he φ)
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
  congr 2
  rw [split_coeff hP hγ ν m h hh ω adj x, pairingSkewExtension,
    dite_eq_left (subset_closure (hUV hx))]
  have hcut := pairingLocalCutoffField_apply_omegaReg hγ (m+h) 0 ω ⟨x, subset_closure (hUV hx)⟩
  cases adj <;> simp [orientation, pairingAdjoint, hcut]

end SpontaneousStochasticity.BlockExpansion.Localization
