module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
public import SpontaneousStochasticity.BlockExpansion.Conditioning.Fields
import SpontaneousStochasticity.BlockExpansion.Conditioning.Gradient
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Algsuperdiff.Assumptions.ShellField.Basic

/-! # The smooth upper increment and the rescaled load -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Conditioning

open MeasureTheory Homogenization Pairing Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Provider.Corrector
open Interfaces.Blocksetup
open scoped Matrix.Norms.Elementwise

variable (b : Expansion hP)

theorem H_smooth (ω : ShellSequence d) : ContDiff ℝ 2 (b.H ω) := by
  unfold Expansion.H increment Blocks.normalizedUpperBlock
  apply ContDiff.const_smul
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp only [finiteShellIncrement_apply_entry]
  exact ContDiff.sum fun k _ => contDiff_pi.mp (contDiff_pi.mp ((ω k).contDiff_two) i) j

theorem H_skew (ω : ShellSequence d) (x : Vec d) : (b.H ω x).transpose = -b.H ω x := by
  unfold Expansion.H increment Blocks.normalizedUpperBlock
  rw [Matrix.transpose_smul, finiteShellIncrement_skew, smul_neg]

theorem H_join (ω η : ShellSequence d) : b.H (joinAt b.m ω η) = b.H η := by
  funext x
  ext i j
  simp only [Expansion.H, increment, Blocks.normalizedUpperBlock, Matrix.smul_apply,
    finiteShellIncrement_apply_entry, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [show joinAt b.m ω η k = η k from ite_eq_right (not_le.mpr (Finset.mem_Ioc.mp hk).1)]

theorem H_neg (ω : ShellSequence d) : b.H (ShellField.negateSequence ω) = -b.H ω := by
  funext x
  ext i j
  simp only [Expansion.H, increment, Blocks.normalizedUpperBlock, Matrix.smul_apply,
    finiteShellIncrement_apply_entry, ShellField.negateSequence_apply, ShellField.negate_apply,
    Matrix.neg_apply, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]

theorem div_neg (ω : ShellSequence d) :
    blockColumnDivergence (b.H (ShellField.negateSequence ω)) = -blockColumnDivergence (b.H ω) := by
  rw [H_neg]
  funext x i
  simp only [blockColumnDivergence, streamDivergence, coordDeriv, Pi.neg_apply, Matrix.neg_apply,
    fderiv_fun_neg, neg_apply, Finset.sum_neg_distrib]

theorem div_cont (ω : ShellSequence d) : Continuous (blockColumnDivergence (b.H ω)) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
  have h := contDiff_pi.mp (contDiff_pi.mp (H_smooth b ω) j) i
  exact (h.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Evaluating the derivative of each continuous entry gives a jointly measurable divergence. -/
theorem div_meas :
    Measurable (Function.uncurry fun ω => blockColumnDivergence (b.H ω)) := by
  refine Measurable.of_eval fun i => ?_
  change Measurable fun p : ShellSequence d × Vec d =>
    ∑ j : Fin d, coordDeriv (fun x => b.H p.1 x j i) j p.2
  refine Finset.measurable_sum _ fun j _ => ?_
  let f : ShellSequence d → C(Vec d, ℝ) := fun ω =>
    ⟨fun x => b.H ω x j i, (contDiff_pi.mp (contDiff_pi.mp (H_smooth b ω) j) i).continuous⟩
  have hm : Measurable f := by
    refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
    change Measurable (fun ω => b.H ω x j i)
    simp only [Expansion.H, increment, Blocks.normalizedUpperBlock, Matrix.smul_apply,
      finiteShellIncrement_apply_entry]
    exact (measurable_const (a := b.s⁻¹)).smul (Finset.measurable_sum _ fun k _ =>
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp
        ((ShellField.measurable_eval x).comp (measurable_pi_apply k))))
  have hd := measurable_fderiv_apply_const_with_param ℝ
    (f := fun g : C(Vec d, ℝ) => fun x => g x) continuous_eval (basisVec j)
  exact hd.comp ((hm.comp measurable_fst).prodMk measurable_snd)

theorem load_meas {f : ShellSequence d → Vec d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (b.load f)) :=
  (measurable_const.mul hf).smul (div_meas b)

theorem load_cont {f : ShellSequence d → Vec d → ℝ} {ω : ShellSequence d}
    (hf : Continuous (f ω)) : Continuous (b.load f ω) :=
  (continuous_const.mul hf).smul (div_cont b ω)

theorem load_sub (ω : ShellSequence d) (x : Vec d) :
    b.load b.w ω x = b.load b.v ω x - b.load b.u ω x := by
  simp only [Expansion.load, Expansion.w, Pi.sub_apply, mul_sub, sub_smul]

/-- Sign reversal in the upper shells cancels the load of the old potential. -/
theorem old_load_mean (ω : ShellSequence d) (x : Vec d) :
    bar P b.m (b.load b.u) ω x = 0 := by
  let f := fun η => b.load b.u (joinAt b.m ω η) x
  have hm := section_meas (fiber_meas (load_meas b b.old.1) b.m ω) x
  have he (η) : f (ShellField.negateSequence η) = -f η := by
    simp only [f, Expansion.load, join_low_eq (b.old.2.1 x), H_join, div_neg,
      Pi.neg_apply, smul_neg]
  have h : (∫ η, f (ShellField.negateSequence η) ∂P.toMeasure) = ∫ η, f η ∂P.toMeasure :=
    mp_integral (Shell.measurePreserving_negate hP) hm
  simp_rw [he, integral_neg] at h
  change (∫ η, f η ∂P.toMeasure) = 0
  exact neg_eq_self.mp h

theorem load_scale (U : Set (Vec d)) (β : ℝ) (f : ShellSequence d → Vec d → ℝ)
    (ω : ShellSequence d) (h0 : f ω 0 = 0) :
    loadSize b.m β b.s U (b.load f ω) =
      loadSize b.m β 1 U (fun x => (f ω x - f ω 0) • blockColumnDivergence (b.H ω) x) := by
  have hs : 0 < b.s := (effectiveDiffusivity P hP b.m b.ν).property
  have he : |orientation b.adj * b.s| = b.s := by
    unfold orientation
    split <;> simp [abs_of_pos hs]
  let L := fun x => HilbertVec.ofVec (f ω x • blockColumnDivergence (b.H ω) x)
  have heq (x) : HilbertVec.ofVec (b.load f ω x) = (orientation b.adj * b.s) • L x := by
    unfold Expansion.load
    rw [← smul_smul]
    rfl
  have hh : pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ b.load f ω) =
      ENNReal.ofReal b.s * pairingHolderSeminormOn U (1 - β) L := by
    simp only [pairingHolderSeminormOn, Function.comp_apply, heq, ← smul_sub,
      norm_smul, Real.norm_eq_abs, he, mul_div_assoc, ENNReal.ofReal_mul hs.le, ENNReal.mul_iSup]
  rw [loadSize, hh, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show b.s⁻¹ * (3 : ℝ) ^ ((1 - β) * (b.m : ℝ)) * b.s =
      (3 : ℝ) ^ ((1 - β) * (b.m : ℝ)) by field_simp, loadSize, inv_one, one_mul]
  simp only [h0, sub_zero]
  rfl

end SpontaneousStochasticity.BlockExpansion.Conditioning
