module

public import SpontaneousStochasticity.BlockExpansion.ConditionalGradient.Average
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder

/-! # Origin operators and independence of the new shells -/

@[expose] public section
noncomputable section

namespace SpontaneousStochasticity.BlockExpansion.ConditionalGradient

open MeasureTheory Homogenization Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

open Algsuperdiff.Section3.Cutoff

variable (b : Expansion hP)

abbrev Op (d : ℕ) := HilbertVec d →L[ℝ] HilbertVec d

def A (ω : ShellSequence d) := matToHilbertOperator d (b.a ω 0 - scalarMatrix b.s)
def H (ω : ShellSequence d) := matToHilbertOperator d (b.H ω 0)
def U (ω : ShellSequence d) := HilbertVec.ofVec (b.du ω 0)
def W (ω : ShellSequence d) := HilbertVec.ofVec (b.dw ω 0)

lemma U_eq (ω : ShellSequence d) :
    U b ω = HilbertVec.ofVec b.e + correction hP b.ν b.m b.adj b.e ω := by
  unfold U Expansion.du gradient Interfaces.Common.blockGradientRealization shellRealization
  rw [shift_zero]
  rfl

lemma W_eq (ω : ShellSequence d) :
    W b ω = correction hP b.ν (b.m + b.h) b.adj b.e ω -
      correction hP b.ν b.m b.adj b.e ω := by
  unfold W Expansion.dw Expansion.du Expansion.dv gradient Interfaces.Common.blockGradientRealization
  simp only [Pi.sub_apply, shellRealization, shift_zero, add_sub_add_left_eq_sub]
  rfl

lemma U_memLp : MemLp (U b) 2 P.toMeasure := by
  simp_rw [funext (U_eq b)]
  exact (memLp_const (HilbertVec.ofVec b.e)).add (Lp.memLp (correction hP b.ν b.m b.adj b.e))

lemma W_memLp : MemLp (W b) 2 P.toMeasure := by
  rw [funext (W_eq b)]
  exact (Lp.memLp (correction hP b.ν (b.m+b.h) b.adj b.e)).sub
    (Lp.memLp (correction hP b.ν b.m b.adj b.e))

lemma A_memLp : MemLp (A b) 2 P.toMeasure := by
  have ha : Blocks.IsStationarySkewField P (signedSkew b.m b.adj)
      (Real.sqrt (d : ℝ) * (3 : ℝ) ^ b.m) := by
    have hc := Blocks.retainedShellSum_cutoff_isStationarySkewField hP b.m
    cases b.adj
    · exact hc
    · exact stationarySkewField_neg hc
  have hi := memLp_shellSkewOperator ha (p := 2) (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hi
  unfold A
  simp only [Expansion.a, coeff, map_sub, map_add]
  exact ((memLp_const (matToHilbertOperator d (b.ν.val • (1 : Mat d)))).add hi).sub
    (memLp_const (matToHilbertOperator d (scalarMatrix b.s)))

lemma A_old : @StronglyMeasurable _ _ _ (old d b.m) (A b) := by
  apply stronglyMeasurable_shellSkewOperator_of_measurable_at_origin
    (m := ⟨old d b.m, old_le _⟩) (κ := fun ω x => b.a ω x - scalarMatrix b.s)
  have hc : @Measurable _ _ (old d b.m) _ (Blocks.retainedShellSum (d := d) b.m ∅ ∅) :=
    (Blocks.measurable_retainedShellSum _ _ _).mono
      (Shell.restrictionSigma_mono (fun _ hx => hx.1) le_rfl) le_rfl
  have ht := (continuous_eval_const (0 : Vec d)).measurable.comp hc
  unfold Expansion.a coeff signedSkew
  split
  · exact (measurable_const.add ht.neg).sub measurable_const
  · exact (measurable_const.add ht).sub measurable_const

lemma inc : Blocks.IsStationarySkewField P
    (fun ω x => finiteShellIncrement ω b.m (b.m + b.h) x)
    (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (b.m + b.h)) :=
  Blocks.finiteShellIncrement_isStationarySkewField hP _ _ _ (lt_add_of_pos_right _ b.lower) le_rfl

lemma H_memLp : MemLp (H b) 2 P.toMeasure := by
  have hi := memLp_shellSkewOperator (inc b) (p := 2) (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hi
  unfold H
  simp only [Expansion.H, increment, Blocks.normalizedUpperBlock, add_zero, map_smul]
  exact hi.const_smul b.s⁻¹

abbrev fresh := Shell.restrictionSigma (d := d) (Set.Ioc b.m (b.m + b.h)) Set.univ

lemma H_new : @StronglyMeasurable _ _ _ (fresh b) (H b) := by
  apply stronglyMeasurable_shellSkewOperator_of_measurable_at_origin
    (m := ⟨fresh b, Shell.restrictionSigma_le_ambient _ _⟩) (κ := b.H)
  simp only [Expansion.H, increment, Blocks.normalizedUpperBlock, add_zero,
    finiteShellIncrement_apply]
  exact (Finset.measurable_sum _ fun i hi => eval_meas (I := Set.Ioc b.m (b.m+b.h))
    (Finset.mem_Ioc.mp hi) (0 : Vec d)).const_smul b.s⁻¹

lemma H_neg (ω : ShellSequence d) : H b (ShellField.negateSequence ω) = -H b ω := by
  simp only [H, Expansion.H, increment, Blocks.normalizedUpperBlock, finiteShellIncrement_apply,
    shellReg, ShellField.forgetShell_apply, ShellField.negateSequence_apply, ShellField.negate_apply,
    Finset.sum_neg_distrib, smul_neg, map_neg]

local instance opComplete : CompleteSpace (Op d) :=
  FiniteDimensional.complete ℝ (Op d)

/-- Sign symmetry centers the new coefficient at the origin. -/
lemma H_mean : (∫ ω, H b ω ∂P.toMeasure) = 0 := by
  have hp := Shell.measurePreserving_negate hP
  have hi : AEStronglyMeasurable (H b) (P.toMeasure.map ShellField.negateSequence) := by
    rw [hp.map_eq]
    exact (H_memLp b).aestronglyMeasurable
  have he := integral_map hp.measurable.aemeasurable hi
  rw [hp.map_eq] at he
  simp_rw [H_neg, integral_neg] at he
  have hz := sub_eq_zero.mpr he
  rw [sub_neg_eq_add, ← two_smul ℝ] at hz
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

lemma cond_new {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ShellSequence d → E} (hf : @AEStronglyMeasurable _ _ _ (fresh b) _ f P.toMeasure) :
    P.toMeasure[f | old d b.m] =ᵐ[P.toMeasure] fun _ => ∫ ω, f ω ∂P.toMeasure := by
  obtain ⟨g, hg, he⟩ := hf
  rw [integral_congr_ae he]
  exact (condExp_congr_ae he).trans (condExp_indep_eq (Shell.restrictionSigma_le_ambient _ _)
    (old_le _) hg (Shell.indep_restrictionSigma_of_disjoint hP
      (Set.disjoint_left.mpr fun _ h h' => h.1.not_ge h') _ _))

lemma prod_int {K : ShellSequence d → Op d} {f : ShellSequence d → HilbertVec d}
    (hk : MemLp K 2 P.toMeasure) (hf : MemLp f 2 P.toMeasure) :
    Integrable (fun ω => K ω (f ω)) P.toMeasure :=
  memLp_one_iff_integrable.mp ((ContinuousLinearMap.id ℝ (Op d)).memLp_of_bilin 1 hk hf)

/-- The quadratic flux depends only on the new shells, so its conditional mean
is the constant given by its full expectation. -/
lemma quadratic_cond (hq : @AEStronglyMeasurable _ _ _ (fresh b) _ (⇑b.q) P.toMeasure) :
    Integrable b.quadratic P.toMeasure ∧
    P.toMeasure[b.quadratic | old d b.m] =ᵐ[P.toMeasure] fun _ => ∫ ω, b.quadratic ω ∂P.toMeasure := by
  refine ⟨prod_int (H_memLp b) (Lp.memLp b.q), cond_new b ?_⟩
  obtain ⟨g, hg, he⟩ := hq
  refine ⟨fun ω => H b ω (g ω), (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
    ((H_new b).prodMk hg), ?_⟩
  filter_upwards [he] with ω h
  exact congrArg (H b ω) h

/-- The old gradient can be pulled out of the conditional expectation of the
new flux at the origin. The remaining factor has mean zero. -/
lemma HU_cond (hs : stationaryGradientsStmt) :
    P.toMeasure[fun ω => H b ω (U b ω) | old d b.m] =ᵐ[P.toMeasure] 0 := by
  have hu : @AEStronglyMeasurable _ _ _ (old d b.m) _ (U b) P.toMeasure := by
    rw [funext (U_eq b)]
    exact ((hs d γ cstar P hP b.m b.ν b.adj).2 b.e).2.2.2.1
  have hc := cond_new b (H_new b).aestronglyMeasurable
  rw [H_mean] at hc
  refine (condExp_bilin_of_aestronglyMeasurable_right (ContinuousLinearMap.id ℝ (Op d))
    (f := H b) hu (prod_int (H_memLp b) (U_memLp b)) ((H_memLp b).integrable one_le_two)).trans ?_
  filter_upwards [hc] with ω h
  rw [h]
  rfl

end SpontaneousStochasticity.BlockExpansion.ConditionalGradient
