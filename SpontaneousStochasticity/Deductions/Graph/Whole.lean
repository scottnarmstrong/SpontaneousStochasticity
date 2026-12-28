module

public import SpontaneousStochasticity.Interfaces.Energyform
public import SpontaneousStochasticity.Interfaces.Killedgraph
public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Interfaces.Scalar
public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
public import SpontaneousStochasticity.Statements.Defs.Yaglom.H1Pair
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsWholeSpaceWeakResolvent
import SpontaneousStochasticity.Energyform.WeakOperators
import SpontaneousStochasticity.Killedgraph.Generator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space

/-! # Unit viscous resolvents on the whole space -/

public section

namespace SpontaneousStochasticity.Deductions.Graph

open Yaglom Filter Homogenization MarkovProcess.Semigroup MeasureTheory Set TopologicalSpace
open Interfaces.Energyform Interfaces.Invariance Interfaces.Killedgraph Interfaces.Scalar
open scoped Distributions NNReal RealInnerProductSpace Topology

private theorem domain_weak_unit_energy_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f u : H) {e : ℝ} (he : 0 ≤ e)
    (h : ‖u‖ ^ 2 + e = inner ℝ f u) :
    ‖u‖ ≤ ‖f‖ ∧ 2 * e ≤ ‖f‖ ^ 2 := by
  have hc := real_inner_le_norm f u
  rw [← h] at hc
  constructor
  · by_contra! hlt
    have hm := mul_lt_mul_of_pos_right hlt (lt_of_le_of_lt (norm_nonneg f) hlt)
    nlinarith only [hm, hc, he]
  · nlinarith only [hc, sq_nonneg (‖f‖ - ‖u‖), sq_nonneg ‖u‖]

private theorem domain_laplace_unit_tendsto {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Sν : Ioi (0 : ℝ) → StronglyContinuousContractionSemigroup H)
    (S : StronglyContinuousContractionSemigroup H) (f : H)
    (h : ∀ t : ℝ≥0, 0 < t →
      Tendsto (fun ν => Sν ν t f) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (S t f))) :
    Tendsto (fun ν => ∫ t in Ioi (0 : ℝ), Real.exp (-t) • Sν ν t.toNNReal f)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-t) • S t.toNNReal f)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-t) * ‖f‖)
  · refine .of_forall fun ν => ?_
    exact (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.smul
      ((Sν ν).continuous_operator_toNNReal f).aestronglyMeasurable
  · refine .of_forall fun ν => .of_forall fun t => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((Sν ν).norm_apply_le _ _) (Real.exp_nonneg _)
  · simpa only [neg_one_mul] using (exp_neg_integrableOn_Ioi 0 one_pos).mul_const ‖f‖
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (h t.toNNReal (Real.toNNReal_pos.mpr ht)).const_smul _

/-- The unit whole-space weak resolvents converge by integrating the
strong convergence of the two path semigroups. -/
theorem whole_unit_pairs (hI : dissInvarianceIiStmt) (hR : dissResolventStmt)
    (hD : dissipationStmt)
    {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    {A : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d γ)
    (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hA L) (j : A)
    (u v : WholeL2 d) (hu : HasPathGeneratorValue (L j) ⊤ u v) :
    let k : OmegaReg d γ := ⟨j.1, hA j.2⟩
    let f := u - v
    ∃ w : Yaglom.PosReal → H1Pair d,
      Tendsto (fun ν => (w ν).1) Yaglom.rightZero (𝓝 u) ∧
      ∀ ν, IsWholeSpaceWeakResolvent hg k ν 1 f (w ν) ∧
        ‖(w ν).1‖ ≤ ‖f‖ ∧ 2 * ν.1 * ‖(w ν).2‖ ^ 2 ≤ ‖f‖ ^ 2 ∧
        ∀ z, IsWholeSpaceWeakResolvent hg k ν 1 f z → z = w ν := by
  intro k f
  obtain ⟨hν, hS⟩ := hI.2 d hd γ hg
  obtain ⟨S, hS, _⟩ := hS P A hA L hL j
  let Sν ν := (hν k ν).exists.choose
  have hSν ν : isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg k ν) (Sν ν) :=
    (hν k ν).exists.choose_spec
  let one : PositiveShift := ⟨1, one_pos⟩
  have hgraph : isKilledGraphResolvent (L j) ⊤ 1 f u := by
    change HasPathGeneratorValue (L j) ⊤ u ((1 : ℝ) • u - f)
    simpa only [one_smul, f, sub_sub_cancel] using hu
  have huS := (Killedgraph.killedgraph_resolvent_iff S (fun g => (hS g).1) one f u).mp hgraph
  have ht (t : ℝ≥0) (ht : 0 < t) :=
    (hD.2 d hd γ hg P A hA L hL j f t ht _ (hS f).1).1
      (fun ν t => Sν ν t f) (fun ν => (hSν ν f).1)
  have hlap (T : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d)))) :
      T.resolvent one f = ∫ t in Ioi (0 : ℝ), Real.exp (-t) • T t.toNNReal f := by
    simpa only [one, StronglyContinuousContractionSemigroup.laplaceIntegrand, neg_one_mul] using
      T.resolvent_apply one f
  have hex (ν : PosReal) : ∃ w : H1Pair d, IsWholeSpaceWeakResolvent hg k ν 1 f w ∧
      ∀ z, IsWholeSpaceWeakResolvent hg k ν 1 f z → z = w :=
    hR.1 d hd γ hg k ν 1 one_pos f
  choose w hw huniq using hex
  have hval (ν : Yaglom.PosReal) : (w ν).1 =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) • Sν ν t.toNNReal f := by
    simpa only [neg_one_mul] using (hR.2.1 d hd γ hg k ν 1 one_pos f (w ν) (hw ν)
      (Sν ν) (hSν ν)).2
  refine ⟨w, ?_, fun ν => ?_⟩
  · simp only [hval]
    rw [huS, hlap]
    exact domain_laplace_unit_tendsto Sν S f ht
  · have he := hR.2.2 d hd γ hg k ν 1 one_pos f (w ν) (hw ν)
    simp only [one_mul] at he
    have hp : inner ℝ f (w ν).1 = ∫ x, f x * (w ν).1 x := by
      simpa only [L2.inner_def, Real.inner_apply, mul_comm] using
        (setIntegral_univ (μ := (volume : Measure (Vec d)))
          (f := fun x => f x * (w ν).1 x))
    rw [← hp] at he
    obtain ⟨hv, hgrad⟩ := domain_weak_unit_energy_bounds _ _
      (mul_nonneg ν.2.le (sq_nonneg ‖(w ν).2‖)) he
    exact ⟨hw ν, hv, by simpa only [mul_assoc] using hgrad, huniq ν⟩

end SpontaneousStochasticity.Deductions.Graph
