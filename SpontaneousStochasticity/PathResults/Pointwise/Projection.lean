module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
public import SpontaneousStochasticity.Sharp.Green.Moving
import SpontaneousStochasticity.PathResults.Pointwise.Occupation
import SpontaneousStochasticity.PathResults.Pointwise.Green
import MarkovProcess.Killed.Kernel
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Real components of the complex killed transition and Green potential -/

open Homogenization MeasureTheory MarkovProcess Set Filter Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace SpontaneousStochasticity.PathResults.Pointwise
open Viscous Sharp Sharp.Green
public section
noncomputable section

variable {d : ℕ} {Q : Set (Vec d)} {L : Vec d → PathLaw d}
  {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)}
  {z x : Vec d} {r a h : ℝ}

variable {f g : Wave d} {G : Wave d → Wave d} {p : ℂ →L[ℝ] ℝ}

/-- The killed integral depends only on the values inside the cube. -/
theorem killed_eq (hQ : IsOpen Q) (he : EqOn f g Q) (s : ℝ) (x : Vec d) :
    killedAt Q L s f x = killedAt Q L s g x := by
  apply setIntegral_congr_fun (ContinuousPath.measurableSet_lt_exitTime Q hQ s.toNNReal)
  intro w hw
  exact he (ContinuousPath.mem_of_lt_exitTime Q w _ hw)

/-- Borel dependence of the complex transition on the start. -/
theorem killed_measurable (hL : IsViscousPathFamily hg j ν L) (hQ : IsOpen Q)
    (hf : Measurable f) (s : ℝ) : Measurable (killedAt Q L s f) := by
  obtain ⟨_, hK⟩ := hL.1
  let K : ProbabilityTheory.Kernel (Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun y => (L y).toMeasure, measurable_subtype_coe.comp hK.1⟩
  let A := {w : ContinuousPath (Vec d) | ENNReal.ofReal s < ContinuousPath.exitTime Q w}
  have hA : MeasurableSet A := ContinuousPath.measurableSet_lt_exitTime Q hQ s.toNNReal
  have hm := (hf.comp (ContinuousPath.continuous_eval s.toNNReal).measurable).indicator hA
  change Measurable (fun y => ∫ w in A, f (w s.toNNReal) ∂(L y).toMeasure)
  simp_rw [← integral_indicator hA]
  exact (hm.stronglyMeasurable.integral_kernel (κ := K)).measurable

private theorem survival_integrable (hQ : IsOpen Q) (hc : IsCompact (closure Q))
    (hf : ContinuousOn f (closure Q)) (s : ℝ) (x : Vec d) :
    IntegrableOn (fun w : ContinuousPath (Vec d) => f (w s.toNNReal))
      {w | ENNReal.ofReal s < ContinuousPath.exitTime Q w} (L x).toMeasure := by
  let A := {w : ContinuousPath (Vec d) | ENNReal.ofReal s < ContinuousPath.exitTime Q w}
  have hA : MeasurableSet A := ContinuousPath.measurableSet_lt_exitTime Q hQ s.toNNReal
  have hmem (w) (hw : w ∈ A) := subset_closure (ContinuousPath.mem_of_lt_exitTime Q w s.toNNReal hw)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf
  have hm := (hf.comp (ContinuousPath.continuous_eval s.toNNReal).continuousOn hmem)
  exact Integrable.of_bound (hm.aestronglyMeasurable hA) C
    ((ae_restrict_mem hA).mono fun w hw => hC _ (hmem w hw))

/-- Taking a real component commutes with the transition of a scaled load. -/
theorem trans_project (hQ : IsOpen Q) (hc : IsCompact (closure Q))
    (hf : ContinuousOn f (closure Q)) {u : Space d}
    (hu : ∀ y ∈ Q, u y = a * p (f y)) (s : ℝ) (x : Vec d) :
    trans hQ L x s u = a * p (killedAt Q L s f x) := by
  have hi := survival_integrable (L := L) hQ hc hf s x
  rw [trans_eq, killedAt, ← p.integral_comp_comm hi, ← integral_const_mul]
  apply setIntegral_congr_fun (ContinuousPath.measurableSet_lt_exitTime Q hQ s.toNNReal)
  intro w hw
  exact hu _ (ContinuousPath.mem_of_lt_exitTime Q w _ hw)

/-- Splitting a projected difference under the killed integral. -/
theorem trans_difference (hQ : IsOpen Q) (hc : IsCompact (closure Q))
    (hf : ContinuousOn f (closure Q)) (hg' : ContinuousOn g (closure Q)) {u : Space d}
    (hu : ∀ y ∈ Q, u y = a * p (f y) - p (g y)) (s : ℝ) (x : Vec d) :
    trans hQ L x s u = a * p (killedAt Q L s f x) - p (killedAt Q L s g x) := by
  have hi := survival_integrable (L := L) hQ hc hf s x
  have hj := survival_integrable (L := L) hQ hc hg' s x
  rw [trans_eq, killedAt, killedAt, ← p.integral_comp_comm hi, ← p.integral_comp_comm hj,
    ← integral_const_mul, ← integral_sub ((p.integrable_comp hi).const_mul a) (p.integrable_comp hj)]
  apply setIntegral_congr_fun (ContinuousPath.measurableSet_lt_exitTime Q hQ s.toNNReal)
  intro w hw
  exact hu _ (ContinuousPath.mem_of_lt_exitTime Q w _ hw)

/-- The scaled occupation potential equals the scaled Green difference
minus the preceding heat iterate, in either real component. -/
theorem project_potential [NeZero d] (hop : greenOperatorStmt) (hd : 2 ≤ d)
    (hL : IsViscousPathFamily hg j ν L) (hr : 0 < r) (ha : 0 < a)
    (hG : greenDifference (openCube z r) ν a (anchoredStream hg j) G)
    {B : Space d →L[ℝ] Space d} (hB : Represents (openCube z r) L B)
    (hp : p = Complex.reCLM ∨ p = Complex.imCLM)
    (hf : MemLp f ∞ (volume.restrict (openCube z r)))
    (hv : greenValue (openCube z r) a 0 (fun y => (a : ℂ) * f y)
      ((openCube z r).indicator (fun y => -g y)))
    {u : Space d} (hu : ⇑u = (openCube z r).indicator (fun y => a * p (f y))) :
    ∀ y ∈ openCube z r, B u y = a * p (G f y) - p (g y) := by
  let V := (a : ℂ) • G f + (openCube z r).indicator (fun y => -g y)
  have hc : greenValue (openCube z r) ν (anchoredStream hg j) ((a : ℂ) • f) V :=
    green_cancel hop hd hr ha hG hf hv
  have hw : represents (openCube z r) ν 0 (anchoredStream hg j)
      (fun y => p ((a : ℂ) * f y)) (fun y => p (V y)) := by
    rcases hp with rfl | rfl
    · exact hc.1
    · exact hc.2
  have hz (y) (hy : y ∉ openCube z r) : u y = 0 := by rw [hu, indicator_of_notMem hy]
  have he : EqOn (⇑u) (fun y => p ((a : ℂ) * f y)) (openCube z r) := by
    intro y hy
    rw [hu, indicator_of_mem hy]
    simp only [← Complex.real_smul, map_smul, smul_eq_mul]
  intro y hy
  rw [potential_eq hd hL hr hB hw u hz he hy]
  simp only [V, Pi.add_apply, Pi.smul_apply, smul_eq_mul, indicator_of_mem hy,
    ← Complex.real_smul, map_add, map_neg, map_smul, sub_eq_add_neg]

end
end
end SpontaneousStochasticity.PathResults.Pointwise
