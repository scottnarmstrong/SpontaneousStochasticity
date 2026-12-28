module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
import SpontaneousStochasticity.BlockExpansion.Matrix.Norm
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import SpontaneousStochasticity.Shell.Actions

/-! # Summing the centered matrix entries on an arbitrary finite subset of the grid -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Matrix

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open Interfaces.Dirmean Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open scoped Matrix.Norms.Elementwise

private theorem recenter (G : Finset (Vec d)) (f : Vec d → ShellSequence d → ℝ)
    {A B t : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : eLpNorm (fun ω => ∑ y ∈ G, (f y ω - ∫ ξ, f y ξ ∂P.toMeasure)) 2 P.toMeasure ≤
      ENNReal.ofReal A)
    (he : ∀ y, |(∫ ξ, f y ξ ∂P.toMeasure) - t| ≤ B) :
    eLpNorm (fun ω => (∑ y ∈ G, f y ω) - G.card * t) 2 P.toMeasure ≤
      ENNReal.ofReal (A + G.card * B) := by
  let c := ∑ y ∈ G, ((∫ ξ, f y ξ ∂P.toMeasure) - t)
  have hc : |c| ≤ (G.card : ℝ) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s := G) fun y _ => he y
  have hc' : eLpNorm (fun _ => c) 2 P.toMeasure ≤ ENNReal.ofReal (G.card * B) := by
    rw [eLpNorm_const _ (by norm_num) (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one,
      Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hc
  have heq : (fun ω => (∑ y ∈ G, f y ω) - G.card * t) =
      (fun ω => ∑ y ∈ G, (f y ω - ∫ ξ, f y ξ ∂P.toMeasure)) + (fun _ => c) := by
    funext ω
    simp only [Pi.add_apply, c, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      sub_add_sub_cancel]
  rw [heq, ENNReal.ofReal_add ha (by positivity)]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add h hc')

theorem shifted (hP : ShellLaw d γ cstar P)
    {M : ShellSequence d → Mat d} (hm : Measurable M) {C E t : ℝ}
    (h : ∀ i j, eLpNorm (fun ω => M ω i j) 2 P.toMeasure ≤ ENNReal.ofReal C ∧
      |(∫ ω, M ω i j ∂P.toMeasure) - scalarMatrix t i j| ≤ E) (y : Vec d) (i j : Fin d) :
    let F := fun ω => M (ShellField.translateSequence y ω) i j
    eLpNorm F 2 P.toMeasure ≤ ENNReal.ofReal C ∧
      |(∫ ω, F ω ∂P.toMeasure) - scalarMatrix t i j| ≤ E := by
  intro F
  have ht := Shell.measurePreserving_translate hP y
  have hi := entry_measurable hm i j
  have he : (∫ ω, F ω ∂P.toMeasure) = ∫ ω, M ω i j ∂P.toMeasure :=
    (integral_map ht.measurable.aemeasurable hi.aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ ω, M ω i j ∂μ) ht.map_eq)
  rw [he]
  exact ⟨(eLpNorm_comp_measurePreserving hi.aestronglyMeasurable ht).trans_le (h i j).1,
    (h i j).2⟩

private theorem group_arithmetic (d : ℕ) {S L a N ρ : ℝ}
    (hS : 0 ≤ S) (hL : 0 ≤ L) (ha : 0 ≤ a) (hn : 0 ≤ N) (hr : 0 ≤ ρ) :
    (d : ℝ) * (d * (S * Real.sqrt N * (L*ρ) + N * (L*a*ρ))) ≤
      (d * (d * L) * (1+S)) * (a*N + Real.sqrt N) * ρ := by
  have h : 0 ≤ (d : ℝ) * d * L * (Real.sqrt N + S * a * N) * ρ := by positivity
  linarith only [h]

/-- Lemma 5.2 controls the centered part. Only the error is summed entrywise,
so the scalar contribution has coefficient exactly the size of the group. -/
theorem groups (hs : localSumsStmt) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ S : ℝ, 0 < S ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
      (m : ℤ) (M : Vec d → ShellSequence d → Mat d) (L a ρ t : ℝ),
      0 ≤ L → 0 ≤ a → 0 ≤ ρ →
      (∀ y, @Measurable _ _ (Shell.lowerSigma m (cube y (m+2))) _ (M y)) →
      (∀ y i j, eLpNorm (fun ω => M y ω i j) 2 P.toMeasure ≤ ENNReal.ofReal (L * ρ) ∧
        |(∫ ω, M y ω i j ∂P.toMeasure) - scalarMatrix t i j| ≤ L * a * ρ) →
      ∀ G : Finset (Vec d), (∀ y ∈ G, OnGrid (m-1) y) →
        let N := (G.card : ℝ)
        let Z := fun ω => matrixOperatorNorm (∑ y ∈ G, M y ω)
        Integrable Z P.toMeasure ∧
        (∫ ω, Z ω ∂P.toMeasure) ≤
          N * |t| + (d * (d * L) * (1+S)) * (a * N + Real.sqrt N) * ρ := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨S,hS,H⟩ := hs d hd
  refine ⟨S,hS,?_⟩
  intro γ cstar P hP m M L a ρ t hL ha hρ hm h G hG N Z
  let F (ω : ShellSequence d) := ∑ y ∈ G, M y ω
  let A : Mat d := N • scalarMatrix t
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hf : Measurable F :=
    Finset.measurable_fun_sum G fun y _ =>
      (hm y).mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hentry (i j : Fin d) :
      eLpNorm (fun ω => F ω i j - A i j) 2 P.toMeasure ≤
        ENNReal.ofReal (S * Real.sqrt N * (L*ρ) + N * (L*a*ρ)) := by
    let f := fun y ω => M y ω i j
    have hc := H γ cstar P hP m G hG 2 (Or.inl rfl) f (fun y _ =>
      ⟨memLp_iff.mpr ((h y i j).1.trans_lt ENNReal.ofReal_lt_top),
        entry_measurable (hm y) i j⟩)
    have hsup : G.sup (fun y => eLpNorm (f y) 2 P.toMeasure) ≤ ENNReal.ofReal (L*ρ) :=
      Finset.sup_le_iff.mpr fun y _ => (h y i j).1
    have hcen := hc.trans (mul_le_mul_right hsup _)
    rw [← ENNReal.ofReal_mul (by positivity)] at hcen
    simp only [F,A,_root_.Matrix.sum_apply,_root_.Matrix.smul_apply,smul_eq_mul]
    exact recenter G f (by positivity) (by positivity) hcen (fun y => (h y i j).2)
  obtain ⟨hi,hb⟩ := expected_norm hf A (by positivity) hentry
  have hop : matrixOperatorNorm A = N * |t| := by
    unfold A scalarMatrix
    rw [smul_smul, matrixOperatorNorm_smul_one_eq_abs, abs_mul, abs_of_nonneg hN]
  rw [hop] at hb
  exact ⟨hi,hb.trans (add_le_add le_rfl (group_arithmetic d hS.le hL ha hN hρ))⟩

end SpontaneousStochasticity.BlockExpansion.Matrix
