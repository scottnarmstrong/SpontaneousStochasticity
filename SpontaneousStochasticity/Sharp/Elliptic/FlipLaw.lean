module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.Viscous.Data.Series
import Mathlib.Probability.Independence.InfinitePi

/-! # Symmetry of an individual shell

Independence and simultaneous sign symmetry imply sign symmetry of a single level.
-/

public section

namespace SpontaneousStochasticity.Sharp.Elliptic

open Algsuperdiff.Frozen.Assumptions MeasureTheory ProbabilityTheory Homogenization Filter Viscous
open scoped Matrix.Norms.Elementwise Topology

/-- Changing the sign of just the level-zero shell preserves the joint law. -/
theorem measurePreserving_flipZero {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P) :
    MeasurePreserving flipZero P.toMeasure P.toMeasure := by
  have hneg := Shell.measurePreserving_negate hP
  obtain ⟨hp, _, _, _, _, _⟩ := hP
  let X : ℤ → ShellSequence d → ShellField d := fun n j => j n
  let g : ℤ → ShellField d → ShellField d :=
    fun n => if n = 0 then ShellField.negate else id
  have hX (n : ℤ) : Measurable (X n) := measurable_pi_apply n
  have hg (n : ℤ) : Measurable (g n) := by
    by_cases hn : n = 0
    · simpa [g, hn] using ShellField.measurable_negate (d := d)
    · simpa [g, hn] using (measurable_id : Measurable (id : ShellField d → ShellField d))
  have hY (n : ℤ) : Measurable (g n ∘ X n) := (hg n).comp (hX n)
  have hmarg (n : ℤ) : Measure.map (g n ∘ X n) P.toMeasure =
      Measure.map (X n) P.toMeasure := by
    by_cases hn : n = 0
    · have heq : g n ∘ X n = X n ∘ ShellField.negateSequence := by
        funext j
        simp [g, X, hn, ShellField.negateSequence]
      rw [heq, ← Measure.map_map (hX n) hneg.measurable, hneg.map_eq]
    · simp [g, hn]
  have hflip : flipZero = fun j n => (g n ∘ X n) j := by
    funext j n
    by_cases hn : n = 0 <;> simp [flipZero, g, X, hn]
  rw [hflip]
  refine ⟨Measurable.of_eval hY, ?_⟩
  rw [(hp.independent.comp g hg).map_fun_eq_infinitePi_map hY]
  simp_rw [hmarg]
  rw [← hp.independent.map_fun_eq_infinitePi_map hX]
  exact Measure.map_id

/-- The change of the anchored stream under the level-zero sign flip is
exactly minus twice that shell, at every point. -/
theorem anchoredStream_flipZero {d : ℕ} {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (hj' : flipZero j.1 ∈ OmegaReg d γ) (x : Vec d) :
    anchoredStream hg ⟨flipZero j.1, hj'⟩ x = anchoredStream hg j x - (2 : ℝ) • j.1 0 x := by
  let j' : OmegaReg d γ := ⟨flipZero j.1, hj'⟩
  have hrough : anchoredStream_rough j' x = anchoredStream_rough j x - (2 : ℝ) • j.1 0 x := by
    have H := (anchoredStream_rough_tendstoLocallyUniformly hg j).tendstoLocallyUniformlyOn.tendsto_at
      (Set.mem_univ x)
    have H' := (anchoredStream_rough_tendstoLocallyUniformly hg j').tendstoLocallyUniformlyOn.tendsto_at
      (Set.mem_univ x)
    apply tendsto_nhds_unique H'
    apply (H.sub_const ((2 : ℝ) • j.1 0 x)).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have he : (∑ i ∈ Finset.range k, j'.1 (-((i + 1 : ℕ) : ℤ)) x) =
        ∑ i ∈ Finset.range k, j.1 (-((i + 1 : ℕ) : ℤ)) x := by
      apply Finset.sum_congr rfl
      intro i _
      have hn : -((i + 1 : ℕ) : ℤ) ≠ 0 := by omega
      change (flipZero j.1 (-((i + 1 : ℕ) : ℤ))) x = _
      rw [flipZero, ite_eq_right hn]
    rw [he]
    simp only [Nat.cast_zero, neg_zero]
    change _ + j.1 0 x - (2 : ℝ) • j.1 0 x = _ + (ShellField.negate (j.1 0)) x
    rw [ShellField.negate_apply, two_smul]
    abel
  have hsmooth : anchoredStream_smooth j' x = anchoredStream_smooth j x := by
    unfold anchoredStream_smooth
    apply tsum_congr
    intro n
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [j', flipZero, hn]
  rw [anchoredStream_eq_rough_add_smooth, anchoredStream_eq_rough_add_smooth, hrough, hsmooth]
  abel

end SpontaneousStochasticity.Sharp.Elliptic
