module

public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
import SpontaneousStochasticity.Deductions.Results.Stream
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Matrix.MeasurableSpace
import Algsuperdiff.Assumptions.ShellField.SequenceLaw

/-!
# Coefficients of the sample resolvent

Local uniform convergence gives continuity and preserves skew symmetry.
At each spatial point, the stream is a measurable limit of finite shell sums.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Filter Homogenization MeasureTheory Topology
open Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma : ℝ}

private theorem streamLimit_skew {s : ℕ → Mat d} {k : Mat d}
    (hs : Tendsto s atTop (𝓝 k)) (hk : ∀ n, matTranspose (s n) = -s n) :
    matTranspose k = -k := by
  ext i l
  have he (i l : Fin d) : Continuous (fun A : Mat d => A i l) :=
    (continuous_apply l).comp (continuous_apply i)
  have h := (he l i).continuousAt.tendsto.comp hs
  have h' := (he i l).continuousAt.tendsto.comp hs
  apply tendsto_nhds_unique h
  apply h'.neg.congr
  intro n
  exact (congrArg (fun A : Mat d => A i l) (hk n)).symm

private theorem streamPartial_skew {s : ℕ → Mat d}
    (hs : ∀ n, matTranspose (s n) = -s n) (N : ℕ) :
    matTranspose (∑ n ∈ Finset.range N, s n) = -(∑ n ∈ Finset.range N, s n) := by
  change Matrix.transpose _ = _
  rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ => hs n

/-- The anchored stream is continuous on the whole ambient space. -/
theorem killed_anchoredStream_continuous (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) : Continuous (anchoredStream hgamma j) := by
  obtain ⟨hl, hh⟩ := Deductions.Results.anchoredStream_tendstoLocallyUniformly hgamma j
  exact (hl.continuous (Frequently.of_forall fun N =>
    continuous_finsetSum _ fun m _ => (j.1 (-(m : ℤ))).1.1.continuous)).add
    (hh.continuous (Frequently.of_forall fun N => continuous_finsetSum _
      fun m _ => (j.1 ((m : ℤ) + 1)).1.1.continuous.sub continuous_const))

/-- The anchored stream is pointwise skew-symmetric. -/
theorem killed_anchoredStream_skew (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (x : Vec d) :
    matTranspose (anchoredStream hgamma j x) = -anchoredStream hgamma j x := by
  obtain ⟨hl, hh⟩ := Deductions.Results.anchoredStream_tendstoLocallyUniformly hgamma j
  have hl' := hl.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ x)
  have hh' := hh.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ x)
  have hkl := streamLimit_skew hl' (streamPartial_skew fun m => (j.1 (-(m : ℤ))).skew x)
  have hkh := streamLimit_skew hh' (streamPartial_skew fun m => by
    change Matrix.transpose (_ - _) = -(_ - _)
    rw [Matrix.transpose_sub, ← matTranspose, ← matTranspose,
      (j.1 ((m : ℤ) + 1)).skew, (j.1 ((m : ℤ) + 1)).skew]
    abel)
  unfold anchoredStream
  change Matrix.transpose (_ + _) = -(_ + _)
  rw [Matrix.transpose_add, ← matTranspose, ← matTranspose, hkl, hkh, neg_add]

/-- At each spatial point the stream is measurable in the regular sample. -/
theorem killed_anchoredStream_measurable_eval (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (x : Vec d) : Measurable (fun j : OmegaReg d gamma => anchoredStream hgamma j x) := by
  have hm (n : ℤ) (y : Vec d) : Measurable (fun j : OmegaReg d gamma => j.1 n y) :=
    (ShellField.measurable_eval y).comp
      ((measurable_pi_apply n).comp measurable_subtype_coe)
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun l => ?_
  let F (N : ℕ) (j : OmegaReg d gamma) : Mat d :=
    (∑ m ∈ Finset.range N, j.1 (-(m : ℤ)) x) +
      (∑ m ∈ Finset.range N, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0))
  apply measurable_of_tendsto_metrizable (f := fun N j => F N j i l)
  · intro N
    have hm' (n : ℤ) (y : Vec d) : Measurable (fun j : OmegaReg d gamma => j.1 n y i l) :=
      (measurable_pi_apply l).comp ((measurable_pi_apply i).comp (hm n y))
    have h := (Finset.measurable_sum (Finset.range N) fun m _ => hm' (-(m : ℤ)) x).add
      (Finset.measurable_sum (Finset.range N) fun m _ =>
        (hm' ((m : ℤ) + 1) x).sub (hm' ((m : ℤ) + 1) 0))
    convert h using 1
    funext j
    simp only [F, Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply, Pi.add_apply, Pi.sub_apply]
  · apply tendsto_pi_nhds.2
    intro j
    obtain ⟨hl, hh⟩ := Deductions.Results.anchoredStream_tendstoLocallyUniformly hgamma j
    have h : Tendsto (fun N => F N j) atTop (𝓝 (anchoredStream hgamma j x)) :=
      (hl.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ x)).add
        (hh.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ x))
    exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) l)

end SpontaneousStochasticity.Resolvent
