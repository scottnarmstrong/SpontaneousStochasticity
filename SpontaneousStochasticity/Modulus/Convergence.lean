module

public import SpontaneousStochasticity.Modulus.ShellGrowth
public import SpontaneousStochasticity.CoarseObservables.LocalCutoff
public import SpontaneousStochasticity.Deductions.Results.Stream
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import SpontaneousStochasticity.Viscous.Data.Series
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Uniform convergence of the shell series on bounded sets -/

public section

namespace SpontaneousStochasticity.Modulus

open Filter Homogenization Homogenization.Book.Ch02
open scoped Matrix.Norms.Elementwise Topology

variable {d : ℕ} {gamma : ℝ}

/-- A summable majorant for the cutoff shells on an origin-centred ball.
The prefactor retains the value of the given regularity witness. -/
theorem cutoff_shell_majorant {j : ShellSequence d} {A : ℝ} (hA : omegaRegWitness j gamma A)
    {R : ℝ} (hR : 1 ≤ R) (m : ℤ) (n : ℕ) {x : Vec d} (hx : vecNorm x < R) :
    matrixOperatorNorm (j (m - (n : ℤ)) x) ≤
      (A * (3 : ℝ) ^ (gamma * (m : ℝ))) *
        ((2 + Real.logb 2 R + m.natAbs + n) * (3 : ℝ) ^ (-gamma * (n : ℝ))) := by
  let ell := 2 + Real.logb 2 R
  let i := m - (n : ℤ)
  have he : 1 ≤ ell := by
    dsimp only [ell]
    linarith only [Real.logb_nonneg one_lt_two hR]
  have hi : (i.natAbs : ℝ) ≤ (m.natAbs : ℝ) + n := by
    have h := Int.natAbs_add_le m (- (n : ℤ))
    rw [Int.natAbs_neg, Int.natAbs_natCast] at h
    exact_mod_cast h
  have hs : Real.sqrt (ell + i.natAbs) ≤ ell + m.natAbs + n :=
    (Real.sqrt_le_self_iff.2 (Or.inr (he.trans (le_add_of_nonneg_right (by positivity))))).trans
      (by linarith only [hi])
  have hp : (3 : ℝ) ^ (gamma * (i : ℝ)) =
      (3 : ℝ) ^ (gamma * (m : ℝ)) * (3 : ℝ) ^ (-gamma * (n : ℝ)) := by
    unfold i
    rw [Int.cast_sub, Int.cast_natCast, mul_sub, sub_eq_add_neg, ← neg_mul,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  calc
    _ ≤ A * Real.sqrt (ell + i.natAbs) * (3 : ℝ) ^ (gamma * (i : ℝ)) :=
      (shell_value_deriv_bound hA hR i hx).1
    _ ≤ A * (ell + m.natAbs + n) * (3 : ℝ) ^ (gamma * (i : ℝ)) := by
      gcongr
      exact hA.1
    _ = _ := by rw [hp]; unfold ell; ring

/-- The descending cutoff series is absolutely summable in operator norm. -/
theorem cutoff_shells_summable {j : ShellSequence d} {A : ℝ} (hA : omegaRegWitness j gamma A)
    (hg : 0 < gamma) {R : ℝ} (hR : 1 ≤ R) (m : ℤ) {x : Vec d} (hx : vecNorm x < R) :
    Summable fun n : ℕ => matrixOperatorNorm (j (m - (n : ℤ)) x) :=
  Summable.of_nonneg_of_le (fun _ => matrixOperatorNorm_nonneg _)
    (fun n => cutoff_shell_majorant hA hR m n hx)
    ((Viscous.anchoredStream_summable_shellWeight (neg_neg_of_pos hg)
      (2 + Real.logb 2 R + m.natAbs)).mul_left _)

/-- The cutoff series converges locally uniformly to its pointwise sum. -/
theorem cutoff_tendstoLocallyUniformly (hg : 0 < gamma) (j : OmegaReg d gamma) (m : ℤ) :
    TendstoLocallyUniformly (fun N : ℕ => fun x : Vec d =>
        ∑ n ∈ Finset.range N, j.1 (m - (n : ℤ)) x)
      (fun x => ∑' n : ℕ, j.1 (m - (n : ℤ)) x) atTop := by
  obtain ⟨A, hA⟩ := mem_omegaReg_iff_exists_witness.1 j.2
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨k, hk⟩ := Viscous.anchoredStream_compact_subset_dyadic K hK
  let R : ℝ := 2 ^ k
  have hR : 1 ≤ R := one_le_pow₀ one_le_two
  apply tendstoUniformlyOn_tsum_nat ((Viscous.anchoredStream_summable_shellWeight
    (neg_neg_of_pos hg) (2 + Real.logb 2 R + m.natAbs)).mul_left
      (A * (3 : ℝ) ^ (gamma * (m : ℝ))))
  intro n x hx
  exact (Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _).trans
    (cutoff_shell_majorant hA hR m n (hk x hx))

/-- The finite descending cutoffs converge uniformly to the existing local
cutoff on the closure of a bounded observation set. -/
theorem localCutoff_tendstoUniformly (hg : 0 < gamma) (j : OmegaReg d gamma)
    (U : Set (Vec d)) [CompactSpace (closure U)] (m : ℤ) :
    TendstoUniformly (fun N => CoarseObservables.localCutoffPartial U m N j.1)
      (fun x : closure U => CoarseObservables.localCutoff U m j.1 x) atTop := by
  have hK : IsCompact (closure U) := isCompact_iff_compactSpace.2 inferInstance
  have h := tendstoLocallyUniformly_iff_forall_isCompact.1
    (cutoff_tendstoLocallyUniformly hg j m) _ hK
  change TendstoUniformly (fun N (x : closure U) =>
    CoarseObservables.localCutoffPartial U m N j.1 x) _ atTop
  simpa only [CoarseObservables.localCutoffPartial_eq_sum_range,
    CoarseObservables.localCutoff_eq_tsum_of_omegaReg U hg, Function.comp_def] using
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1 h)

/-- The sum of the two truncations converges uniformly on any bounded set
to the anchored stream. -/
theorem anchoredStream_tendstoUniformlyOn_bounded
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (U : Set (Vec d)) (hU : Bornology.IsBounded U) :
    TendstoUniformlyOn (fun N : ℕ => fun x : Vec d =>
      (∑ n ∈ Finset.range N, j.1 (-(n : ℤ)) x) +
        ∑ n ∈ Finset.range N, (j.1 ((n : ℤ) + 1) x - j.1 ((n : ℤ) + 1) 0))
      (anchoredStream hg j) atTop U := by
  obtain ⟨h₁, h₂⟩ := SpontaneousStochasticity.Deductions.Results.anchoredStream_tendstoLocallyUniformly hg j
  have hK := hU.isCompact_closure
  have h₁' := tendstoLocallyUniformly_iff_forall_isCompact.1 h₁ _ hK
  have h₂' := tendstoLocallyUniformly_iff_forall_isCompact.1 h₂ _ hK
  exact (h₁'.add h₂').mono subset_closure

end SpontaneousStochasticity.Modulus
