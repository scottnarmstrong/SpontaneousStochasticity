module

public import SpontaneousStochasticity.Deductions.Iterations.Products
import SpontaneousStochasticity.Deductions.Iterations.Cells

/-! # The matrix rate on the event of Proposition 7.3 -/

public section

namespace SpontaneousStochasticity.Deductions.Iterations

open Homogenization MeasureTheory Resolvent Set Filter Interfaces.Closed Interfaces.Smoothrate
open DivergenceFormProcess.Form.ZeroTraceSobolev UniformRates UniformRates.Completion
open scoped ENNReal Topology

noncomputable section

/-- Identify the supplied strong limit on the centered cube and compress
the operator error at the prescribed mesh, for either sign. -/
theorem iteratesRate : iteratesRateStmt := by
  intro d _ hd γ hg p hp P E hcc h
  refine ⟨hcc.1, hcc.2.1, Subset.rfl, ?_⟩
  intro j hj M b w z r Q R hR Z
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp
    (killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
  let := (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  have hc : cubeLimits hd hg j z (pow_pos zero_lt_three (M : ℕ)) ⟨1, zero_lt_one⟩ p := by
    have hu := h j hj ((M : ℕ) : ℤ) 0 ⟨1, zero_lt_one⟩
    simpa [z, Pi.zero_def] using hu
  obtain ⟨A, K, hK, _, he⟩ := pair_rate hc b
  have ht := pair_tendsto hp he
  have heq : A.2 = R := by
    have := time_ne
    ext f : 1
    have hv : Tendsto (fun ν : Ioi (0 : ℝ) =>
        (viscous hd hg w z (pow_pos zero_lt_three (M : ℕ)) ν ⟨1, zero_lt_one⟩).2 f)
        (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))) (𝓝 (A.2 f)) :=
      ((continuous_snd.clm_apply (continuous_const (y := f))).tendsto A).comp ht
    apply tendsto_nhds_unique _ (hR f)
    exact hv.congr fun ν => congrFun
      (viscous_snd hd hg w z (pow_pos zero_lt_three (M : ℕ)) ν ⟨1, zero_lt_one⟩) f
  apply absorb (C := K) (by positivity) hp Z
  intro i
  refine iSup_le fun ell => iSup_le fun _ => iSup_le fun hm => iSup_le fun ν =>
    iSup_le fun hν => ENNReal.ofReal_le_ofReal ?_
  have h1 : ν.1 ≤ 1 := hν.trans (by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have hs := he ν h1
  rw [Prod.dist_eq] at hs
  have hdist := (le_max_right _ _).trans hs
  rw [heq] at hdist
  refine le_trans ?_ (mesh_rate hK hp ell i hm ν hν)
  let V := viscous hd hg w z (pow_pos zero_lt_three (M : ℕ)) ν ⟨1, zero_lt_one⟩
  have hb := sum_entries M ell V.2 R hdist
  unfold V at hb
  rw [viscous_snd] at hb
  exact hb
