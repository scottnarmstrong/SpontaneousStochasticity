module

public import SpontaneousStochasticity.Shell.Restrictions
public import SpontaneousStochasticity.Statements.Defs.OmegaReg
public import Mathlib.Topology.UniformSpace.CompactConvergence
import SpontaneousStochasticity.Modulus.Convergence
import SpontaneousStochasticity.Viscous.Data.Series
import Algsuperdiff.Section5.Support.ShellPerturbation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Signed retained shell sums

Use convergence in the compact-open topology for the global sum and uniform
convergence on a compact closure for a window-local sum.
-/

public section

namespace SpontaneousStochasticity.Blocks

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MeasureTheory TopologicalSpace
open scoped Matrix.Norms.Elementwise Topology

variable {d : ℕ}

/-- An omitted shell has coefficient zero, a flipped shell coefficient minus
one, and every other shell coefficient one. -/
@[expose] def retainedShellWeight (omitted flip : Finset ℤ) (k : ℤ) : ℝ :=
  if k ∈ omitted then 0 else if k ∈ flip then -1 else 1

/-- Descending finite truncations of the signed retained cutoff. -/
@[expose] noncomputable def retainedShellPartial (b : ℤ) (omitted flip : Finset ℤ)
    (N : ℕ) (j : ShellSequence d) : C(Vec d, Mat d) :=
  ∑ n ∈ Finset.range N, retainedShellWeight omitted flip (b - (n : ℤ)) •
    (j (b - (n : ℤ))).1.1

theorem retainedShellPartial_apply (b : ℤ) (omitted flip : Finset ℤ)
    (N : ℕ) (j : ShellSequence d) (x : Vec d) :
    retainedShellPartial b omitted flip N j x =
      ∑ n ∈ Finset.range N, retainedShellWeight omitted flip (b - (n : ℤ)) •
        j (b - (n : ℤ)) x := by
  simp only [retainedShellPartial, ContinuousMap.sum_apply, ContinuousMap.smul_apply]

/-- The locally uniform signed shell sum, set to zero when convergence fails. -/
@[expose] noncomputable def retainedShellSum (b : ℤ) (omitted flip : Finset ℤ)
    (j : ShellSequence d) : C(Vec d, Mat d) := by
  classical
  exact if ∃ f, Tendsto (fun N => retainedShellPartial b omitted flip N j) atTop (𝓝 f)
    then limUnder atTop (fun N => retainedShellPartial b omitted flip N j) else 0

theorem retainedShellSum_eq_of_tendsto {b : ℤ} {omitted flip : Finset ℤ}
    {j : ShellSequence d} {f : C(Vec d, Mat d)}
    (hf : Tendsto (fun N => retainedShellPartial b omitted flip N j) atTop (𝓝 f)) :
    retainedShellSum b omitted flip j = f := by
  rw [retainedShellSum, ite_eq_left ⟨f, hf⟩]
  exact hf.limUnder_eq

theorem retainedShellSum_eq_zero_of_not_convergent {b : ℤ} {omitted flip : Finset ℤ}
    {j : ShellSequence d}
    (hj : ¬ ∃ f, Tendsto (fun N => retainedShellPartial b omitted flip N j) atTop (𝓝 f)) :
    retainedShellSum b omitted flip j = 0 := by
  rw [retainedShellSum, ite_eq_right hj]

private theorem retainedShellWeight_abs_le_one (omitted flip : Finset ℤ) (k : ℤ) :
    |retainedShellWeight omitted flip k| ≤ 1 := by
  unfold retainedShellWeight
  split
  · norm_num
  · split <;> norm_num

/-- On the regularity event the signed series converges locally uniformly to
its pointwise sum for every finite choice of omissions and flips. -/
theorem retainedShellPartial_tendstoLocallyUniformly {gamma : ℝ} (hg : 0 < gamma)
    (j : OmegaReg d gamma) (b : ℤ) (omitted flip : Finset ℤ) :
    TendstoLocallyUniformly (fun N => retainedShellPartial b omitted flip N j.1)
      (fun x => ∑' n : ℕ, retainedShellWeight omitted flip (b - (n : ℤ)) •
        j.1 (b - (n : ℤ)) x) atTop := by
  obtain ⟨A, hA⟩ := Modulus.mem_omegaReg_iff_exists_witness.1 j.2
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨k, hk⟩ := Viscous.anchoredStream_compact_subset_dyadic K hK
  let R : ℝ := 2 ^ k
  have hR : 1 ≤ R := one_le_pow₀ one_le_two
  let term (n : ℕ) (x : Vec d) : Mat d :=
    retainedShellWeight omitted flip (b - (n : ℤ)) • j.1 (b - (n : ℤ)) x
  have hsum : TendstoUniformlyOn (fun N (x : Vec d) => ∑ n ∈ Finset.range N, term n x)
      (fun x => ∑' n, term n x) atTop K := by
    apply tendstoUniformlyOn_tsum_nat ((Viscous.anchoredStream_summable_shellWeight
      (neg_neg_of_pos hg) (2 + Real.logb 2 R + b.natAbs)).mul_left
        (A * (3 : ℝ) ^ (gamma * (b : ℝ))))
    intro n x hx
    dsimp only [term]
    rw [norm_smul, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_right (retainedShellWeight_abs_le_one omitted flip _)
      (norm_nonneg _)).trans_eq (one_mul _)).trans
      ((Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _).trans
        (Modulus.cutoff_shell_majorant hA hR b n (hk x hx)))
  have heq : (fun N (x : Vec d) => retainedShellPartial b omitted flip N j.1 x) =
      fun N x => ∑ n ∈ Finset.range N, term n x :=
    funext fun N => funext (retainedShellPartial_apply b omitted flip N j.1)
  exact heq ▸ hsum

/-- The globally defined version agrees on the regularity event with the
signed sum at every spatial point. -/
theorem retainedShellSum_apply_of_omegaReg {gamma : ℝ} (hg : 0 < gamma)
    (j : OmegaReg d gamma) (b : ℤ) (omitted flip : Finset ℤ) (x : Vec d) :
    retainedShellSum b omitted flip j.1 x =
      ∑' n : ℕ, retainedShellWeight omitted flip (b - (n : ℤ)) • j.1 (b - (n : ℤ)) x := by
  have h := retainedShellPartial_tendstoLocallyUniformly hg j b omitted flip
  let f : C(Vec d, Mat d) := ⟨_, h.continuous (Frequently.of_forall fun N =>
    (retainedShellPartial b omitted flip N j.1).continuous)⟩
  have hf : Tendsto (fun N => retainedShellPartial b omitted flip N j.1) atTop (𝓝 f) :=
    ContinuousMap.tendsto_of_tendstoLocallyUniformly h
  rw [retainedShellSum_eq_of_tendsto hf]
  rfl

private theorem measurable_zero_or_limit {S E : Type*} [MeasurableSpace S]
    [TopologicalSpace E] [T2Space E] [IsCompletelyPseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [Zero E]
    {F : ℕ → S → E} (hF : ∀ N, Measurable (F N)) :
    Measurable (by
      classical
      exact fun j => if ∃ f, Tendsto (fun N => F N j) atTop (𝓝 f) then
        limUnder atTop (fun N => F N j) else 0) := by
  classical
  let G := {j | ∃ f, Tendsto (fun N => F N j) atTop (𝓝 f)}
  have hG : MeasurableSet G := measurableSet_exists_tendsto hF
  let W : ℕ → S → E := fun N => G.piecewise (F N) (fun _ => 0)
  apply measurable_of_tendsto_metrizable' (f := W) atTop
    (fun N => (hF N).piecewise hG measurable_const)
  apply tendsto_pi_nhds.2
  intro j
  by_cases hj : j ∈ G
  · obtain ⟨f, hf⟩ := (show ∃ f, Tendsto (fun N => F N j) atTop (𝓝 f) from hj)
    change Tendsto (fun N => W N j) atTop (𝓝 (if j ∈ G then _ else _))
    simpa only [W, Set.piecewise_eq_of_mem G _ _ hj, ite_eq_left hj, hf.limUnder_eq] using hf
  · change Tendsto (fun N => W N j) atTop (𝓝 (if j ∈ G then _ else _))
    simpa only [W, Set.piecewise_eq_of_notMem G _ _ hj, ite_eq_right hj] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : E)) atTop (𝓝 0))

private theorem measurable_retainedShellPartial_eval (U : Set (Vec d))
    (b : ℤ) (omitted flip : Finset ℤ) (N : ℕ) {x : Vec d} (hx : x ∈ U) :
    @Measurable (ShellSequence d) (Mat d)
      (Shell.restrictionSigma {k | k ≤ b ∧ k ∉ omitted} U) _
      (fun j => retainedShellPartial b omitted flip N j x) := by
  let : MeasurableSpace (ShellSequence d) := Shell.restrictionSigma {k | k ≤ b ∧ k ∉ omitted} U
  simp only [retainedShellPartial_apply]
  let : MeasurableAdd₂ (Mat d) := inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  apply Finset.measurable_sum
  intro n _
  let k := b - (n : ℤ)
  by_cases hk : k ∈ omitted
  · change Measurable (fun j : ShellSequence d => retainedShellWeight omitted flip k • j k x)
    simp only [retainedShellWeight, ite_eq_left hk, zero_smul, measurable_const]
  · have heval : Measurable (fun j : ShellSequence d => j k x) := by
      rw [measurable_iff_comap_le]
      change _ ≤ Shell.restrictionSigma _ U
      rw [Shell.restrictionSigma_eq_iSup]
      exact le_iSup_of_le k (le_iSup_of_le ⟨sub_le_self _ (Int.natCast_nonneg n), hk⟩
        (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))
    have hs : Continuous (fun a : Mat d => retainedShellWeight omitted flip k • a) :=
      continuous_const_smul _
    exact hs.measurable.comp heval

/-- Global convergence is measurable from the retained coordinates alone. -/
theorem measurableSet_retainedShellConvergence (b : ℤ) (omitted flip : Finset ℤ) :
    @MeasurableSet (ShellSequence d) (Shell.restrictionSigma {k | k ≤ b ∧ k ∉ omitted} Set.univ)
      {j | ∃ f, Tendsto (fun N => retainedShellPartial b omitted flip N j) atTop (𝓝 f)} := by
  let : MeasurableSpace (ShellSequence d) :=
    Shell.restrictionSigma {k | k ≤ b ∧ k ∉ omitted} Set.univ
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : Filter.IsCountablyGenerated (uniformity (Mat d)) :=
    inferInstanceAs (Filter.IsCountablyGenerated (uniformity (Fin d → Fin d → ℝ)))
  exact measurableSet_exists_tendsto fun N =>
    ContinuousMap.measurable_iff_eval.2 fun x =>
      measurable_retainedShellPartial_eval Set.univ b omitted flip N (Set.mem_univ x)

/-- The global signed sum, including the zero fallback, is measurable from the
retained shell evaluations. -/
theorem measurable_retainedShellSum (b : ℤ) (omitted flip : Finset ℤ) :
    @Measurable (ShellSequence d) C(Vec d, Mat d)
      (Shell.restrictionSigma {k | k ≤ b ∧ k ∉ omitted} Set.univ) _
      (retainedShellSum b omitted flip) := by
  let : MeasurableSpace (ShellSequence d) :=
    Shell.restrictionSigma {k | k ≤ b ∧ k ∉ omitted} Set.univ
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : Filter.IsCountablyGenerated (uniformity (Mat d)) :=
    inferInstanceAs (Filter.IsCountablyGenerated (uniformity (Fin d → Fin d → ℝ)))
  unfold retainedShellSum
  exact measurable_zero_or_limit (F := fun N => retainedShellPartial b omitted flip N) fun N =>
    ContinuousMap.measurable_iff_eval.2 fun x =>
      measurable_retainedShellPartial_eval Set.univ b omitted flip N (Set.mem_univ x)

/-- Translation of the sample is precomposition of the finite sums by the
spatial translation. -/
theorem retainedShellPartial_translate (b : ℤ) (omitted flip : Finset ℤ) (N : ℕ)
    (j : ShellSequence d) (v : Vec d) :
    retainedShellPartial b omitted flip N (ShellField.translateSequence v j) =
      (retainedShellPartial b omitted flip N j).comp
        ⟨fun x => x + v, continuous_id.add continuous_const⟩ := by
  ext x i l
  simp only [retainedShellPartial_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ShellField.translateSequence_apply, ShellField.translate_apply]

/-- The locally uniform limit has a global convergence event invariant under
every spatial translation. -/
theorem retainedShellConvergence_translate_iff (b : ℤ) (omitted flip : Finset ℤ)
    (j : ShellSequence d) (v : Vec d) :
    (∃ f, Tendsto (fun N => retainedShellPartial b omitted flip N
      (ShellField.translateSequence v j)) atTop (𝓝 f)) ↔
      ∃ f, Tendsto (fun N => retainedShellPartial b omitted flip N j) atTop (𝓝 f) := by
  let shift : C(Vec d, Vec d) := ⟨fun x => x + v, continuous_id.add continuous_const⟩
  let unshift : C(Vec d, Vec d) := ⟨fun x => x - v, continuous_id.sub continuous_const⟩
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.comp unshift, ?_⟩
    have hc := ((ContinuousMap.continuous_precomp unshift).tendsto f).comp hf
    have he (N : ℕ) :
        (retainedShellPartial b omitted flip N (ShellField.translateSequence v j)).comp unshift =
          retainedShellPartial b omitted flip N j := by
      rw [retainedShellPartial_translate]
      ext x i l
      simp only [ContinuousMap.comp_apply, unshift, ContinuousMap.coe_mk, sub_add_cancel]
    simpa only [Function.comp_def, he] using hc
  · rintro ⟨f, hf⟩
    exact ⟨f.comp shift, by
      simpa only [Function.comp_def, retainedShellPartial_translate] using
        ((ContinuousMap.continuous_precomp shift).tendsto f).comp hf⟩

/-- The everywhere-defined retained sum realizes a stationary field under
the shell translations. -/
theorem retainedShellSum_translate (b : ℤ) (omitted flip : Finset ℤ)
    (j : ShellSequence d) (v x : Vec d) :
    retainedShellSum b omitted flip (ShellField.translateSequence v j) x =
      retainedShellSum b omitted flip j (x + v) := by
  let shift : C(Vec d, Vec d) := ⟨fun x => x + v, continuous_id.add continuous_const⟩
  by_cases hj : ∃ f, Tendsto (fun N => retainedShellPartial b omitted flip N j) atTop (𝓝 f)
  · obtain ⟨f, hf⟩ := hj
    have hs : Tendsto (fun N => retainedShellPartial b omitted flip N
        (ShellField.translateSequence v j)) atTop (𝓝 (f.comp shift)) := by
      simpa only [Function.comp_def, retainedShellPartial_translate] using
        ((ContinuousMap.continuous_precomp shift).tendsto f).comp hf
    rw [retainedShellSum_eq_of_tendsto hs, retainedShellSum_eq_of_tendsto hf]
    rfl
  · rw [retainedShellSum_eq_zero_of_not_convergent
      (mt (retainedShellConvergence_translate_iff b omitted flip j v).mp hj),
      retainedShellSum_eq_zero_of_not_convergent hj]
    rfl

/-- The window-local version tests convergence on the closure of that window. -/
@[expose] noncomputable def localRetainedShellSum (U : Set (Vec d)) (b : ℤ)
    (omitted flip : Finset ℤ) (j : ShellSequence d) : C(closure U, Mat d) := by
  classical
  let F := fun N => (retainedShellPartial b omitted flip N j).restrict (closure U)
  exact if ∃ f, Tendsto F atTop (𝓝 f) then limUnder atTop F else 0

/-- On the common regularity event the window-local sum is the restriction
of the global retained sum. -/
theorem localRetainedShellSum_eq_restrict {gamma : ℝ} (hg : 0 < gamma)
    (j : OmegaReg d gamma) (U : Set (Vec d)) (b : ℤ) (omitted flip : Finset ℤ) :
    localRetainedShellSum U b omitted flip j.1 =
      (retainedShellSum b omitted flip j.1).restrict (closure U) := by
  have h := retainedShellPartial_tendstoLocallyUniformly hg j b omitted flip
  let f : C(Vec d, Mat d) := ⟨_, h.continuous (Frequently.of_forall fun N =>
    (retainedShellPartial b omitted flip N j.1).continuous)⟩
  have hf : Tendsto (fun N => retainedShellPartial b omitted flip N j.1) atTop (𝓝 f) :=
    ContinuousMap.tendsto_of_tendstoLocallyUniformly h
  have hU : Tendsto (fun N => (retainedShellPartial b omitted flip N j.1).restrict (closure U))
      atTop (𝓝 (f.restrict (closure U))) :=
    (ContinuousMap.continuous_restrict (closure U) |>.tendsto f).comp hf
  rw [localRetainedShellSum, ite_eq_left ⟨_, hU⟩, hU.limUnder_eq,
    retainedShellSum_eq_of_tendsto hf]

/-- The window-local version on a compact closure is measurable using only
the samples at a dense sequence in the window and the retained coordinates. -/
theorem measurable_localRetainedShellSum {U : Set (Vec d)} [CompactSpace (closure U)]
    {δ : ℕ → U} (hδ : DenseRange (Set.inclusion (subset_closure : U ⊆ closure U) ∘ δ))
    (b : ℤ) (omitted flip : Finset ℤ) :
    @Measurable (ShellSequence d) C(closure U, Mat d)
      (Shell.restrictionSigma {k | k ≤ b ∧ k ∉ omitted} U) _
      (localRetainedShellSum U b omitted flip) := by
  let : MeasurableSpace (ShellSequence d) :=
    Shell.restrictionSigma {k | k ≤ b ∧ k ∉ omitted} U
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : Filter.IsCountablyGenerated (uniformity (Mat d)) :=
    inferInstanceAs (Filter.IsCountablyGenerated (uniformity (Fin d → Fin d → ℝ)))
  let F : ℕ → ShellSequence d → C(closure U, Mat d) :=
    fun N j => (retainedShellPartial b omitted flip N j).restrict (closure U)
  unfold localRetainedShellSum
  refine measurable_zero_or_limit (F := F) fun N => ContinuousMap.measurable_iff_eval.2 fun x => ?_
  have hx : x ∈ closure (Set.range (Set.inclusion (subset_closure : U ⊆ closure U) ∘ δ)) :=
    hδ x
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.1 hx
  choose i hi using hv
  refine measurable_of_tendsto_metrizable' atTop (f := fun n j => F N j (v n)) (fun n => ?_)
    (tendsto_pi_nhds.2 fun j => ((F N j).continuous.tendsto x).comp ht)
  rw [← hi n]
  exact measurable_retainedShellPartial_eval U b omitted flip N (δ (i n)).2

end SpontaneousStochasticity.Blocks
