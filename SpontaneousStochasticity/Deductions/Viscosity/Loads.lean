module

public import SpontaneousStochasticity.Deductions.Viscosity.Representative
import Mathlib.Geometry.Manifold.SmoothApprox
import Homogenization.Sobolev.Foundations.Cutoff.OpenSet
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! # Bounded smooth approximation of continuous cube loads -/

public section

namespace SpontaneousStochasticity.Deductions.Viscosity

open Filter Homogenization MeasureTheory Set TopologicalSpace Viscous
open scoped Distributions ENNReal NNReal Topology BoundedContinuousFunction

variable {d : ℕ}

private theorem cutoff_mul (Q : Set (Vec d)) (hQ : IsOpen Q)
    (f : Q →ᵇ ℝ) {χ : Vec d → ℝ} (hc : Continuous χ)
    (hs : tsupport χ ⊆ Q) :
    Continuous (fun x => χ x * extendCubeDatum Q f x) := by
  have hf : ContinuousOn (extendCubeDatum Q f) Q := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact f.continuous.congr fun x => by
      change f x = extendCubeDatum Q f x
      rw [extendCubeDatum_apply, dite_eq_left x.2]
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ Q
  · exact (hc.continuousOn.mul hf).continuousAt (hQ.mem_nhds hx)
  · have hnx : x ∉ tsupport χ := fun h => hx (hs h)
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

/-- Every bounded continuous load on an open bounded cube is the pointwise
limit in the cube of uniformly bounded compactly supported smooth loads. -/
theorem smooth_load (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ)
    (Q : Opens (Vec d)) (hQ : (Q : Set (Vec d)) = openCube z r) :
    ∃ F : ℕ → 𝓓(Q, ℝ), (∀ n x, ‖F n x‖ ≤ ‖f‖ + 1) ∧
      ∀ x ∈ openCube z r, Tendsto (fun n => F n x) atTop
        (𝓝 (extendCubeDatum (openCube z r) f x)) := by
  let U := openCube z r
  let hU := Resolvent.killed_openCube_domain z r
  let : LocallyCompactSpace U := hU.isOpen.locallyCompactSpace
  let K := CompactExhaustion.choice U
  have hK (n : ℕ) : ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ EqOn χ 1 (Subtype.val '' K n) ∧ tsupport χ ⊆ U :=
    exists_contDiff_one_on_compact_tsupport_subset ((K.isCompact n).image continuous_subtype_val)
      (by rintro x ⟨y, _, rfl⟩; exact y.2) hU.isOpen
  choose χ hχ hbound hone hsupp using hK
  let g (n : ℕ) (x : Vec d) := χ n x * extendCubeDatum U f x
  have hg (n : ℕ) : Continuous (g n) := cutoff_mul U hU.isOpen f (hχ n).continuous (hsupp n)
  have hgBound (n : ℕ) (x : Vec d) : ‖g n x‖ ≤ ‖f‖ := by
    rw [norm_mul, Real.norm_of_nonneg (hbound n x).1]
    exact (mul_le_mul_of_nonneg_right (hbound n x).2 (norm_nonneg _)).trans
      (by simpa only [one_mul, Real.norm_eq_abs] using abs_extendCubeDatum_le_norm z r f x)
  have hgSupp (n : ℕ) : tsupport (g n) ⊆ U := by
    apply Subset.trans (closure_mono ?_) (hsupp n)
    intro x hx
    exact fun h => hx (by simp [g, h])
  have hApprox (n : ℕ) : ∃ F : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      (∀ x, dist (F x) (g n x) < 1 / ((n : ℝ) + 1)) ∧
      Function.support F ⊆ Function.support (g n) :=
    (hg n).exists_contDiff_approx ⊤ (continuous_const : Continuous (fun _ : Vec d => 1 / ((n : ℝ) + 1))) (fun _ => by positivity)
  choose F hF hdist hFs using hApprox
  have hts (n : ℕ) : tsupport (F n) ⊆ U := (closure_mono (hFs n)).trans (hgSupp n)
  let T (n : ℕ) : 𝓓(Q, ℝ) := ⟨F n, hF n,
    hU.isBoundedDomain.isBounded.isCompact_closure.of_isClosed_subset isClosed_closure
      ((hts n).trans subset_closure), hQ.symm ▸ hts n⟩
  refine ⟨T, ?_, ?_⟩
  · intro n x
    change ‖F n x‖ ≤ _
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc
      ‖F n x‖ ≤ ‖F n x - g n x‖ + ‖g n x‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖f‖ + 1 := by rw [← dist_eq_norm]; linarith [hdist n x, hgBound n x]
  · intro x hx
    obtain ⟨N, hN⟩ := K.exists_mem ⟨x, hx⟩
    have hgEq : ∀ᶠ n in atTop, g n x = extendCubeDatum U f x := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hh := hone n (show x ∈ Subtype.val '' K n from ⟨⟨x,hx⟩, K.subset hn hN, rfl⟩)
      change χ n x = 1 at hh
      simp [g, hh]
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hgEq] with n hn
    change dist (F n x) _ ≤ _
    rw [← hn]
    exact (hdist n x).le

/-- Bounded pointwise convergence on a finite-measure cube gives convergence
of square-integrable load classes. -/
theorem load_tendsto {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    {F : ℕ → Vec d → ℝ} {f : Vec d → ℝ} {D : ℝ}
    (hF : ∀ n, MemLp (F n) 2 (volume.restrict Q)) (hf : MemLp f 2 (volume.restrict Q))
    (hb : ∀ n x, ‖F n x‖ ≤ D) (ht : ∀ x ∈ Q, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  apply tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
    (fun n => (hF n).aestronglyMeasurable) hf ?_
    (ae_restrict_of_forall_mem hQ.isOpen.measurableSet ht)
  apply unifIntegrable_of (by norm_num) (by norm_num) (fun n => (hF n).aestronglyMeasurable)
  intro ε hε
  let C : ℝ≥0 := ⟨max D 0 + 1, by positivity⟩
  refine ⟨C, fun n => ?_⟩
  have he : {x | C ≤ ‖F n x‖₊} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := hb n x
    change max D 0 + 1 ≤ ‖F n x‖ at hx
    linarith [le_max_left D 0]
  rw [he, indicator_empty]
  change eLpNorm (0 : Vec d → ℝ) 2 (volume.restrict Q) ≤ ε
  rw [eLpNorm_zero]
  exact zero_le

end SpontaneousStochasticity.Deductions.Viscosity
