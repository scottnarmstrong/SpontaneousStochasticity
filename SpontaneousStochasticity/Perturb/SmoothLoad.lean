module

public import SpontaneousStochasticity.Perturb.SkewDivergence
public import Algsuperdiff.Section5.Support.SkewTransfer
import Homogenization.Sobolev.Foundations.Cutoff.OpenSet
import Algsuperdiff.Section5.Support.FieldSolutionMap

/-! # The recentered load on a cube compactly contained in the smooth domain -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Set Filter
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {U Q : Set (Vec d)}

theorem perturb_memLp_top_of_continuousOn_closure {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hQ : MeasurableSet Q) (hc : IsCompact (closure Q))
    {f : Vec d → E} (hf : ContinuousOn f (closure Q)) :
    MemLp f ∞ (volume.restrict Q) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf
  refine memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable hQ) M ?_
  filter_upwards [ae_restrict_mem hQ] with x hx
  exact hM x (subset_closure hx)

private noncomputable def perturb_weak_entry (hQ : MeasurableSet Q)
    (hc : IsCompact (closure Q)) {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) :
    W1pFunction Q ∞ :=
  ⟨f, fun x i => fderiv ℝ f x (basisVec i),
    perturb_memLp_top_of_continuousOn_closure hQ hc hf.continuous.continuousOn,
    fun i => perturb_memLp_top_of_continuousOn_closure hQ hc
      (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn),
    HasWeakGradientOn.of_contDiff hf⟩

/-- Move a smooth skew term to the recentered divergence load. The load
can use any representative of the solution on the test cube. -/
theorem perturb_recenter_smooth_load (hU : IsOpen U) (hQ : IsOpen Q)
    (hQc : IsCompact (closure Q)) (hQU : closure Q ⊆ U)
    {h : CoeffField d} (hh : ContDiffOn ℝ 1 h (closure U))
    (hskew : ∀ x ∈ U, matTranspose (h x) = -h x)
    {A : CoeffField d} (hA : ∀ i j, MemLpOn Q ∞ (fun x => A x i j))
    {g : Vec d → Vec d} (hg : MemVectorL2 Q g)
    {u : H1Function Q} (hu : IsDivFormWeakSolutionOn (fun x => A x + h x) Q u g)
    {v : Vec d → ℝ} (hv : v =ᵐ[volume.restrict Q] u.toFun) (c : ℝ) :
    IsDivFormWeakSolutionOn A Q u (fun x => g x + (v x - c) • matFieldDiv h x) := by
  obtain ⟨O, hO, hQO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hQc hU hQU
  obtain ⟨η, hη, _, hηone, hηU⟩ :=
    exists_contDiff_one_on_compact_tsupport_subset hOc hOU hU
  let h₀ (x : Vec d) := η x • h x
  have hc : ContDiff ℝ 1 h₀ := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · have hnx : closure U ∈ nhds x := Filter.mem_of_superset (hU.mem_nhds hx) subset_closure
      exact ((hη.of_le (by norm_num)).contDiffAt).smul (hh.contDiffAt hnx)
    · have hs : x ∉ tsupport η := fun hs => hx (hηU hs)
      have hzero : (fun _ : Vec d => (0 : Mat d)) =ᶠ[nhds x] h₀ :=
        ((isClosed_tsupport (f := η)).isOpen_compl.eventually_mem hs).mono fun y hy => by
          change 0 = η y • h y
          rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero.symm
  have hloc (x : Vec d) (hx : x ∈ Q) : h₀ =ᶠ[nhds x] h :=
    (hO.eventually_mem (hQO (subset_closure hx))).mono fun y hy => by
      change η y • h y = h y
      rw [show η y = 1 from hηone (subset_closure hy), one_smul]
  let H (i j : Fin d) : W1pFunction Q ∞ :=
    perturb_weak_entry hQ.measurableSet hQc (contDiff_pi.mp (contDiff_pi.mp hc i) j)
  have he (x : Vec d) (hx : x ∈ Q) : (fun i j => H i j x : Mat d) = h x :=
    (hloc x hx).eq_of_nhds
  have hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (fun i j => H i j x) =
      -(show Mat d from fun i j => H i j x) := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
    rw [he x hx]
    exact hskew x (hQU (subset_closure hx))
  have hu₀ : IsDivFormWeakSolutionOn (fun x => A x + (show Mat d from fun i j => H i j x)) Q u g :=
    isDivFormWeakSolutionOn_congr_coeff hQ.measurableSet
      (fun x hx => congrArg (A x + ·) (he x hx).symm) hu
  have hw := (perturb_skew_divergence hQ (hQc.isBounded.subset subset_closure) H hs c u A g hA hg).mp hu₀
  intro φ
  rw [hw φ]
  congr 1
  apply integral_congr_ae
  filter_upwards [hv, ae_restrict_mem hQ.measurableSet] with x hxv hx
  have hdiv : (fun j => ∑ i, (H i j).grad x i) = matFieldDiv h x := by
    funext j
    rw [matFieldDiv_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hEq : (fun y => h₀ y i j) =ᶠ[nhds x] (fun y => h y i j) :=
      (hloc x hx).mono fun y hy => congrFun (congrFun hy i) j
    change fderiv ℝ (fun y => h₀ y i j) x (basisVec i) = _
    rw [hEq.fderiv_eq]
    rfl
  rw [hxv, hdiv]

end SpontaneousStochasticity.Perturb
