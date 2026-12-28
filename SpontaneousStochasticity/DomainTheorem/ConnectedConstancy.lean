module

public import SpontaneousStochasticity.Statements.Defs.MemLocalSobolev
import SpontaneousStochasticity.Classical.CubeGeometry
public import Homogenization.Sobolev.WeakDerivatives
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import Homogenization.Sobolev.Foundations.CubeCoerciveH1
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Compactness.Lindelof

/-! # A vanishing distributional gradient on a connected open set -/

public section

namespace SpontaneousStochasticity.DomainTheorem

open Filter Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology

private theorem domain_ae_const_on_small_cube {d : ℕ} (u : Vec d → ℝ) (z : Vec d) (j : ℤ)
    (hu : MemLp u 2 (volume.restrict (openCube z ((3 : ℝ) ^ j))))
    (hgrad : HasWeakGradientOn (openCube z ((3 : ℝ) ^ j)) u 0) :
    ∃ a : ℝ, ∀ᵐ x ∂volume.restrict (openCube z ((3 : ℝ) ^ j)), u x = a := by
  let Q := openCube z ((3 : ℝ) ^ j)
  let U := openCubeSet (originCube d j)
  have he : Q = translateSet z U := by
    ext x
    rw [mem_translateSet_iff_sub_mem, mem_openCubeSet_originCube_iff]
    change (∀ i ∈ Set.univ, x i ∈ Set.Ioo (z i - (3 : ℝ) ^ j / 2) (z i + (3 : ℝ) ^ j / 2)) ↔ _
    simp only [Set.mem_univ, true_implies, Set.mem_Ioo, Pi.sub_apply]
    constructor <;> intro hx i <;> obtain ⟨hl, hh⟩ := hx i <;>
      exact ⟨by linarith only [hl], by linarith only [hh]⟩
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (isOpenBoundedConvexDomain_openCubeSet (originCube d j)).isFiniteMeasure_restrict_volume
  let : IsFiniteMeasure (volumeMeasureOn Q) :=
    (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)).isFiniteMeasure_restrict_volume
  let est := (scaledOriginCubeMeanZeroH1CoerciveEstimate d j).translate z
  let w : H1Function Q := ⟨u, 0, hu, fun _ => MemLp.zero, hgrad⟩
  have hzero : w.gradToVectorL2 = 0 := by
    exact Lp.ext (w.coeFn_gradToVectorL2.trans (Lp.coeFn_zero _ _ _).symm)
  have hn := (he.symm ▸ est).bound_subAverage w
  rw [hzero, norm_zero, mul_zero, H1MeanZeroFunction.valueL2Norm] at hn
  have hw : w.toMeanZero.toScalarL2 = 0 := norm_le_zero_iff.mp hn
  have hsub : (w.subAverage : Vec d → ℝ) =ᵐ[volumeMeasureOn Q] 0 := by
    have hh := w.toMeanZero.toH1Function.coeFn_toScalarL2
    rw [H1Function.toMeanZero_toH1Function] at hh
    change (w.toMeanZero.toScalarL2 : Vec d → ℝ) =ᵐ[volumeMeasureOn Q] w.subAverage at hh
    rw [hw] at hh
    exact hh.symm.trans (Lp.coeFn_zero _ _ _)
  refine ⟨integralAverage Q w, ?_⟩
  filter_upwards [hsub] with x hx
  exact sub_eq_zero.mp hx

private theorem domain_ae_const_eq_on_overlap {d : ℕ} {S T : Set (Vec d)}
    {u : Vec d → ℝ} {a b : ℝ} (hS : IsOpen S) (hT : IsOpen T) (hST : (S ∩ T).Nonempty)
    (ha : ∀ᵐ x ∂volume.restrict S, u x = a) (hb : ∀ᵐ x ∂volume.restrict T, u x = b) : a = b := by
  have hne : (volume.restrict (S ∩ T) : Measure (Vec d)) ≠ 0 := by
    intro hz
    have h := (hS.inter hT).measure_ne_zero volume hST
    apply h
    rw [← Measure.restrict_apply_univ, hz]
    simp
  let : NeBot (ae (volume.restrict (S ∩ T))) := ae_neBot.2 hne
  have hboth : ∀ᵐ x ∂volume.restrict (S ∩ T), a = b := by
    filter_upwards [ae_mono (Measure.restrict_mono inter_subset_left le_rfl) ha,
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hb] with x hx hy
    exact hx.symm.trans hy
  exact hboth.exists.choose_spec

private theorem domain_glue_ae_constants {d : ℕ} {U : Opens (Vec d)} (hU : IsConnected (U : Set (Vec d)))
    (u : Vec d → ℝ) (Q : ↥(U : Set (Vec d)) → Set (Vec d))
    (hQ : ∀ x, IsOpen (Q x)) (hxQ : ∀ x, x.1 ∈ Q x)
    (hQU : ∀ x, Q x ⊆ (U : Set (Vec d)))
    (a : ↥(U : Set (Vec d)) → ℝ) (ha : ∀ x, ∀ᵐ y ∂volume.restrict (Q x), u y = a x) :
    ∃ b : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = b := by
  have hl : IsLocallyConstant a := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [((hQ x).preimage continuous_subtype_val).mem_nhds (hxQ x)] with y hy
    exact domain_ae_const_eq_on_overlap (hQ y) (hQ x) ⟨y.1, hxQ y, hy⟩ (ha y) (ha x)
  obtain ⟨x, hx⟩ := hU.nonempty
  let x₀ : (U : Set (Vec d)) := ⟨x, hx⟩
  have hc : ∀ y, a y = a x₀ := by
    let : PreconnectedSpace ↥(U : Set (Vec d)) := Subtype.preconnectedSpace hU.isPreconnected
    exact fun y => hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ y) (mem_univ x₀)
  have hcover : (U : Set (Vec d)) ⊆ ⋃ x, Q x := fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hxQ _⟩
  obtain ⟨T, hTc, hTU⟩ := (HereditarilyLindelofSpace.isLindelof (U : Set (Vec d))).elim_countable_subcover Q hQ hcover
  have he : (U : Set (Vec d)) = ⋃ x ∈ T, Q x :=
    subset_antisymm hTU (iUnion₂_subset fun x _ => hQU x)
  refine ⟨a x₀, ?_⟩
  rw [he, ae_restrict_biUnion_iff Q hTc]
  intro y _
  simpa only [hc y] using ha y

/-- Distributional vanishing gives a single almost-everywhere constant on a connected
open set. Local cubes use the mean-zero H¹ estimate and the constants agree on overlaps. -/
theorem domain_ae_const_of_zero_distributional_gradient {d : ℕ} {U : Opens (Vec d)}
    (hU : IsConnected (U : Set (Vec d))) (u : Vec d → ℝ)
    (hu : MemLp u 2 (volume.restrict (U : Set (Vec d))))
    (hgrad : ∀ psi : 𝓓(U, EuclideanSpace ℝ (Fin d)),
      (∫ x in (U : Set (Vec d)), u x *
          (∑ i, (fderiv ℝ (⇑psi) x (basisVec i)) i)) = 0) :
    ∃ a : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = a := by
  classical
  have hsmall (x : (U : Set (Vec d))) :
      ∃ j : ℤ, openCube x.1 ((3 : ℝ) ^ j) ⊆ (U : Set (Vec d)) := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 U.isOpen x.1 x.2
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (3 : ℝ)⁻¹ < 1)
    refine ⟨-(n : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow, Classical.openCube_eq_supBall _ (by positivity)]
    exact (Metric.ball_subset_ball (by linarith only [hn, hr])).trans hball
  choose j hj using hsmall
  let Q : ↥(U : Set (Vec d)) → Set (Vec d) := fun x => openCube x.1 ((3 : ℝ) ^ j x)
  have hQo (x : (U : Set (Vec d))) : IsOpen (Q x) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hxQ (x : (U : Set (Vec d))) : x.1 ∈ Q x := by
    change x.1 ∈ openCube x.1 ((3 : ℝ) ^ j x)
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have hconst (x : (U : Set (Vec d))) : ∃ a : ℝ, ∀ᵐ y ∂volume.restrict (Q x), u y = a := by
    apply domain_ae_const_on_small_cube u x.1 (j x)
      (hu.mono_measure (Measure.restrict_mono (hj x) le_rfl))
    intro i phi hphi hpc hsub
    let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single i 1)
    let psi : 𝓓(U, EuclideanSpace ℝ (Fin d)) :=
      ⟨e ∘ phi, e.contDiff.comp hphi, hpc.comp_left (map_zero e),
        (tsupport_comp_subset (map_zero e) phi).trans (hsub.trans (hj x))⟩
    have hd (y : Vec d) : fderiv ℝ (⇑psi) y =
        e.comp (fderiv ℝ phi y) :=
      (e.hasFDerivAt.comp y ((hphi.differentiable (by simp) y).hasFDerivAt)).fderiv
    have hcoord (v : ℝ) (k : Fin d) : e v k = if k = i then v else 0 := by
      by_cases h : k = i <;> simp [e, EuclideanSpace.single, h]
    have hsum (y : Vec d) : (∑ k, (fderiv ℝ (⇑psi) y (basisVec k)) k) =
        fderiv ℝ phi y (basisVec i) := by
      simp only [hd, ContinuousLinearMap.comp_apply, hcoord, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    have hv (y : Vec d) (hy : y ∉ Q x) :
        u y * (fderiv ℝ phi y) (basisVec i) = 0 := by
      simp only [fderiv_of_notMem_tsupport ℝ (fun h => hy (hsub h)), zero_apply, mul_zero]
    have hh := hgrad psi
    simp_rw [hsum] at hh
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => hv y (fun h => hy (hj x h)))] at hh
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hv]
    simpa only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] using hh
  choose a ha using hconst
  exact domain_glue_ae_constants hU u Q hQo hxQ hj a ha

end SpontaneousStochasticity.DomainTheorem
