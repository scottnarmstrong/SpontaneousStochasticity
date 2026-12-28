module

public import Homogenization.Sobolev.WeakDerivatives
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.LocallyConstant.Basic
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Local square integrability and zero distributional gradient

This localizes the square-integrable argument in `DomainTheorem.ConnectedConstancy`
and uses the scaled mean-zero Poincaré inequality on each interior cube.
-/

public section

namespace SpontaneousStochasticity.DomConst

open Filter Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal

private theorem domconst_zero_weak_gradient {d : ℕ} {U : Opens (Vec d)}
    {V : Set (Vec d)} (hVU : V ⊆ (U : Set (Vec d))) (u : Vec d → ℝ)
    (hgrad : ∀ ψ : 𝓓(U, EuclideanSpace ℝ (Fin d)),
      (∫ x in (U : Set (Vec d)), u x * (∑ i, (fderiv ℝ (⇑ψ) x (basisVec i)) i)) = 0) :
    HasWeakGradientOn V u 0 := by
  classical
  intro i φ hφ hc hs
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single i 1)
  let ψ : 𝓓(U, EuclideanSpace ℝ (Fin d)) :=
    ⟨e ∘ φ, e.contDiff.comp hφ, hc.comp_left (map_zero e),
      (tsupport_comp_subset (map_zero e) φ).trans (hs.trans hVU)⟩
  have hd (x : Vec d) : fderiv ℝ (⇑ψ) x = e.comp (fderiv ℝ φ x) :=
    (e.hasFDerivAt.comp x ((hφ.differentiable (by simp) x).hasFDerivAt)).fderiv
  have hcoord (v : ℝ) (k : Fin d) : e v k = if k = i then v else 0 := by
    by_cases h : k = i <;> simp [e, EuclideanSpace.single, h]
  have hsum (x : Vec d) :
      (∑ k, (fderiv ℝ (⇑ψ) x (basisVec k)) k) = fderiv ℝ φ x (basisVec i) := by
    simp only [hd, ContinuousLinearMap.comp_apply, hcoord, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hout (x : Vec d) (hx : x ∉ V) :
      u x * fderiv ℝ φ x (basisVec i) = 0 := by
    simp only [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h)), zero_apply, mul_zero]
  have htest := hgrad ψ
  simp_rw [hsum] at htest
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => hout x (fun h => hx (hVU h)))] at htest
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  simpa only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] using htest

private theorem domconst_const_on_cube {d : ℕ} {z : Vec d} {r : ℝ} (hr : 0 < r)
    (u : Vec d → ℝ) (hu : MemLp u 2 (volume.restrict (openCube z r)))
    (hgrad : HasWeakGradientOn (openCube z r) u 0) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (openCube z r), u x = c := by
  have he : openCube z r = axisCube (fun i => z i - r / 2) r := by
    unfold openCube axisCube
    congr 1
    funext i
    congr 1
    ring
  rw [he] at hu hgrad ⊢
  let Q := axisCube (fun i => z i - r / 2) r
  let w : H1Function Q := ⟨u, 0, hu, fun _ => MemLp.zero, hgrad⟩
  have hnorm := scaled_meanZero_poincare (fun i => z i - r / 2) hr w
  have hzero (i : Fin d) : (fun x => w.grad x i) = (0 : Vec d → ℝ) := rfl
  simp only [hzero, eLpNorm_zero, ENNReal.toReal_zero, Finset.sum_const_zero, mul_zero] at hnorm
  have hLp := w.subAverage.memL2
  have hnorm_zero : eLpNorm w.subAverage.toFun 2 (volumeMeasureOn Q) = 0 := by
    rw [← ENNReal.ofReal_toReal hLp.eLpNorm_ne_top,
      le_antisymm hnorm ENNReal.toReal_nonneg, ENNReal.ofReal_zero]
  refine ⟨volumeAverage Q u, ?_⟩
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hnorm_zero]
    with x hx
  rw [H1Function.subAverage_apply] at hx
  exact sub_eq_zero.mp hx

private theorem domconst_overlap {d : ℕ} {S T : Set (Vec d)} {u : Vec d → ℝ}
    {a b : ℝ} (hS : IsOpen S) (hT : IsOpen T) (hST : (S ∩ T).Nonempty)
    (ha : ∀ᵐ x ∂volume.restrict S, u x = a)
    (hb : ∀ᵐ x ∂volume.restrict T, u x = b) : a = b := by
  have hne : (volume.restrict (S ∩ T) : Measure (Vec d)) ≠ 0 := by
    intro hz
    apply (hS.inter hT).measure_ne_zero volume hST
    rw [← Measure.restrict_apply_univ, hz]
    simp
  let : NeBot (ae (volume.restrict (S ∩ T))) := ae_neBot.2 hne
  have hboth : ∀ᵐ x ∂volume.restrict (S ∩ T), a = b := by
    filter_upwards [ae_mono (Measure.restrict_mono inter_subset_left le_rfl) ha,
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hb] with x hx hy
    exact hx.symm.trans hy
  exact hboth.exists.choose_spec

private theorem domconst_glue {d : ℕ} {U : Opens (Vec d)}
    (hU : IsConnected (U : Set (Vec d))) (u : Vec d → ℝ)
    (Q : ↥(U : Set (Vec d)) → Set (Vec d))
    (hQ : ∀ x, IsOpen (Q x)) (hxQ : ∀ x, x.1 ∈ Q x)
    (hQU : ∀ x, Q x ⊆ (U : Set (Vec d)))
    (a : ↥(U : Set (Vec d)) → ℝ) (ha : ∀ x, ∀ᵐ y ∂volume.restrict (Q x), u y = a x) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = c := by
  have hl : IsLocallyConstant a := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [((hQ x).preimage continuous_subtype_val).mem_nhds (hxQ x)] with y hy
    exact domconst_overlap (hQ y) (hQ x) ⟨y.1, hxQ y, hy⟩ (ha y) (ha x)
  obtain ⟨x, hx⟩ := hU.nonempty
  let x₀ : (U : Set (Vec d)) := ⟨x, hx⟩
  have hc : ∀ y, a y = a x₀ := by
    let : PreconnectedSpace ↥(U : Set (Vec d)) := Subtype.preconnectedSpace hU.isPreconnected
    exact fun y => hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ y) (mem_univ x₀)
  have hcover : (U : Set (Vec d)) ⊆ ⋃ x, Q x :=
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hxQ _⟩
  obtain ⟨T, hTc, hTU⟩ :=
    (HereditarilyLindelofSpace.isLindelof (U : Set (Vec d))).elim_countable_subcover Q hQ hcover
  have hUnion : (U : Set (Vec d)) = ⋃ x ∈ T, Q x :=
    subset_antisymm hTU (iUnion₂_subset fun x _ => hQU x)
  refine ⟨a x₀, ?_⟩
  rw [hUnion, ae_restrict_biUnion_iff Q hTc]
  intro y _
  simpa only [hc y] using ha y

/-- A locally square-integrable function with zero distributional gradient on a connected
open set is almost everywhere constant there. -/
theorem domconst_ae_const_of_zero_distributional_gradient {d : ℕ} {U : Opens (Vec d)}
    (hU : IsConnected (U : Set (Vec d))) (u : Vec d → ℝ)
    (hu : ∀ K : Set (Vec d), IsCompact K → K ⊆ (U : Set (Vec d)) →
      MemLp u 2 (volume.restrict K))
    (hgrad : ∀ ψ : 𝓓(U, EuclideanSpace ℝ (Fin d)),
      (∫ x in (U : Set (Vec d)), u x * (∑ i, (fderiv ℝ (⇑ψ) x (basisVec i)) i)) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = c := by
  have hsmall (x : (U : Set (Vec d))) :
      ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 r ⊆ (U : Set (Vec d)) :=
    Metric.isOpen_iff.1 U.isOpen x.1 x.2
  choose r hr hball using hsmall
  let Q : ↥(U : Set (Vec d)) → Set (Vec d) := fun x => openCube x.1 (r x)
  have hQball (x : (U : Set (Vec d))) : Q x = Metric.ball x.1 (r x / 2) :=
    Classical.openCube_eq_supBall _ (hr x)
  have hclosed (x : (U : Set (Vec d))) :
      Metric.closedBall x.1 (r x / 2) ⊆ (U : Set (Vec d)) :=
    (Metric.closedBall_subset_ball (half_lt_self (hr x))).trans (hball x)
  have hsub (x : (U : Set (Vec d))) : Q x ⊆ Metric.closedBall x.1 (r x / 2) := by
    rw [hQball x]
    exact Metric.ball_subset_closedBall
  have hQU (x : (U : Set (Vec d))) : Q x ⊆ (U : Set (Vec d)) :=
    (hsub x).trans (hclosed x)
  have hQ (x : (U : Set (Vec d))) : IsOpen (Q x) := hQball x ▸ Metric.isOpen_ball
  have hxQ (x : (U : Set (Vec d))) : x.1 ∈ Q x := hQball x ▸ Metric.mem_ball_self (half_pos (hr x))
  have hconst (x : (U : Set (Vec d))) : ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (Q x), u y = c :=
    domconst_const_on_cube (hr x) u
      ((hu _ (isCompact_closedBall _ _) (hclosed x)).mono_measure
        (Measure.restrict_mono (hsub x) le_rfl))
      (domconst_zero_weak_gradient (hQU x) u hgrad)
  choose a ha using hconst
  exact domconst_glue hU u Q hQ hxQ hQU a ha

end SpontaneousStochasticity.DomConst
