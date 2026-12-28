module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import SpontaneousStochasticity.Localexit.PoissonComparison
import SpontaneousStochasticity.Trace.Density
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy
import Algsuperdiff.Section5.Support.ComparatorComparison
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PenalizedBoundaryComparison
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Regularity.ScalarWeakMaximumPrinciple
import Homogenization.Sobolev.Foundations.Cutoff.DerivativeBounds

/-! # A slab barrier for the Dirichlet inverse on cubes of arbitrary side length -/

public section

namespace SpontaneousStochasticity.PathResults.GreenCube

open Homogenization MeasureTheory Localexit
open DivergenceFormProcess.Form Algsuperdiff.Section5.Support

variable {d : ℕ}

private noncomputable def slab (r : ℝ) (i : Fin d) (y x : Vec d) : ℝ :=
  r ^ 2 / 8 - (1 / 2) * (x i - y i) ^ 2

private theorem slab_smooth (r : ℝ) (i : Fin d) (y : Vec d) :
    ContDiff ℝ 2 (slab r i y) := by
  unfold slab
  fun_prop

private theorem slab_nonneg {r : ℝ} (i : Fin d) {y x : Vec d} (hx : x ∈ openCube y r) :
    0 ≤ slab r i y x := by
  have hi := hx i (Set.mem_univ _)
  have he : |x i - y i| ≤ r / 2 := abs_le.mpr ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  have hs := sq_le_sq.mpr (he.trans (le_abs_self _))
  unfold slab
  linarith only [hs]

private theorem slab_div (r : ℝ) (i : Fin d) (y x : Vec d) :
    vecFieldDiv (fun x j => fderiv ℝ (slab r i y) x (basisVec j)) x = -1 := by
  have hcoord (j : Fin d) :
      (fun x => fderiv ℝ (slab r i y) x (basisVec j)) =
        if j = i then fun x => -(x i - y i) else fun _ => 0 := by
    funext w
    have hc : DifferentiableAt ℝ (fun x : Vec d => (x i - y i) ^ 2) w := by fun_prop
    unfold slab
    rw [fderiv_const_sub, fderiv_const_mul hc]
    change -((1 / 2) * (fderiv ℝ (fun x : Vec d => (x i - y i) ^ 2) w) (basisVec j)) = _
    rw [fderiv_coord_sub_const_sq_apply_basisVec]
    split_ifs <;> ring
  unfold vecFieldDiv
  simp_rw [hcoord]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, fderiv_fun_neg, neg_apply, fderiv_coord_sub_const_apply_basisVec]
    simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem trace_sub_nonneg {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (w : H10Function U) (s : H1Function U) (hs : ∀ x ∈ U, 0 ≤ s.toFun x) :
    MemH10 U (fun x => max (w.toH1Function.toFun x - s.toFun x) 0) := by
  have hq : MemH10 U (fun x => max ((-s).toFun x) 0) := by
    obtain ⟨p, hp, _⟩ := exists_h1_max_sub_const hU (-s) 0
    simp only [sub_zero] at hp
    rw [← hp]
    refine memH10_of_ae_eq_h10 hU p 0 (ae_restrict_of_forall_mem hU.isOpen.measurableSet ?_)
    intro x hx
    rw [hp]
    rw [H1Function.neg_toFun]
    exact max_eq_right (neg_nonpos.mpr (hs x hx))
  have htrace : MemH10 U (fun x => (w.toH1Function - s).toFun x - (-s).toFun x) := by
    convert w.memH10 using 1
    funext x
    simp only [H1Function.sub_toFun, H1Function.neg_toFun]
    ring
  have h := memH10_max_sub_matched hU _ _ htrace 0
  simp only [sub_zero] at h
  convert memH10_add h hq using 1
  funext x
  rw [sub_add_cancel, H1Function.sub_toFun]

private theorem poisson_upper (hd : 2 ≤ d) {y : Vec d} {r : ℝ} {f : Vec d → ℝ}
    (w : H10Function (openCube y r))
    (h : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) (openCube y r) f w.toH1Function)
    (hf : ∀ᵐ x ∂volume.restrict (openCube y r), f x ≤ 1) :
    ∀ᵐ x ∂volume.restrict (openCube y r), w.toH1Function.toFun x ≤ r ^ 2 / 8 := by
  let : NeZero d := ⟨by omega⟩
  let i : Fin d := ⟨0, by omega⟩
  have hQ := Trace.trace_openCube_domain y r
  let s := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ
    ((slab_smooth r i y).of_le (by norm_num))
  have hs := localexit_smooth_poisson hQ (slab_smooth r i y)
  simp only [slab_div, neg_neg] at hs
  have hp := trace_sub_nonneg hQ w s (fun _ hx => slab_nonneg i hx)
  have hu := h.congr_datum (g' := fun x => min (f x) 1) (hf.mono fun _ hx => min_eq_left hx)
  have hw := localexit_poisson_compare hQ hu hs (fun _ _ => min_le_right _ _) hp
  filter_upwards [hw] with x hx
  exact hx.trans (sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _)))

/-- For a real load in the essential unit ball, the absolute value of the
Dirichlet solution times its constant diffusivity is at most the slab height. -/
theorem poisson_bound (hd : 2 ≤ d) {y : Vec d} {r a : ℝ} {f : Vec d → ℝ}
    (v : H10Function (openCube y r))
    (h : IsScalarForcedWeakSolution (fun _ => a • (1 : Mat d)) (openCube y r) f v.toH1Function)
    (hf : ∀ᵐ x ∂volume.restrict (openCube y r), |f x| ≤ 1) :
    ∀ᵐ x ∂volume.restrict (openCube y r), |a * v.toH1Function.toFun x| ≤ r ^ 2 / 8 := by
  let w := a • v
  have hw : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) (openCube y r) f w.toH1Function := by
    refine ⟨h.1, fun φ => ?_⟩
    rw [← h.2 φ]
    simp only [matVecMul_one, smul_matVecMul]
    rfl
  have hu := poisson_upper hd w hw (hf.mono fun _ hx => (abs_le.mp hx).2)
  have hl := poisson_upper hd (-w) hw.neg (hf.mono fun _ hx => (neg_le_abs _).trans hx)
  filter_upwards [hu, hl] with x hx hy
  change (-w.toH1Function).toFun x ≤ _ at hy
  rw [H1Function.neg_toFun] at hy
  exact abs_le.mpr ⟨neg_le.mp hy, hx⟩

end SpontaneousStochasticity.PathResults.GreenCube
