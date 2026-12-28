module

public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
public import Homogenization.Sobolev.L2Ambient
public import Homogenization.Geometry.CubeMetric
import SpontaneousStochasticity.Cellpair.CubeSineDensity
import Mathlib.Topology.Sequences

/-! # A smooth Dirichlet approximation for arbitrary cell forcing -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory Filter
open scoped ENNReal Topology

private theorem cellpair_coordDeriv_add {d : ℕ} {u v : Vec d → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (i : Fin d) :
    euclideanCoordDeriv i (u + v) = euclideanCoordDeriv i u + euclideanCoordDeriv i v := by
  funext x
  simp only [euclideanCoordDeriv, fderiv_add (hu x) (hv x),
    add_apply, Pi.add_apply]

private theorem cellpair_coordDeriv_mul_const {d : ℕ} {u : Vec d → ℝ}
    (hu : Differentiable ℝ u) (c : ℝ) (i : Fin d) :
    euclideanCoordDeriv i (fun x => c * u x) = fun x => c * euclideanCoordDeriv i u x := by
  funext x
  simp only [euclideanCoordDeriv, ((hu x).hasFDerivAt.const_mul c).fderiv,
    smul_apply, smul_eq_mul]

private theorem cellpair_laplacian_add {d : ℕ} {u v : Vec d → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (x : Vec d) :
    euclideanCoordLaplacian (u + v) x = euclideanCoordLaplacian u x + euclideanCoordLaplacian v x := by
  unfold euclideanCoordLaplacian euclideanCoordSecondDeriv
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [cellpair_coordDeriv_add (hu.differentiable (by simp)) (hv.differentiable (by simp)),
    fderiv_add ((contDiff_euclideanCoordDeriv hu i).differentiable (by simp) x)
      ((contDiff_euclideanCoordDeriv hv i).differentiable (by simp) x), add_apply]

private theorem cellpair_laplacian_mul_const {d : ℕ} {u : Vec d → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (c : ℝ) (x : Vec d) :
    euclideanCoordLaplacian (fun y => c * u y) x = c * euclideanCoordLaplacian u x := by
  unfold euclideanCoordLaplacian euclideanCoordSecondDeriv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cellpair_coordDeriv_mul_const (hu.differentiable (by simp)),
    (((contDiff_euclideanCoordDeriv hu i).differentiable (by simp) x).hasFDerivAt.const_mul c).fderiv,
    smul_apply, smul_eq_mul]

private theorem cellpair_sine_span_has_smooth_preimage {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) {F : ScalarL2 (openCubeSet Q)}
    (hF : F ∈ Submodule.span ℝ (Set.range (cellpairSineLp Q))) :
    ∃ f : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ i x, x i = cubeCenter Q i - cubeRadius Q → f x = 0) ∧
      (∀ i x, x i = cubeCenter Q i + cubeRadius Q → f x = 0) ∧
      F =ᵐ[volumeMeasureOn (openCubeSet Q)] fun x => -euclideanCoordLaplacian f x := by
  let r := cubeScaleFactor Q
  have hr : 0 < r := by
    dsimp only [r]
    rw [cubeScaleFactor_eq_two_mul_cubeRadius]
    positivity [cubeRadius_pos Q]
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨k, rfl⟩ := hF
    let u := cellpairDirichletSine (cubeCenter Q) r k.val
    let eig := cellpairDirichletEigenvalue r k.val
    have hu := contDiff_cellpair_dirichlet_sine (cubeCenter Q) r k.val
    have heig : 0 < eig := by
      have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
      exact (lt_of_lt_of_le (by positivity [Real.pi_pos])
        (cellpair_dirichlet_eigenvalue_lower_bound r k.prop))
    have hface (i : Fin d) (x : Vec d)
        (hx : x i = cubeCenter Q i - cubeRadius Q ∨ x i = cubeCenter Q i + cubeRadius Q) :
        u x = 0 := by
      apply cellpair_dirichlet_sine_eq_zero_of_face _ hr _ _ i
      simpa only [r, cubeScaleFactor_eq_two_mul_cubeRadius,
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx
    refine ⟨fun x => eig⁻¹ * u x, contDiff_const.mul hu,
      fun i x hx => by simp only [hface i x (Or.inl hx), mul_zero],
      fun i x hx => by simp only [hface i x (Or.inr hx), mul_zero], ?_⟩
    filter_upwards [cellpairSineLp_ae_eq Q k] with x hx
    change _ = -euclideanCoordLaplacian (fun y => eig⁻¹ * u y) x
    rw [cellpair_laplacian_mul_const hu, ← mul_neg,
      neg_laplacian_cellpair_dirichlet_sine, ← mul_assoc, inv_mul_cancel₀ heig.ne', one_mul]
    exact hx
  | zero =>
    refine ⟨0, contDiff_const, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (volumeMeasureOn (openCubeSet Q))] with x hx
    have hz (i : Fin d) : euclideanCoordDeriv i (0 : Vec d → ℝ) = 0 := by
      funext y
      simp [euclideanCoordDeriv]
    simpa [euclideanCoordLaplacian, euclideanCoordSecondDeriv, hz] using hx
  | add F G _ _ hF hG =>
    obtain ⟨f, hf, hfl, hfr, hFr⟩ := hF
    obtain ⟨g, hg, hgl, hgr, hGr⟩ := hG
    refine ⟨f + g, hf.add hg, fun i x hx => by simp [hfl i x hx, hgl i x hx],
      fun i x hx => by simp [hfr i x hx, hgr i x hx], ?_⟩
    filter_upwards [Lp.coeFn_add F G, hFr, hGr] with x h₀ h₁ h₂
    rw [h₀, Pi.add_apply, h₁, h₂, cellpair_laplacian_add hf hg, neg_add]
  | smul c F _ hF =>
    obtain ⟨f, hf, hl, hr, hFr⟩ := hF
    refine ⟨fun x => c * f x, contDiff_const.mul hf,
      fun i x hx => by simp only [hl i x hx, mul_zero],
      fun i x hx => by simp only [hr i x hx, mul_zero], ?_⟩
    filter_upwards [Lp.coeFn_smul c F, hFr] with x h₀ h₁
    rw [h₀, Pi.smul_apply, h₁, cellpair_laplacian_mul_const hf, smul_eq_mul, ← mul_neg]

/-- Every square-integrable forcing is the strong limit of Laplacians of
smooth functions vanishing on the faces of the cube. -/
theorem exists_cellpair_smooth_forcing_approximation {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) (F : ScalarL2 (openCubeSet Q)) :
    ∃ (Fₙ : ℕ → ScalarL2 (openCubeSet Q)) (u : ℕ → Vec d → ℝ),
      Tendsto Fₙ atTop (𝓝 F) ∧
      ∀ n, ContDiff ℝ (⊤ : ℕ∞) (u n) ∧
        (∀ i x, x i = cubeCenter Q i - cubeRadius Q → u n x = 0) ∧
        (∀ i x, x i = cubeCenter Q i + cubeRadius Q → u n x = 0) ∧
        Fₙ n =ᵐ[volumeMeasureOn (openCubeSet Q)] fun x => -euclideanCoordLaplacian (u n) x := by
  let S := Submodule.span ℝ (Set.range (cellpairSineLp Q))
  have hmem : F ∈ closure (S : Set (ScalarL2 (openCubeSet Q))) := by
    change F ∈ (S.topologicalClosure : Set (ScalarL2 (openCubeSet Q)))
    rw [cellpair_sine_span_topologicalClosure Q]
    trivial
  obtain ⟨Fₙ, hmemₙ, hconv⟩ := mem_closure_iff_seq_limit.mp hmem
  choose u hu using fun n => cellpair_sine_span_has_smooth_preimage Q (hmemₙ n)
  exact ⟨Fₙ, u, hconv, hu⟩

end SpontaneousStochasticity.Cellpair
