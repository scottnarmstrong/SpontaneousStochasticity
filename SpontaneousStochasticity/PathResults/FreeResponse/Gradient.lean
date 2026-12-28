module

public import SpontaneousStochasticity.PathResults.FreeResponse.Waves
public import SpontaneousStochasticity.PathResults.FreeResponse.Tail
import SpontaneousStochasticity.PathResults.FreeResponse.Tiles

/-! # Gradient comparison on the interior of the cube -/

public section

namespace SpontaneousStochasticity.PathResults.FreeResponse

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

open Filter Topology Spectrum

/-- The spatial estimates at the chosen scale, common to every time slice. -/
structure Window (d : ℕ) (n R l γ C : ℝ) (χ : Vec d → ℝ) : Prop where
  dim : 2 ≤ d
  freq : n ∈ ({1, 2} : Set ℝ)
  rad : R ∈ Icc (1 : ℝ) 3
  side : 1 ≤ l
  pos : 0 < C
  smooth : interiorTest (openCube 0 l) χ
  range : ∀ x, χ x ∈ Icc (0 : ℝ) 1
  core : ∀ x ∈ openCube 0 (l/3), χ x = 1
  deriv : ∀ x, ‖fderiv ℝ χ x‖ ≤ C/l
  tail : SmallTail d R l γ

variable {n R l C a s : ℝ} {χ : Vec d → ℝ}

theorem Window.hl (w : Window d n R l γ C χ) : 0 < l := zero_lt_one.trans_le w.side

theorem Window.hR (w : Window d n R l γ C χ) : 0 < R := zero_lt_one.trans_le w.rad.1

theorem Window.central (w : Window d n R l γ C χ) {x z : Vec d} (hx : ‖x‖ < l/9)
    (hz : z ∈ openCube 0 (l/9)) : x+z ∈ openCube 0 l ∧ χ (x+z) = 1 := by
  have hl := w.hl
  rw [cube_iff (by positivity)] at hz
  have h := norm_add_le x z
  exact ⟨(cube_iff hl _).2 (by linarith), w.core _ ((cube_iff (by positivity) _).2
    (by linarith))⟩

private theorem forward_odd_lip (w : Window d n R l γ C χ) (i : Fin d)
    (x y : Vec d) :
    ‖oddExtension 0 l (forward i n R χ) x - oddExtension 0 l (forward i n R χ) y‖ ≤
      2*(C+2)*‖x-y‖ := by
  have := w.pos
  apply odd_lip w.hl (by positivity)
    (forward_lip i w.freq w.rad.1 w.side w.pos w.smooth w.range w.deriv)
  intro z hz
  have hh := (forward_smooth i n R w.smooth).2.2
  by_contra he
  exact hz (hh (subset_closure he))

private theorem forward_error (heat : dirichletHeatStmt)
    (w : Window d n R l γ C χ) (i : Fin d) (ha : 0 < a) (hs : 0 < s) (hu : a*s ≤ 2*R^2)
    (x y : Vec d) (hx : ‖x‖ < l/9) (hy : ‖y‖ < l/9) :
    let E := dirichletHeat 0 l a (forward i n R χ) s - freeHeat (a*s) (wave i n R)
    ‖E x - E y‖ ≤ ((2*(C+2)+2)*γ^4) * ‖x-y‖ := by
  intro E
  let f := forward i n R χ
  let F (v z : Vec d) := oddExtension 0 l f (v+z) - wave i n R (v+z)
  let μ := heatLaw d (a*s).toNNReal
  have hi := (heat d w.dim 0 l a w.hl ha f (forward_smooth i n R w.smooth)).2.1 s hs.le
  have hw := wave_integrable i n R (a*s)
  have hF (v) : Integrable (F v) μ := (hi v).sub (hw v)
  have he (v) : E v = ∫ z, F v z ∂μ := (integral_sub (hi v) (hw v)).symm
  have hzero (v z : Vec d) (hv : ‖v‖ < l/9) (hz : z ∈ openCube 0 (l/9)) : F v z = 0 := by
    obtain ⟨h, h'⟩ := w.central hv hz
    unfold F f
    rw [odd_inside w.hl _ h, forward, h', Complex.ofReal_one,
      one_mul, sub_self]
  rw [he, he, ← integral_sub (hF x) (hF y)]
  have hc := w.pos
  apply (split_heat w.tail w.hl (mul_pos ha hs) hu le_rfl
    (show 0 ≤ (2*(C+2)+2)*‖x-y‖ by positivity) ((hF x).sub (hF y)) _ _).trans_eq
  · ring
  · intro z hz
    simp only [Pi.sub_apply, hzero _ z hx hz, hzero _ z hy hz, sub_self, norm_zero, le_refl]
  · intro z
    simp only [Pi.sub_apply, F]
    rw [sub_sub_sub_comm, add_mul]
    have h1 := forward_odd_lip w i (x+z) (y+z)
    have h2 := wave_lip i w.freq w.rad.1 (x+z) (y+z)
    rw [add_sub_add_right_eq_sub] at h1 h2
    exact (norm_sub_le ..).trans (add_le_add h1 h2)

/-- The derivative of the reflected evolution differs from the free
derivative only by the contribution of large increments. -/
theorem gradient_error (heat : dirichletHeatStmt)
    (w : Window d n R l γ C χ) (i : Fin d) (ha : 0 < a) (hs : 0 < s) (hu : a*s ≤ 2*R^2)
    (x : Vec d) (hx : ‖x‖ < l/9) :
    ‖fderiv ℝ (dirichletHeat 0 l a (forward i n R χ) s) x -
      fderiv ℝ (freeHeat (a*s) (wave i n R)) x‖ ≤ (2*(C+2)+2)*γ^4 := by
  have hf := (heat d w.dim 0 l a w.hl ha _ (forward_smooth i n R w.smooth)).2.2.1 s hs.le
  have hg : Differentiable ℝ (freeHeat (a*s) (wave i n R)) := by
    rw [wave_heat i n R (mul_pos ha hs).le]
    exact ((wave_smooth i n R).differentiable (by simp)).const_mul _
  have := w.pos
  rw [← fderiv_sub (hf.differentiable (by simp) x) (hg x)]
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact forward_error heat w i ha hs hu y x hy hx

theorem gradient_bound (heat : dirichletHeatStmt)
    (w : Window d n R l γ C χ) (i : Fin d) (ha : 0 < a) (hs : 0 < s)
    (x : Vec d) (hx : x ∈ openCube 0 l) :
    ‖fderiv ℝ (dirichletHeat 0 l a (forward i n R χ) s) x‖ ≤ C+2 := by
  have := w.pos
  apply (heat d w.dim 0 l a w.hl ha _ (forward_smooth i n R w.smooth)).2.2.2.2.1
    (C+2) (by positivity) _ s hs.le x hx
  intro y _
  exact norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun z =>
    forward_lip i w.freq w.rad.1 w.side w.pos w.smooth w.range w.deriv z y)

theorem free_gradient_bound (i : Fin d) (hn : n ∈ ({1, 2} : Set ℝ))
    (hR : 1 ≤ R) {u : ℝ} (hu : 0 ≤ u) (x : Vec d) :
    ‖fderiv ℝ (freeHeat u (wave i n R)) x‖ ≤ 2 := by
  rw [wave_heat i n R hu, fderiv_const_mul ((wave_smooth i n R).differentiable (by simp) x),
    norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (sq_nonneg _)))).trans
  exact norm_fderiv_le_of_lip' ℝ (by norm_num)
    (Eventually.of_forall fun y => wave_lip i hn hR y x)

end

end SpontaneousStochasticity.PathResults.FreeResponse
