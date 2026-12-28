module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Homogenization.Sobolev.H1.Definitions
import SpontaneousStochasticity.Trace.Extension
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Trace.FaceLimits
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.Localizations
import Homogenization.Sobolev.W1p.ZeroExtensionGraph
import Homogenization.Sobolev.Foundations.Cutoff.OpenSet

/-!
# Boundary values and matching faces

Continuous representatives of the restrictions of one Sobolev function agree
on a shared face, including its edges. The zero-extension argument gives the
boundary values for continuous representatives of zero-trace functions.
-/

public section

namespace SpontaneousStochasticity.Trace

open Homogenization MeasureTheory Set

variable {d : ℕ}

private theorem trace_cube_mem {x z : Vec d} {r : ℝ} :
    x ∈ openCube z r ↔ ∀ j, x j ∈ Ioo (z j - r / 2) (z j + r / 2) :=
  mem_univ_pi

private theorem trace_cube_closure {x z : Vec d} {r : ℝ} (hr : 0 < r) :
    x ∈ closure (openCube z r) ↔ ∀ j, x j ∈ Icc (z j - r / 2) (z j + r / 2) := by
  unfold openCube
  rw [closure_pi_set, mem_univ_pi]
  exact forall_congr' fun j =>
    Iff.of_eq (congrArg (fun S : Set ℝ => x j ∈ S)
      (closure_Ioo (by linarith only [hr] : z j - r / 2 ≠ z j + r / 2)))

private theorem trace_lower_halfBall {x z : Vec d} {r : ℝ} (hr : 0 < r)
    (i : Fin d) (hi : x i = z i + r / 2)
    (ht : ∀ j, j ≠ i → x j ∈ Ioo (z j - r / 2) (z j + r / 2)) :
    ∃ ρ > 0, ∀ y ∈ Metric.ball x ρ, y i < x i → y ∈ openCube z r := by
  classical
  let V := univ.pi (fun j => if j = i then Ioi (z j - r / 2)
    else Ioo (z j - r / 2) (z j + r / 2))
  have hV : IsOpen V := isOpen_set_pi finite_univ (fun j _ => by
    by_cases hj : j = i
    · rw [ite_eq_left hj]; exact isOpen_Ioi
    · simp only [hj, ite_false, isOpen_Ioo])
  have hx : x ∈ V := mem_univ_pi.mpr fun j => by
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, mem_Ioi, hi]
      linarith only [hr]
    · simpa only [hj, ite_false] using ht j hj
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hV x hx
  refine ⟨ρ, hρ, fun y hy hyi => trace_cube_mem.mpr fun j => ?_⟩
  have hj := mem_univ_pi.mp (hsub hy) j
  by_cases he : j = i
  · subst j
    rw [ite_eq_left rfl] at hj
    exact ⟨hj, hi ▸ hyi⟩
  · simpa only [he, ite_false] using hj

private theorem trace_upper_halfBall {x z : Vec d} {r : ℝ} (hr : 0 < r)
    (i : Fin d) (hi : x i = z i - r / 2)
    (ht : ∀ j, j ≠ i → x j ∈ Ioo (z j - r / 2) (z j + r / 2)) :
    ∃ ρ > 0, ∀ y ∈ Metric.ball x ρ, x i < y i → y ∈ openCube z r := by
  classical
  let V := univ.pi (fun j => if j = i then Iio (z j + r / 2)
    else Ioo (z j - r / 2) (z j + r / 2))
  have hV : IsOpen V := isOpen_set_pi finite_univ (fun j _ => by
    by_cases hj : j = i
    · rw [ite_eq_left hj]; exact isOpen_Iio
    · simp only [hj, ite_false, isOpen_Ioo])
  have hx : x ∈ V := mem_univ_pi.mpr fun j => by
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, mem_Iio, hi]
      linarith only [hr]
    · simpa only [hj, ite_false] using ht j hj
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hV x hx
  refine ⟨ρ, hρ, fun y hy hyi => trace_cube_mem.mpr fun j => ?_⟩
  have hj := mem_univ_pi.mp (hsub hy) j
  by_cases he : j = i
  · subst j
    rw [ite_eq_left rfl] at hj
    exact ⟨hi ▸ hyi, hj⟩
  · simpa only [he, ite_false] using hj

private theorem trace_face_closure {l u : Vec d} (hlt : ∀ j, l j < u j)
    (i : Fin d) (c : ℝ) :
    closure (univ.pi (fun j => if j = i then {c} else Ioo (l j) (u j)) : Set (Vec d)) =
      univ.pi (fun j => if j = i then {c} else Icc (l j) (u j)) := by
  classical
  rw [closure_pi_set]
  congr 1
  funext j
  by_cases hj : j = i
  · rw [ite_eq_left hj, ite_eq_left hj, closure_singleton]
  · rw [ite_eq_right hj, ite_eq_right hj, closure_Ioo (hlt j).ne]

private theorem trace_essential_side_limit {S : Set (Vec d)} (hS : MeasurableSet S)
    {w v : Vec d → ℝ} (hv : ContinuousOn v (closure S))
    (hae : w =ᵐ[volume.restrict S] v) {x : Vec d} (hx : x ∈ closure S)
    {P : Vec d → Prop} {ρ : ℝ} (hρ : 0 < ρ)
    (hside : ∀ y ∈ Metric.ball x ρ, P y → y ∈ S) :
    ∀ ε > 0, ∃ δ > 0, ∀ᵐ y ∂(volume : Measure (Vec d)),
      y ∈ Metric.ball x δ → P y → |w y - v x| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hvδ⟩ := Metric.continuousWithinAt_iff.mp (hv x hx) ε hε
  refine ⟨min δ ρ, lt_min hδ hρ, ?_⟩
  filter_upwards [(ae_restrict_iff' hS).mp hae] with y hy hyball hyP
  have hyS := hside y (Metric.ball_subset_ball (min_le_right ..) hyball) hyP
  rw [hy hyS, ← Real.dist_eq]
  exact hvδ (subset_closure hyS) (Metric.ball_subset_ball (min_le_left ..) hyball)

private theorem trace_localize_at {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (u : H1Function U) {x : Vec d} (hx : x ∈ U) :
    ∃ (w : H10Function (univ : Set (Vec d))) (ρ : ℝ), 0 < ρ ∧
      EqOn w.toH1Function.toFun u.toFun (Metric.ball x ρ) := by
  obtain ⟨a, ha, haU⟩ := Metric.isOpen_iff.mp hU.isOpen x hx
  have hsub := (Metric.closedBall_subset_ball (half_lt_self ha)).trans haU
  obtain ⟨χ, hχ, _, hχone, hχU⟩ :=
    exists_contDiff_one_on_compact_tsupport_subset
      (isCompact_closedBall x (a / 2)) hsub hU.isOpen
  have hχc : HasCompactSupport χ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport χ)
      (hU.isBoundedDomain.isBounded.subset hχU)
  obtain ⟨w, hw⟩ := WeakPoissonEquationOn.memH10_localizedMul_of_contDiff_hasCompactSupport_tsupport_subset
    hU (subset_univ U) hχ hχc hχU ⟨u, rfl⟩
  refine ⟨w, a / 2, half_pos ha, fun y hy => ?_⟩
  have hyone : χ y = 1 := hχone (Metric.ball_subset_closedBall hy)
  rw [hw]
  change χ y * u.toFun y = u.toFun y
  rw [hyone, one_mul]

private theorem trace_limit_with_localization {u w : Vec d → ℝ} {x : Vec d}
    {ρ : ℝ} (hρ : 0 < ρ) (hw : EqOn w u (Metric.ball x ρ))
    {P : Vec d → Prop} {a : ℝ}
    (hu : ∀ ε > 0, ∃ δ > 0, ∀ᵐ y ∂(volume : Measure (Vec d)),
      y ∈ Metric.ball x δ → P y → |u y - a| < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ᵐ y ∂(volume : Measure (Vec d)),
      y ∈ Metric.ball x δ → P y → |w y - a| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hlim⟩ := hu ε hε
  refine ⟨min δ ρ, lt_min hδ hρ, ?_⟩
  filter_upwards [hlim] with y hy hyball hyP
  rw [hw (Metric.ball_subset_ball (min_le_right ..) hyball)]
  exact hy (Metric.ball_subset_ball (min_le_left ..) hyball) hyP

/-- On the common closed face of two adjacent equal-side subcubes, the
continuous representatives of one ambient `H¹` function agree. -/
theorem eqOn_trace_adjacent_openCubes {Z zL zR : Vec d} {R r : ℝ} (hr : 0 < r)
    (i : Fin d) (hi : zL i + r / 2 = zR i - r / 2)
    (ht : ∀ j, j ≠ i → zL j = zR j)
    (hL : openCube zL r ⊆ openCube Z R) (hR : openCube zR r ⊆ openCube Z R)
    (u : H1Function (openCube Z R)) {vL vR : Vec d → ℝ}
    (hcL : ContinuousOn vL (closure (openCube zL r)))
    (hcR : ContinuousOn vR (closure (openCube zR r)))
    (haeL : u.toFun =ᵐ[volume.restrict (openCube zL r)] vL)
    (haeR : u.toFun =ᵐ[volume.restrict (openCube zR r)] vR) :
    EqOn vL vR (closure (openCube zL r) ∩ closure (openCube zR r)) := by
  classical
  let J (j : Fin d) := if j = i then {zL i + r / 2}
    else Ioo (zL j - r / 2) (zL j + r / 2)
  let F : Set (Vec d) := univ.pi J
  have hclF : closure F = closure (openCube zL r) ∩ closure (openCube zR r) := by
    rw [show closure F = univ.pi (fun j => if j = i then {zL i + r / 2}
        else Icc (zL j - r / 2) (zL j + r / 2)) from
      trace_face_closure (fun _ => by linarith only [hr]) i _]
    ext x
    rw [mem_univ_pi, mem_inter_iff, trace_cube_closure hr, trace_cube_closure hr]
    constructor
    · intro hx
      constructor <;> intro j <;> by_cases hj : j = i
      · subst j
        have h := hx i
        rw [ite_eq_left rfl, mem_singleton_iff] at h
        rw [h]
        exact ⟨by linarith only [hr], le_rfl⟩
      · simpa only [hj, ite_false] using hx j
      · subst j
        have h := hx i
        rw [ite_eq_left rfl, mem_singleton_iff] at h
        rw [h, hi]
        exact ⟨le_rfl, by linarith only [hr]⟩
      · simpa only [hj, ite_false, ht j hj] using hx j
    · rintro ⟨hxL, hxR⟩ j
      by_cases hj : j = i
      · subst j
        rw [ite_eq_left rfl, mem_singleton_iff]
        exact le_antisymm (hxL i).2 (hi ▸ (hxR i).1)
      · simpa only [hj, ite_false] using hxL j
  have hrel : EqOn vL vR F := by
    intro x hx
    have hmem := mem_univ_pi.mp hx
    have hxi : x i = zL i + r / 2 := by
      simpa only [J, ite_eq_left rfl, mem_singleton_iff] using hmem i
    have htan (j : Fin d) (hj : j ≠ i) : x j ∈ Ioo (zL j - r / 2) (zL j + r / 2) := by
      simpa only [J, hj, ite_false] using hmem j
    have hxcl : x ∈ closure (openCube zL r) ∩ closure (openCube zR r) :=
      hclF ▸ subset_closure hx
    have hxU : x ∈ openCube Z R := by
      have hl : Function.update x i (zL i) ∈ openCube zL r := trace_cube_mem.mpr fun j => by
        by_cases hj : j = i
        · subst j
          rw [Function.update_self]
          exact ⟨by linarith only [hr], by linarith only [hr]⟩
        · rw [Function.update_of_ne hj]
          exact htan j hj
      have hp : Function.update x i (zR i) ∈ openCube zR r := trace_cube_mem.mpr fun j => by
        by_cases hj : j = i
        · subst j
          rw [Function.update_self]
          exact ⟨by linarith only [hr], by linarith only [hr]⟩
        · rw [Function.update_of_ne hj, ← ht j hj]
          exact htan j hj
      refine trace_cube_mem.mpr fun j => ?_
      by_cases hj : j = i
      · subst j
        have ha := trace_cube_mem.mp (hL hl) i
        have hb := trace_cube_mem.mp (hR hp) i
        rw [Function.update_self] at ha hb
        exact ⟨by linarith only [ha.1, hxi, hr], by linarith only [hb.2, hxi, hr, hi]⟩
      · have ha := trace_cube_mem.mp (hL hl) j
        rwa [Function.update_of_ne hj] at ha
    obtain ⟨ρL, hρL, hsideL⟩ := trace_lower_halfBall hr i hxi htan
    obtain ⟨ρR, hρR, hsideR⟩ := trace_upper_halfBall hr i (hxi.trans hi)
      (fun j hj => by simpa only [← ht j hj] using htan j hj)
    obtain ⟨w, ρ, hρ, hw⟩ := trace_localize_at (trace_openCube_domain Z R) u hxU
    exact trace_eq_of_essential_halfBall_limits w i x (vL x) (vR x)
      (trace_limit_with_localization hρ hw
        (trace_essential_side_limit (isOpen_trace_openCube zL r).measurableSet
          hcL haeL hxcl.1 hρL hsideL))
      (trace_limit_with_localization hρ hw
        (trace_essential_side_limit (isOpen_trace_openCube zR r).measurableSet
          hcR haeR hxcl.2 hρR hsideR))
  rw [← hclF]
  exact hrel.of_subset_closure (hcL.mono (hclF ▸ inter_subset_left))
    (hcR.mono (hclF ▸ inter_subset_right)) subset_closure subset_rfl

private theorem trace_zero_on_closed_face {z : Vec d} {r : ℝ} (hr : 0 < r)
    (u : H10Function (openCube z r)) {v : Vec d → ℝ}
    (hv : ContinuousOn v (closure (openCube z r)))
    (hae : u.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)] v)
    (i : Fin d) (c : ℝ) (hc : c = z i - r / 2 ∨ c = z i + r / 2) :
    EqOn v 0 (univ.pi (fun j => if j = i then {c}
      else Icc (z j - r / 2) (z j + r / 2))) := by
  classical
  let F : Set (Vec d) := univ.pi (fun j => if j = i then {c}
    else Ioo (z j - r / 2) (z j + r / 2))
  rw [← trace_face_closure (fun _ => by linarith only [hr]) i c]
  have hsub : closure F ⊆ closure (openCube z r) := by
    intro x hx
    rw [show closure F = _ from trace_face_closure (fun _ => by linarith only [hr]) i c] at hx
    refine (trace_cube_closure hr).2 fun j => ?_
    have hj := mem_univ_pi.mp hx j
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, mem_singleton_iff] at hj
      rw [hj]
      rcases hc with h | h <;> rw [h]
      · exact ⟨le_rfl, by linarith only [hr]⟩
      · exact ⟨by linarith only [hr], le_rfl⟩
    · simpa only [hji, ite_false] using hj
  have hQ := (isOpen_trace_openCube z r).measurableSet
  let w := u.extendByZeroToOpenSuperset hQ isOpen_univ (subset_univ _)
  have hext : w.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)] v := by
    filter_upwards [ae_restrict_mem hQ, hae] with y hy hye
    rw [H10Function.extendByZeroToOpenSuperset_toFun,
      H10Function.zeroExtension_apply_of_mem _ hy, hye]
  have hF : EqOn v 0 F := by
    intro x hx
    have hxi : x i = c := by
      have h := mem_univ_pi.mp hx i
      rwa [ite_eq_left rfl, mem_singleton_iff] at h
    have ht (j : Fin d) (hj : j ≠ i) : x j ∈ Ioo (z j - r / 2) (z j + r / 2) := by
      simpa only [hj, ite_false] using mem_univ_pi.mp hx j
    have hxcl := hsub (subset_closure hx)
    change v x = 0
    rcases hc with hlow | hhigh
    · have hxi' := hxi.trans hlow
      obtain ⟨ρ, hρ, hside⟩ := trace_upper_halfBall hr i hxi' ht
      symm
      refine trace_eq_of_essential_halfBall_limits w i x 0 (v x) ?_
        (trace_essential_side_limit hQ hv hext hxcl hρ hside)
      intro ε hε
      refine ⟨1, one_pos, Filter.Eventually.of_forall (fun y _ hy => ?_)⟩
      have hyQ : y ∉ openCube z r := fun hyQ =>
        (not_lt_of_ge ((trace_cube_mem.mp hyQ i).1.le)) (hy.trans_eq hxi')
      rw [H10Function.extendByZeroToOpenSuperset_toFun,
        H10Function.zeroExtension_apply_of_not_mem _ hyQ, sub_zero, abs_zero]
      exact hε
    · have hxi' := hxi.trans hhigh
      obtain ⟨ρ, hρ, hside⟩ := trace_lower_halfBall hr i hxi' ht
      refine trace_eq_of_essential_halfBall_limits w i x (v x) 0
        (trace_essential_side_limit hQ hv hext hxcl hρ hside) ?_
      intro ε hε
      refine ⟨1, one_pos, Filter.Eventually.of_forall (fun y _ hy => ?_)⟩
      have hyQ : y ∉ openCube z r := fun hyQ =>
        (not_lt_of_ge ((trace_cube_mem.mp hyQ i).2.le)) (hxi'.symm.trans_lt hy)
      rw [H10Function.extendByZeroToOpenSuperset_toFun,
        H10Function.zeroExtension_apply_of_not_mem _ hyQ, sub_zero, abs_zero]
      exact hε
  exact hF.of_subset_closure (hv.mono hsub) continuousOn_const subset_closure subset_rfl

/-- A continuous representative of a cube Dirichlet function vanishes at
every point of the boundary. -/
theorem eq_zero_trace_openCube_boundary {z : Vec d} {r : ℝ} (hr : 0 < r)
    (u : H10Function (openCube z r)) {v : Vec d → ℝ}
    (hv : ContinuousOn v (closure (openCube z r)))
    (hae : u.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)] v)
    {x : Vec d} (hx : x ∈ closure (openCube z r)) (hxQ : x ∉ openCube z r) :
    v x = 0 := by
  classical
  rw [trace_cube_mem, not_forall] at hxQ
  obtain ⟨i, hi⟩ := hxQ
  have hxcl := (trace_cube_closure hr).1 hx
  have he : x i = z i - r / 2 ∨ x i = z i + r / 2 := by
    rcases (hxcl i).1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (le_antisymm (hxcl i).2 (le_of_not_gt (fun h' => hi ⟨h, h'⟩)))
  refine trace_zero_on_closed_face hr u hv hae i (x i) he (mem_univ_pi.mpr fun j => ?_)
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl, mem_singleton_iff]
  · simpa only [hj, ite_false] using hxcl j

/-- The continuous representative of an `H¹₀` function on a triadic cube
vanishes on the boundary. -/
theorem eq_zero_trace_triadicCube_boundary {M : ℕ+}
    (u : H10Function (triadicCube d M : Set (Vec d))) {v : Vec d → ℝ}
    (hv : ContinuousOn v (closure (triadicCube d M : Set (Vec d))))
    (hae : u.toH1Function.toFun =ᵐ[volume.restrict (triadicCube d M : Set (Vec d))] v)
    {x : Vec d} (hx : x ∈ closure (triadicCube d M : Set (Vec d)))
    (hxQ : x ∉ (triadicCube d M : Set (Vec d))) : v x = 0 :=
  eq_zero_trace_openCube_boundary (by positivity : 0 < (3 : ℝ) ^ (M : ℕ)) u hv hae hx hxQ

end SpontaneousStochasticity.Trace
