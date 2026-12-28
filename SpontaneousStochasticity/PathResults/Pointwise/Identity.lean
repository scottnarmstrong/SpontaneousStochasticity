module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.PathResults.Pointwise.Moving
import SpontaneousStochasticity.PathResults.Pointwise.Green
import SpontaneousStochasticity.PathResults.Pointwise.Projection

/-! # Exact cancellation in the derivative of the moving potential -/

open Homogenization MeasureTheory MarkovProcess Set Filter Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace SpontaneousStochasticity.PathResults.Pointwise
open Viscous Sharp Sharp.Green
public section
noncomputable section

variable {d : ℕ} {Q : Set (Vec d)} {L : Vec d → PathLaw d}
  {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)}
  {z x : Vec d} {r a h : ℝ}

variable {f : Wave d} {G : Wave d → Wave d} {p : ℂ →L[ℝ] ℝ}

private theorem slices {F : ℝ → Wave d}
    (hc : ContinuousOn (Function.uncurry F) (Ici 0 ×ˢ closure Q))
    {s : ℝ} (hs : 0 ≤ s) : ContinuousOn (F s) (closure Q) :=
  hc.comp (f := fun y => (s,y)) (continuousOn_const.prodMk continuousOn_id)
    (fun _ hy => ⟨hs, hy⟩)

/-- The scaled first and second Laplacians give the moving load and,
after another factor of diffusivity, its velocity in the uniform norm. -/
private theorem heat_curves (hQ : IsOpen Q) (hc : IsCompact (closure Q))
    (p : ℂ →L[ℝ] ℝ) (a h : ℝ) (U V : ℝ → Wave d)
    (cu : ContinuousOn (Function.uncurry U) (Ici 0 ×ˢ closure Q))
    (cv : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ closure Q))
    (zu : ∀ s ∈ Ici (0 : ℝ), ∀ y ∈ closure Q, y ∉ Q → U s y = 0)
    (zv : ∀ s ∈ Ici (0 : ℝ), ∀ y ∈ closure Q, y ∉ Q → V s y = 0)
    (du : ∀ s ∈ Ici (0 : ℝ), ∀ y ∈ closure Q,
      HasDerivWithinAt (fun t => U t y) ((a : ℂ) * V s y) (Ici 0) s) :
    ∃ u v : ℝ → Space d, ContinuousOn u (Icc 0 h) ∧ ContinuousOn v (Icc 0 h) ∧
      (∀ s ∈ Icc 0 h, ⇑(u s) = Q.indicator (fun y => a * p (U s y))) ∧
      (∀ s ∈ Icc 0 h, ⇑(v s) = Q.indicator (fun y => a * p (V s y))) ∧
      ∀ s ∈ Ioo 0 h, HasDerivAt u (a • v s) s := by
  obtain ⟨u, hu, eu⟩ := extend_curve hQ hc (F := fun s y => a * p (U s y))
    (continuousOn_const.mul (p.continuous.comp_continuousOn cu))
    (fun s hs y hy ho => by rw [zu s hs y hy ho, map_zero, mul_zero]) h
  obtain ⟨v, hv, ev⟩ := extend_curve hQ hc (F := fun s y => a * p (V s y))
    (continuousOn_const.mul (p.continuous.comp_continuousOn cv))
    (fun s hs y hy ho => by rw [zv s hs y hy ho, map_zero, mul_zero]) h
  refine ⟨u, v, hu, hv, eu, ev, uniform_deriv (v := fun t => a • v t) hu
    ((continuousOn_const (c := a)).smul hv) ?_⟩
  intro s hs y
  rw [BoundedContinuousFunction.smul_apply, ev s (Ioo_subset_Icc_self hs)]
  by_cases hy : y ∈ Q
  · rw [indicator_of_mem hy]
    have hd := (du s hs.1.le y (subset_closure hy)).hasDerivAt (Ici_mem_nhds hs.1)
    have he := (p.hasFDerivAt.comp_hasDerivAt s hd).const_mul a
    rw [← Complex.real_smul, map_smul, smul_eq_mul] at he
    apply he.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    rw [eu t ht, indicator_of_mem hy]
    rfl
  rw [indicator_of_notMem hy, smul_zero]
  apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
  rw [eu t ht, indicator_of_notMem hy]

private theorem scalar_formula [NeZero d] (hop : greenOperatorStmt) (heat : dirichletHeatStmt)
    (hd : 2 ≤ d) (hL : IsViscousPathFamily hg j ν L) (hr : 0 < r) (ha : 0 < a)
    (hG : greenDifference (openCube z r) ν a (anchoredStream hg j) G)
    (hh : 0 < h) (hf : smoothTest (openCube z r) f) (hx : x ∈ openCube z r)
    (hp : p = Complex.reCLM ∨ p = Complex.imCLM) :
    let F := dirichletHeat z r a f
    let P := killedAt (openCube z r) L
    let U := fun s => P s (G (lap (lap (F (h-s))))) x
    ContinuousOn (fun s => p (U s)) (Icc 0 h) ∧
      p (P h f x) - p (F h x) =
        a * p (P h (G (lap f)) x) - a * p (G (lap (F h)) x) +
          a^2 * ∫ s in Ioc 0 h, p (U s) := by
  let Q := openCube z r
  let F := dirichletHeat z r a f
  let P := killedAt Q L
  let U := fun s => P s (G (lap (lap (F (h-s))))) x
  have hQ := (viscousCube_domain z r).1
  have hc := compact_cube z r
  obtain ⟨h0, _, _, _, _, hi⟩ := heat d hd z r a hr ha f hf
  obtain ⟨u, v, cu, cv, eu, ev, du⟩ := heat_curves hQ hc p a h
    (fun t => lap (F t)) (fun t => lap (lap (F t))) (hi 1).1 (hi 2).1
    (fun t ht => ((hi 1).2 t ht).2.1) (fun t ht => ((hi 2).2 t ht).2.1)
    (fun t ht => ((hi 1).2 t ht).2.2.2.1)
  obtain ⟨B, hB⟩ := exists_operator hd hL z hr
  let T := trans hQ L x
  let k := fun s => T s (u (h-s)) + a * T s (B (v (h-s)))
  have hz (s) (hs : s ∈ Icc 0 h) (y) (hy : y ∉ Q) : u s y = 0 := by
    rw [eu s hs, indicator_of_notMem hy]
  obtain ⟨ck, e⟩ := moving hd hL hr hh hx (B := B) hB cu cv hz du
  have c1 (s) (hs : 0 ≤ s) : ContinuousOn (lap (F s)) (closure Q) :=
    slices (F := fun t => lap (F t)) (hi 1).1 hs
  have m1 (s) (hs : 0 ≤ s) := mem_cube hQ hc (c1 s hs)
  have m2 (s) (hs : 0 ≤ s) : MemLp (lap (lap (F s))) ∞ (volume.restrict Q) :=
    mem_cube hQ hc (slices (F := fun t => lap (lap (F t))) (hi 2).1 hs)
  have hall := (green_properties hop hd hr ha hG).2
  have e1 (s) (hs : s ∈ Icc 0 h) := project_potential hop hd hL hr ha hG
    (B := B) hB hp (m1 s hs.1) (g := F s) (((hi 0).2 s hs.1).2.2.2.2) (eu s hs)
  have e2 (s) (hs : s ∈ Icc 0 h) := project_potential hop hd hL hr ha hG
    (B := B) hB hp (m2 s hs.1) (g := lap (F s)) (((hi 1).2 s hs.1).2.2.2.2) (ev s hs)
  have ek : EqOn k (fun s => a^2 * p (U s)) (Icc 0 h) := by
    intro s hs
    have ht := reverse_mem hs
    have et := trans_project (L := L) hQ hc (c1 _ ht.1) (u := u (h-s)) (p := p) (a := a)
      (fun y hy => by rw [eu _ ht, indicator_of_mem hy]) s x
    have eb := trans_difference (L := L) hQ hc ((hall _ (m2 _ ht.1)).1.continuousOn)
      (c1 _ ht.1) (e2 _ ht) s x
    dsimp only [k, T, U, P]
    rw [et, eb]
    ring
  have cont : ContinuousOn (fun s => p (U s)) (Icc 0 h) := by
    have c : ContinuousOn (fun s => a^2 * p (U s)) (Icc 0 h) := ck.congr ek.symm
    apply (continuousOn_const (c := (a^2)⁻¹) |>.mul c).congr
    intro t _
    exact (inv_mul_cancel_left₀ (pow_ne_zero 2 ha.ne') _).symm
  have ein : (∫ s in Ioc 0 h, k s) = a^2 * ∫ s in Ioc 0 h, p (U s) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc (ek.mono Ioc_subset_Icc_self)
  have e0 := trans_difference (L := L) hQ hc ((hall _ (m1 0 le_rfl)).1.continuousOn)
    (slices (F := F) (hi 0).1 le_rfl) (e1 0 (left_mem_Icc.mpr hh.le)) h x
  have eq0 : EqOn (F 0) f Q := h0.mono subset_closure
  rw [killed_eq hQ eq0, green_congr hop hd hr ha hG (m1 0 le_rfl) (lap_eqOn hQ eq0)] at e0
  change T h (B (u 0)) = B (u h) x - ∫ s in Ioc 0 h, k s at e
  rw [ein, e1 h (right_mem_Icc.mpr hh.le) x hx] at e
  refine ⟨cont, ?_⟩
  change p (P h f x) - p (F h x) = a * p (P h (G (lap f)) x) - a * p (G (lap (F h)) x) +
    a^2 * ∫ s in Ioc 0 h, p (U s)
  change T h (B (u 0)) = a * p (P h (G (lap f)) x) - p (P h f x) at e0
  linarith only [e, e0]

/-- Lemma 9.1. Integrate the derivative of the moving Green potential and
evaluate its endpoints to compare the killed and Dirichlet semigroups. -/
theorem pointwise_identity [NeZero d] (hop : greenOperatorStmt) (heat : dirichletHeatStmt)
    (hd : 2 ≤ d) (hL : IsViscousPathFamily hg j ν L) (hr : 0 < r) (ha : 0 < a)
    (hG : greenDifference (openCube z r) ν a (anchoredStream hg j) G)
    (hh : 0 < h) (hf : smoothTest (openCube z r) f) (hx : x ∈ openCube z r) :
    let F := dirichletHeat z r a f
    let P := killedAt (openCube z r) L
    let U := fun s => P s (G (lap (lap (F (h-s))))) x
    IntegrableOn U (Ioc 0 h) ∧
      P h f x - F h x =
        (a : ℂ) * P h (G (lap f)) x - (a : ℂ) * G (lap (F h)) x +
          (a : ℂ)^2 * ∫ s in Ioc 0 h, U s := by
  let F := dirichletHeat z r a f
  let P := killedAt (openCube z r) L
  let U := fun s => P s (G (lap (lap (F (h-s))))) x
  have H := fun (q : ℂ →L[ℝ] ℝ) (hq : q = Complex.reCLM ∨ q = Complex.imCLM) =>
    scalar_formula hop heat hd hL hr ha hG hh hf hx hq
  have cr : ContinuousOn (fun s => (U s).re) (Icc 0 h) := (H _ (Or.inl rfl)).1
  have ci : ContinuousOn (fun s => (U s).im) (Icc 0 h) := (H _ (Or.inr rfl)).1
  have cu : ContinuousOn U (Icc 0 h) := by
    refine ((Complex.continuous_ofReal.comp_continuousOn cr).add
      ((Complex.continuous_ofReal.comp_continuousOn ci).mul
        (continuousOn_const (c := Complex.I)))).congr ?_
    exact fun s _ => (Complex.re_add_im (U s)).symm
  have hi : IntegrableOn U (Ioc 0 h) := cu.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine ⟨hi, ?_⟩
  have eq (q : ℂ →L[ℝ] ℝ) (hq : q = Complex.reCLM ∨ q = Complex.imCLM) :
      q (P h f x - F h x) =
        q ((a : ℂ) * P h (G (lap f)) x - (a : ℂ) * G (lap (F h)) x +
          (a : ℂ)^2 * ∫ s in Ioc 0 h, U s) := by
    rw [← Complex.ofReal_pow, ← Complex.real_smul, ← Complex.real_smul, ← Complex.real_smul,
      map_sub, map_add, map_sub, map_smul, map_smul, map_smul, ← q.integral_comp_comm hi]
    exact (H q hq).2
  exact Complex.ext (eq _ (Or.inl rfl)) (eq _ (Or.inr rfl))

end
end
end SpontaneousStochasticity.PathResults.Pointwise
