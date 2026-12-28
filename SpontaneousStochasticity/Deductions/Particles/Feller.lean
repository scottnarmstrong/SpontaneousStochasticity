module

public import SpontaneousStochasticity.Coverage.Particles.Transition
public import MarkovProcess.Feller.Semigroup
public import SpontaneousStochasticity.Deductions.Particles.Tensors
import Mathlib.MeasureTheory.Integral.Pi

/-! # The product Feller semigroup by tensor approximation -/

public section

namespace SpontaneousStochasticity.Deductions.Particles

open Coverage Filter MarkovProcess MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ZeroAtInfty

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S] [T2Space S] [LocallyCompactSpace S]

variable {n : ℕ} (K : SubMarkovKernelSemigroup S) (hc : K.IsConservative)

omit [T2Space S] [LocallyCompactSpace S] in
/-- The transition integral of a tensor factors into the one-coordinate integrals. -/
theorem tensor_integral (hK : K.MapsC0) (t : ℝ≥0) (f : Fin n → C₀(S, ℝ))
    (x : Fin n → S) :
    kernelIntegral (particles_product_semigroup K hc t) (tensor f) x =
      tensor (fun i => K.c0Operator hK t (f i)) x := by
  let : IsMarkovKernel (K t) := hc.isMarkovKernel t
  rw [kernelIntegral, particles_product_semigroup_apply]
  simp only [tensor_apply, SubMarkovKernelSemigroup.c0Operator_apply, kernelIntegral]
  exact integral_fintype_prod_eq_prod (fun i => f i)

omit [T2Space S] [LocallyCompactSpace S] in
private theorem span_integral (hK : K.MapsC0) (t : ℝ≥0) (f : C₀(Fin n → S, ℝ))
    (hf : f ∈ tensorSpan) :
    ∃ g : C₀(Fin n → S, ℝ), ∀ x,
      kernelIntegral (particles_product_semigroup K hc t) f x = g x := by
  let P := particles_product_semigroup (n := n) K hc
  let : IsMarkovKernel (P t) := (particles_product_conservative K hc).isMarkovKernel t
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    exact ⟨tensor (fun i => K.c0Operator hK t (a i)), tensor_integral K hc hK t a⟩
  | zero => exact ⟨0, fun x => integral_zero _ _⟩
  | add f g _ _ hf hg =>
    obtain ⟨u, hu⟩ := hf
    obtain ⟨v, hv⟩ := hg
    refine ⟨u + v, fun x => ?_⟩
    change (∫ y, f y + g y ∂P t x) = u x + v x
    have hfI : Integrable f (P t x) := f.toBCF.integrable _
    have hgI : Integrable g (P t x) := g.toBCF.integrable _
    rw [integral_add hfI hgI]
    exact congrArg₂ (· + ·) (hu x) (hv x)
  | smul a f _ hf =>
    obtain ⟨u, hu⟩ := hf
    refine ⟨a • u, fun x => ?_⟩
    change (∫ y, a • f y ∂P t x) = a • u x
    rw [integral_smul]
    exact congrArg (a • ·) (hu x)

omit [T2Space S] [LocallyCompactSpace S] in
private theorem integral_contracts (t : ℝ≥0) (f g : C₀(Fin n → S, ℝ)) (x : Fin n → S) :
    ‖kernelIntegral (particles_product_semigroup K hc t) f x -
      kernelIntegral (particles_product_semigroup K hc t) g x‖ ≤ ‖f - g‖ := by
  let P := particles_product_semigroup (n := n) K hc
  let : IsMarkovKernel (P t) := (particles_product_conservative K hc).isMarkovKernel t
  change ‖(∫ y, f y ∂P t x) - ∫ y, g y ∂P t x‖ ≤ _
  have hfI : Integrable f (P t x) := f.toBCF.integrable _
  have hgI : Integrable g (P t x) := g.toBCF.integrable _
  rw [← integral_sub hfI hgI]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P t x) (f := fun y => f y - g y)
      (C := ‖f-g‖) (ae_of_all _ fun y => (f - g).toBCF.norm_coe_le_norm y)

/-- Contractivity extends the spatial Feller property from the tensor span to all of C₀. -/
theorem product_mapsC0 (hK : K.MapsC0) :
    (particles_product_semigroup (n := n) K hc).MapsC0 := by
  intro t f
  let F := kernelIntegral (particles_product_semigroup K hc t) f
  have approx (ε : ℝ) (hε : 0 < ε) : ∃ g : C₀(Fin n → S, ℝ), ∀ x, ‖F x - g x‖ < ε := by
    obtain ⟨u, hu, hn⟩ := exists_tensorSpan_near f hε
    obtain ⟨g, hg⟩ := span_integral K hc hK t u hu
    refine ⟨g, fun x => ?_⟩
    rw [← hg]
    exact (integral_contracts K hc t f u x).trans_lt (by rwa [norm_sub_rev])
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨g, hg⟩ := approx (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (g.continuous.tendsto x) (ε / 3) (by positivity)] with y hy
    rw [dist_eq_norm] at hy ⊢
    change ‖g y - g x‖ < ε / 3 at hy
    calc
      ‖F y - F x‖ ≤ ‖F y - g y‖ + ‖g y - g x‖ + ‖g x - F x‖ := by
        rw [show F y - F x = (F y - g y + (g y - g x)) + (g x - F x) by ring]
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < ε := by rw [norm_sub_rev (g x)]; linarith [hg x, hg y]
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨g, hg⟩ := approx (ε / 2) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (zero_at_infty g) (ε / 2) (by positivity)] with x hx
    rw [dist_zero_right] at hx ⊢
    calc
      ‖F x‖ ≤ ‖F x - g x‖ + ‖g x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (F x - g x) (g x)
      _ < ε := by linarith [hg x]

private theorem span_orbit (hK : K.IsFellerKernelSemigroup)
    (hP : (particles_product_semigroup (n := n) K hc).MapsC0)
    (f : C₀(Fin n → S, ℝ)) (hf : f ∈ tensorSpan) :
    Continuous (fun t => (particles_product_semigroup K hc).c0Operator hP t f) := by
  let P := particles_product_semigroup (n := n) K hc
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    have he (t : ℝ≥0) : P.c0Operator hP t (tensor a) =
        tensor (fun i => K.c0Operator hK.mapsC0 t (a i)) := by
      ext x
      exact tensor_integral K hc hK.mapsC0 t a x
    change Continuous (fun t => P.c0Operator hP t (tensor a))
    simp_rw [he]
    exact continuous_tensor.comp (continuous_pi fun i => hK.hasContinuousC0Orbits (a i))
  | zero => simpa only [map_zero] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : C₀(Fin n → S, ℝ))))
  | add f g _ _ hf hg =>
    exact (hf.add hg).congr (fun t => (map_add (P.c0Operator hP t) f g).symm)
  | smul a f _ hf =>
    exact ((continuous_const (y := a)).smul hf).congr (fun t => (map_smul (P.c0Operator hP t) a f).symm)

/-- Corollary 8.3, the product Feller property follows by tensor approximation and contraction. -/
theorem product_feller (hK : K.IsFellerKernelSemigroup) :
    (particles_product_semigroup (n := n) K hc).IsFellerKernelSemigroup := by
  let P := particles_product_semigroup (n := n) K hc
  let hP := product_mapsC0 (n := n) K hc hK.mapsC0
  refine ⟨hP, fun f => continuous_iff_continuousAt.mpr fun s => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg, hnear⟩ := exists_tensorSpan_near f (show 0 < ε / 3 by positivity)
  have hcont := span_orbit K hc hK hP g hg
  have hb (t : ℝ≥0) : ‖P.c0Operator hP t f - P.c0Operator hP t g‖ < ε / 3 := by
    rw [← map_sub]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (P.norm_c0Operator_le hP t) (norm_nonneg (f-g)))).trans_lt (by rwa [norm_sub_rev])
  filter_upwards [Metric.tendsto_nhds.mp (hcont.tendsto s) (ε / 3) (by positivity)] with t ht
  rw [dist_eq_norm] at ht ⊢
  let a := P.c0Operator hP t f
  let b := P.c0Operator hP t g
  let c := P.c0Operator hP s g
  let d := P.c0Operator hP s f
  change ‖a - d‖ < ε
  have he : ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := by
    rw [show a - d = (a - b + (b - c)) + (c - d) by abel]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [norm_sub_rev c d] at he
  exact he.trans_lt (by linarith only [hb t, hb s, ht])

end SpontaneousStochasticity.Deductions.Particles
