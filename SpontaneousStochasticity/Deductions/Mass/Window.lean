module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
public import SpontaneousStochasticity.Interfaces.Energyform
public import SpontaneousStochasticity.Statements.Defs.Yaglom.TotalDissipation
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WindowSup
public import SpontaneousStochasticity.Statements.Defs.Yaglom.H1Pair
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsWholeSpaceWeakResolvent
public import SpontaneousStochasticity.Energyform.WeakOperators
import Mathlib.MeasureTheory.Function.L2Space

/-! # The whole-space energy limit and its comparison with a window -/

public section

namespace SpontaneousStochasticity.Deductions.Mass

open Algsuperdiff.Frozen.Assumptions Filter Homogenization Homogenization.Book.Ch02
  MarkovProcess MeasureTheory TopologicalSpace Yaglom CurrentResults
open scoped Distributions ENNReal Topology RealInnerProductSpace

theorem mass_window_memLp {d : ℕ} (u : WholeL2 d) : MemLp (⇑u) 2 volume := by
  simpa only [Measure.restrict_univ] using Lp.memLp u

private theorem mass_window_bound_ae {d : ℕ} (chi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    ∀ᵐ x ∂volume, ‖chi x‖ ≤ windowSup chi := by
  have hm := chi.continuous.memLp_of_hasCompactSupport (μ := volume) (p := ∞)
    chi.hasCompactSupport
  have h := ae_le_eLpNormEssSup (f := ⇑chi) (μ := volume)
  rw [← eLpNorm_exponent_top hm.aestronglyMeasurable] at h
  filter_upwards [h] with x hx
  simpa only [windowSup, toReal_enorm] using
    ENNReal.toReal_mono hm.eLpNorm_lt_top.ne hx

theorem mass_energy_integrable {d : ℕ} (z : H1Pair d) (nu : PosReal) :
    Integrable (fun x => nu.1 * ‖z.2 x‖ ^ 2) := ((Lp.memLp z.2).norm.integrable_sq).const_mul _

theorem mass_window_energy_integrable {d : ℕ} (z : H1Pair d) (nu : PosReal)
    (chi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    Integrable (fun x => chi x * (nu.1 * ‖z.2 x‖ ^ 2)) :=
  (mass_energy_integrable z nu).bdd_mul chi.continuous.aestronglyMeasurable
    (mass_window_bound_ae chi)

private theorem mass_energy_integral {d : ℕ} (z : H1Pair d) (nu : PosReal) :
    (∫ x, nu.1 * ‖z.2 x‖ ^ 2) = nu.1 * ‖z.2‖ ^ 2 := by
  rw [integral_const_mul, ← real_inner_self_eq_norm_sq (x := z.2), L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem mass_grad_ae {d : ℕ} (w : H1Function (Set.univ : Set (Vec d))) :
    ⇑(Energyform.wholeGradientIso w.gradToHilbertVectorL2) =ᵐ[volume]
      (fun x => HilbertVec.ofVec (w.grad x)) := by
  have hw := w.coeFn_gradToHilbertVectorL2
  change _ =ᵐ[volume.restrict (Set.univ : Set (Vec d))] _ at hw
  rw [Measure.restrict_univ] at hw
  exact (Energyform.wholeGradientIso_ae w.gradToHilbertVectorL2).trans hw

private theorem mass_pair_weak {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : PosReal) (f : WholeL2 d) (w : H1Function (Set.univ : Set (Vec d)))
    (hw : ∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
      (∫ x, (w.toScalarL2 x - f x) * phi x) =
        -(∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (w.grad x))
          (fun i => fderiv ℝ (⇑phi) x (basisVec i)))) :
    IsWholeSpaceWeakResolvent hg j nu 1 f
      (w.toScalarL2, Energyform.wholeGradientIso w.gradToHilbertVectorL2) := by
  refine ⟨(Energyform.wholeWeakGradient_iff_graph
    (w.toScalarL2, w.gradToHilbertVectorL2)).2 (h1_pair_mem_h1GraphClosedSubmodule w), ?_⟩
  intro phi
  have hphi := phi.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
    phi.hasCompactSupport
  have ht := hw phi
  have hsub := integral_sub ((mass_window_memLp w.toScalarL2).integrable_mul hphi)
    ((mass_window_memLp f).integrable_mul hphi)
  change (∫ x, w.toScalarL2 x * phi x - f x * phi x) =
    (∫ x, w.toScalarL2 x * phi x) - ∫ x, f x * phi x at hsub
  simp only [sub_mul, hsub] at ht
  simp only [one_mul]
  have hflux := integral_congr_ae ((mass_grad_ae w).mono fun x hx =>
    congrArg (fun D => vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x)
      (WithLp.ofLp D)) (fun i => fderiv ℝ (⇑phi) x (basisVec i))) hx)
  rw [hflux]
  change (∫ x, w.toScalarL2 x * phi x) +
    (∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (w.grad x))
      (fun i => fderiv ℝ (⇑phi) x (basisVec i))) = _
  linarith only [ht]

/-- The energy identity for the unit resolvent passes to the graph pair. -/
theorem mass_energy_limit {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hres : Interfaces.Energyform.dissResolventStmt)
    (u v : WholeL2 d) (w : PosReal → H1Function (Set.univ : Set (Vec d)))
    (hw : ∀ nu, UnitSolution (anchoredStream hg j) ⊤ (u - v) nu (w nu))
    (hlim : Tendsto (fun nu => (w nu).toScalarL2) rightZero (𝓝 u)) :
    Tendsto (fun nu => nu.1 * ‖Energyform.wholeGradientIso (w nu).gradToHilbertVectorL2‖ ^ 2)
      rightZero (𝓝 (totalDissipation u v)) := by
  have he (nu : PosReal) :
      nu.1 * ‖Energyform.wholeGradientIso (w nu).gradToHilbertVectorL2‖ ^ 2 =
        inner ℝ (u - v) (w nu).toScalarL2 - ‖(w nu).toScalarL2‖ ^ 2 := by
    have hweak := mass_pair_weak hg j nu (u - v) (w nu) (by
      have h := (hw nu).2
      simpa only [Opens.coe_top, setIntegral_univ] using h)
    have h := hres.2.2 d hd gamma hg j nu 1 one_pos (u - v) _ hweak
    rw [L2.inner_def, setIntegral_univ]
    simp only [one_mul, RCLike.inner_apply, conj_trivial, mul_comm] at h ⊢
    linarith only [h]
  have htarget : inner ℝ (u - v) u - ‖u‖ ^ 2 = totalDissipation u v := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, totalDissipation, scalarProduct,
      L2.inner_def, setIntegral_univ]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [← htarget]
  exact ((tendsto_const_nhds.inner hlim).sub (hlim.norm.pow 2)).congr (fun nu => (he nu).symm)

/-- Each nonnegative compact window captures at most its essential supremum
times the total dissipation (Proposition 12.5). -/
theorem graph_mass_window_bound {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hres : Interfaces.Energyform.dissResolventStmt)
    (L : Vec d → PathLaw d) (hgraph : GraphFacts gamma (anchoredStream hg j) L)
    (hdefect : DefectLimits hg j L)
    (u v : WholeL2 d) (hu : HasPathGeneratorValue L ⊤ u v)
    (chi : 𝓓((⊤ : Opens (Vec d)), ℝ)) (hchi : ∀ x, 0 ≤ chi x) :
    ∃ D : ℝ, IsLocalDissipation gamma (anchoredStream hg j) u v chi D ∧
      0 ≤ D ∧ D ≤ windowSup chi * totalDissipation u v := by
  have hG : Interfaces.Domain.isScalarGeneratorDomainSet (⊤ : Opens (Vec d)) := Or.inl rfl
  obtain ⟨⟨w, hwlim, hw⟩, _, _, _⟩ := hgraph ⊤ hG u v hu
  have hsol nu := (hw nu).1
  have henergy := mass_energy_limit hd hg j hres u v w hsol hwlim
  obtain ⟨I, hI⟩ := hdefect.1
  obtain ⟨hs, hdef⟩ := hdefect.2 I hI
  obtain ⟨_, D, hD, hDpos, hlim, _⟩ := hdef ⊤ hG u v hu w hsol chi hchi
  let s := fun n => Cellprob.cellDyadicViscosity (I n)
  let z (nu : PosReal) : H1Pair d :=
    ((w nu).toScalarL2, Energyform.wholeGradientIso (w nu).gradToHilbertVectorL2)
  have he (n : ℕ) :
      (∫ x in ((⊤ : Opens (Vec d)) : Set (Vec d)),
        chi x * (s n).1 * vecNormSq ((w (s n)).grad x)) =
      ∫ x, chi x * ((s n).1 * ‖(z (s n)).2 x‖ ^ 2) := by
    simp only [Opens.coe_top, setIntegral_univ]
    apply integral_congr_ae
    filter_upwards [mass_grad_ae (w (s n))] with x hx
    change _ = chi x * ((s n).1 * ‖Energyform.wholeGradientIso (w (s n)).gradToHilbertVectorL2 x‖ ^ 2)
    rw [hx, HilbertVec.norm_sq_ofVec, mul_assoc]
    rfl
  have hlim' : Tendsto (fun n => ∫ x, chi x * ((s n).1 * ‖(z (s n)).2 x‖ ^ 2)) atTop (𝓝 D) := by
    simpa only [← he] using hlim
  refine ⟨D, hD, hDpos, ?_⟩
  apply le_of_tendsto_of_tendsto' hlim' (tendsto_const_nhds.mul (henergy.comp hs))
  intro n
  change (∫ x, chi x * ((s n).1 * ‖(z (s n)).2 x‖ ^ 2)) ≤
    windowSup chi * ((s n).1 * ‖(z (s n)).2‖ ^ 2)
  rw [← mass_energy_integral, ← integral_const_mul]
  apply integral_mono_ae (mass_window_energy_integrable _ _ _)
    ((mass_energy_integrable _ _).const_mul _)
  filter_upwards [mass_window_bound_ae chi] with x hx
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (mul_nonneg (s n).2.le (sq_nonneg _))

end SpontaneousStochasticity.Deductions.Mass
