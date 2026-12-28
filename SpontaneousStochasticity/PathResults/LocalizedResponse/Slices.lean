module

public import SpontaneousStochasticity.PathResults.LocalizedResponse.Tests
import SpontaneousStochasticity.Sharp.Heat.Clock
import SpontaneousStochasticity.Sharp.Elliptic.ShellBounds
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Normalized heat slices and integrability of the drift pairing -/

public section

open SpontaneousStochasticity
open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal Topology
noncomputable section

namespace SpontaneousStochasticity.PathResults.LocalizedResponse

variable {d : ℕ}

variable {Q : Set (Vec d)} {l a t s K : ℝ} {f g : Wave d}

/-- A uniform pointwise bound controls the essential supremum on any cube. -/
theorem sup_bound (hK : 0 ≤ K) (h : ∀ x, ‖f x‖ ≤ K) :
    (eLpNorm f ∞ (volume.restrict Q)).toReal ≤ K := by
  by_cases hm : AEStronglyMeasurable f (volume.restrict Q)
  · rw [eLpNorm_exponent_top hm]
    exact ENNReal.toReal_le_of_le_ofReal hK (eLpNormEssSup_le_of_ae_bound (ae_of_all _ h))
  · simpa [eLpNorm,hm] using hK

theorem lap_scale (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) :
    lap (c • f) = (c : ℂ) • lap f := by
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
  funext x
  simp only [lap, Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Heat.laplacian_const_mul _ hr, Heat.laplacian_const_mul _ hi, Complex.ofReal_mul, smul_eq_mul]
  ring

theorem lap_cont (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (lap f) := by
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
  exact (Complex.continuous_ofReal.comp (contDiff_euclideanCoordLaplacian hr).continuous).add
    ((Complex.continuous_ofReal.comp (contDiff_euclideanCoordLaplacian hi).continuous).mul continuous_const)

theorem compact_cube (d : ℕ) (hl : 0 < l) : IsCompact (closure (openCube (0 : Vec d) l)) := by
  rw [Classical.closure_openCube_eq_supClosedBall _ hl]
  exact isCompact_closedBall _ _

/-- A heat slice can be tested after division by the initial derivative bound.
The Laplacian is an admissible input for the Green operator. -/
theorem heat_slice (hh : dirichletHeatStmt) (hd : 2 ≤ d) (hl : 0 < l) (ha : 0 < a)
    (hK : 0 < K) (hf : Test (openCube 0 l) K f) (hs : 0 ≤ s) :
    let Q := openCube (0 : Vec d) l
    let F := dirichletHeat 0 l a f s
    ContDiff ℝ (⊤ : ℕ∞) F ∧ MemLp (lap F) ∞ (volume.restrict Q) ∧
      boundaryWave Q (K⁻¹ • F) := by
  intro Q F
  obtain ⟨_,_,hc,_,hdv,hk⟩ := hh d hd 0 l a hl ha f hf.smooth
  have hF := hc s hs
  have h0 := (hk 0).2 s hs
  have h1 := (hk 1).2 s hs
  have hb (x) (hx : x ∈ closure Q) : ‖lap F x‖ ≤ K :=
    (h1.2.2.1 x hx).trans (sup_bound hK.le hf.first)
  have hmem : MemLp (lap F) ∞ (volume.restrict Q) := by
    rw [memLp_iff,eLpNorm_exponent_top (lap_cont hF).aestronglyMeasurable]
    exact (eLpNormEssSup_lt_top_of_ae_bound (C := K)
      (ae_restrict_of_forall_mem (by
        unfold Q
        rw [Classical.openCube_eq_supBall _ hl]
        exact Metric.isOpen_ball.measurableSet) fun x hx => hb x (subset_closure hx)))
  have hdiv {b : ℝ} (h : b ≤ K) : K⁻¹ * b ≤ 1 := by rwa [inv_mul_le_iff₀ hK,mul_one]
  refine ⟨hF,hmem,contDiff_const.smul hF,?_,?_⟩
  · intro x hx hn
    have hz : F x = 0 := h0.2.1 x hx hn
    rw [Pi.smul_apply,hz,smul_zero]
  intro x hx
  have hx' := subset_closure hx
  rw [Pi.smul_apply,norm_smul,fderiv_const_smul (hF.differentiable (by simp) x),norm_smul,
    lap_scale hF,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact ⟨hdiv ((h0.2.2.1 x hx').trans (sup_bound hK.le hf.value)),
    hdiv (hdv K hK.le (fun y _ => hf.grad y) s hs x hx), hdiv (hb x hx')⟩

/-- The drift pairing is continuous on the compact cylinder. Hence every
spatial slice and the integral of the slices over time are integrable. -/
theorem variation_integrable (hh : dirichletHeatStmt) (hd : 2 ≤ d) (hl : 0 < l) (ha : 0 < a)
    (hf : smoothTest (openCube 0 l) f) (hg : smoothTest (openCube 0 l) g)
    (j : ShellSequence d) (t : ℝ) :
    let Q := openCube (0 : Vec d) l
    let B := killedVariation j l a t f g
    (∀ s ∈ Icc 0 t, IntegrableOn (B s) Q) ∧
      IntegrableOn (fun s => ∫ x in Q, B s x) (Ioc 0 t) := by
  intro Q B
  have hg' := ((hh d hd 0 l a hl ha g hg).2.2.2.2.2 0).1
  have hf' := (hh d hd 0 l a hl ha f hf).2.2.2.1
  have hrev : ContinuousOn (fun p : ℝ × Vec d => (t-p.1,p.2)) (Icc 0 t ×ˢ closure Q) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd |>.continuousOn
  have hd' := (Elliptic.continuous_drift j).comp (continuous_snd (X := ℝ))
  have hc : ContinuousOn (Function.uncurry B) (Icc 0 t ×ˢ closure Q) := by
    exact (hg'.mono (fun _ hp => ⟨hp.1.1,hp.2⟩)).mul
      ((hf'.comp hrev (fun _ hp => ⟨sub_nonneg.mpr hp.1.2,hp.2⟩)).clm_apply hd'.continuousOn)
  have hQ : IsCompact (closure Q) := compact_cube d hl
  constructor
  · intro s hs
    have hs' : ContinuousOn (B s) (closure Q) :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs,hx⟩)
    exact (hs'.integrableOn_compact hQ).mono_set subset_closure
  · have hi : Integrable (Function.uncurry B)
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict Q)) := by
      rw [Measure.prod_restrict]
      exact (hc.integrableOn_compact (isCompact_Icc.prod hQ)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self subset_closure)
    exact hi.integral_prod_left

end SpontaneousStochasticity.PathResults.LocalizedResponse

end
