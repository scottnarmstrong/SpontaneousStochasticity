module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WindowBuffer
import SpontaneousStochasticity.Domain.FluxUniqueness

/-! # Cutoffs for a window and its translates -/

public section

namespace SpontaneousStochasticity.Deductions.Angular

open CurrentResults Domain Filter Homogenization MeasureTheory Set TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

variable {d : ℕ} {G : Opens (Vec d)}

/-- A single compact cutoff is one near the window and on all its required translates. -/
theorem exists_buffer_cutoff (χ : 𝓓(G, ℝ)) (r₀ : PosReal) (hbuffer : WindowBuffer χ r₀) :
    ∃ η : 𝓓(G, ℝ), tsupport (⇑χ) ⊆ interior {x | η x = 1} ∧
      ∀ x ∈ tsupport (⇑χ), ∀ y ∈ Metric.closedBall (0 : EVec d) r₀.1,
        η (x + WithLp.ofLp y) = 1 := by
  let H := (fun z : Vec d × EVec d => z.1 + WithLp.ofLp z.2) ''
    (tsupport (⇑χ) ×ˢ Metric.closedBall (0 : EVec d) r₀.1)
  have hc : IsCompact H :=
    (χ.hasCompactSupport.prod (isCompact_closedBall _ _)).image
      (continuous_fst.add ((PiLp.continuous_ofLp _ _).comp continuous_snd))
  have hG : H ⊆ (G : Set (Vec d)) := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact hbuffer x hx y hy
  obtain ⟨η, hη⟩ := domain_exists_supported_cutoff G hc hG
  refine ⟨η, ?_, fun x hx y hy => interior_subset (s := {x | η x = 1}) (hη ⟨(x, y), ⟨hx, hy⟩, rfl⟩)⟩
  intro x hx
  apply hη
  refine ⟨(x, 0), ⟨hx, Metric.mem_closedBall_self r₀.2.le⟩, ?_⟩
  change x + WithLp.ofLp (0 : EVec d) = x
  rw [WithLp.ofLp_zero, add_zero]

/-- Multiplication by a compact cutoff gives a whole-space scalar representative. -/
theorem whole_cutoff (η : 𝓓(G, ℝ)) (u : ScalarL2 (G : Set (Vec d))) :
    ∃ W : WholeL2 d, (⇑W) =ᵐ[volume] fun x => η x * u x := by
  have hm := (memLp_indicator_iff_restrict G.isOpen.measurableSet).2 (Lp.memLp u)
  obtain ⟨M, hM⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
  let f := (G : Set (Vec d)).indicator (⇑u)
  have he (x : Vec d) : η x * u x = η x * f x := by
    by_cases hx : x ∈ (G : Set (Vec d))
    · rw [show f x = u x from indicator_of_mem hx _]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (η.tsupport_subset h)), zero_mul, zero_mul]
  have h : MemLp (fun x => η x * u x) 2 (volume : Measure (Vec d)) := by
    simp_rw [he]
    apply (hm.const_smul M).of_le (η.continuous.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    exact .of_forall fun x => by
      change ‖η x * f x‖ ≤ ‖M * f x‖
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM x).trans (le_abs_self M)) (norm_nonneg _)
  have h' : MemLp (fun x => η x * u x) 2 (volume.restrict (univ : Set (Vec d))) := h.mono_measure
    Measure.restrict_le_self
  exact ⟨h'.toLp _, by simpa only [Measure.restrict_univ] using h'.coeFn_toLp⟩

/-- The graph cutoff estimate gives the Sobolev norm of the buffered scalar. -/
theorem cutoff_sobolev {γ : ℝ} {L : Vec d → PathLaw d} (hcut : CutoffBounds γ L)
    (hG : Interfaces.Domain.isScalarGeneratorDomainSet G)
    {u v : ScalarL2 (G : Set (Vec d))} (hu : HasPathGeneratorValue L G u v)
    (η : 𝓓(G, ℝ)) {s : ℝ} (hs : s < 1 - γ / 2) :
    ∃ N : ℝ, 0 ≤ N ∧ HasSobolevNormLE s (fun x => η x * u x) N := by
  obtain ⟨C, hC, h⟩ := hcut s hs 1 zero_lt_one
  let e : Vec d ≃L[ℝ] HilbertVec d := (HilbertVec.continuousLinearEquivVec d).symm
  obtain ⟨ρ, hρ⟩ := (η.hasCompactSupport.image e.continuous).isBounded.subset_ball (0 : HilbertVec d)
  obtain ⟨A, hA⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
  let grad (x : Vec d) := HilbertVec.ofVec (fun i => fderiv ℝ (⇑η) x (basisVec i))
  have hgrad : Continuous grad := e.continuous.comp (continuous_pi fun i =>
    (η.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hcompact : HasCompactSupport grad := by
    apply η.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by simp [grad, fderiv_of_notMem_tsupport ℝ hn, Pi.zero_def])
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuous hgrad
  have ha : 0 ≤ A := (norm_nonneg (η 0)).trans (hA 0)
  have hb : 0 ≤ B := (norm_nonneg (grad 0)).trans (hB 0)
  let r := max 1 ρ
  have hr : 1 ≤ r := le_max_left _ _
  refine ⟨C * r ^ (1 : ℝ) * (A + B) * ‖u - v‖, by positivity, ?_⟩
  apply h G hG u v hu r hr η _ A B (fun x => by simpa only [Real.norm_eq_abs] using hA x) hB
  intro x hx
  have ht := hρ (mem_image_of_mem e hx)
  have hnorm : ‖HilbertVec.ofVec x‖ < ρ := by
    simpa only [Metric.mem_ball, dist_zero_right, e,
      HilbertVec.continuousLinearEquivVec_symm_apply] using ht
  exact hnorm.trans_le (le_max_right _ _)

/-- Almost-everywhere changes of representatives preserve a cutoff Sobolev bound. -/
theorem sobolev_congr {f g : Vec d → ℝ} {s N : ℝ}
    (h : f =ᵐ[volume] g) (hf : HasSobolevNormLE s f N) : HasSobolevNormLE s g N := by
  obtain ⟨w, W, hw, hW, hN⟩ := hf
  have he := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp h
  exact ⟨w, W, EventuallyEq.trans hw (he.mono fun _ hx => congrArg Complex.ofReal hx), hW, hN⟩

end SpontaneousStochasticity.Deductions.Angular
