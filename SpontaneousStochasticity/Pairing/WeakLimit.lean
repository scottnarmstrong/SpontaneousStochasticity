module

public import SpontaneousStochasticity.Pairing.ClosedMapL2
public import Homogenization.Sobolev.Foundations.H1Graph.Graph
import SpontaneousStochasticity.Flux.WeakCompactness

/-! # Weak limits with a prescribed uniform value limit -/

public section

namespace SpontaneousStochasticity.Pairing

open Homogenization MeasureTheory Filter Set
open scoped Topology ENNReal

variable {d : ℕ} {U : Set (Vec d)}

private theorem exists_pairing_hilbert_weakSubsequence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : ℕ → H) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ (v : H) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ L : H →L[ℝ] ℝ, Tendsto (fun n => L (f (σ n))) atTop (𝓝 (L v)) := by
  let S := (Submodule.span ℝ (range f)).topologicalClosure
  let : CompleteSpace S := (Submodule.span ℝ (range f)).isClosed_topologicalClosure.completeSpace_coe
  let : TopologicalSpace.SeparableSpace S :=
    (((countable_range f).isSeparable.span (R := ℝ)).closure).separableSpace
  let g (n : ℕ) : S := ⟨f n, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩
  obtain ⟨v, σ, hσ, h⟩ := Flux.exists_flux_weaklyConvergent_subsequence g M hM
  exact ⟨v, σ, hσ, fun L => h (L.comp S.subtypeL)⟩

private theorem pairing_weakGraph_closed
    (f : ℕ → ScalarL2 U) (g : ℕ → HilbertVectorL2 U)
    (F : ScalarL2 U) (G : HilbertVectorL2 U)
    (hf : Tendsto f atTop (𝓝 F))
    (hg : ∀ L : HilbertVectorL2 U →L[ℝ] ℝ, Tendsto (L ∘ g) atTop (𝓝 (L G)))
    (hfg : ∀ n, (f n, g n) ∈ h1GraphClosedSubmodule (U := U)) :
    (F, G) ∈ h1GraphClosedSubmodule (U := U) := by
  rw [mem_h1GraphClosedSubmodule_iff]
  intro i φ
  let L := h1WeakConstraintCLM (U := U) i φ
  let L₁ := L.comp (ContinuousLinearMap.inl ℝ (ScalarL2 U) (HilbertVectorL2 U))
  let L₂ := L.comp (ContinuousLinearMap.inr ℝ (ScalarL2 U) (HilbertVectorL2 U))
  have h₁ := (L₁.continuous.tendsto F).comp hf
  have h₂ := hg L₂
  have hsep (x : ScalarL2 U) (y : HilbertVectorL2 U) :
      L (x, y) = L₁ x + L₂ y := by
    change L (x, y) = L (x, 0) + L (0, y)
    rw [← map_add]
    simp
  have ht := h₁.add h₂
  change Tendsto (fun n => L₁ (f n) + L₂ (g n)) atTop (𝓝 (L₁ F + L₂ G)) at ht
  simp_rw [← hsep] at ht
  have hz : (fun n => L (f n, g n)) = fun _ => 0 :=
    funext fun n => (mem_h1GraphClosedSubmodule_iff _).1 (hfg n) i φ
  rw [hz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private noncomputable def pairing_replaceH1Value (w : H1Function U) (f : Vec d → ℝ)
    (h : w.toFun =ᵐ[volume.restrict U] f) : H1Function U where
  toFun := f
  grad := w.grad
  memL2 := w.memL2.ae_eq h
  gradMemL2 := w.gradMemL2
  hasWeakGradient := by
    intro i ψ hψ hψc hψU
    have he := integral_congr_ae (h.mono fun x hx =>
      congrArg (fun y => y * fderiv ℝ ψ x (basisVec i)) hx)
    exact he.symm.trans (w.hasWeakGradient i ψ hψ hψc hψU)

/-- Uniform convergence of the potential values and a uniform energy bound
identify an H¹ limit along a weakly convergent gradient subsequence. -/
theorem exists_pairing_h1_weakSubsequence [CompactSpace (closure U)]
    [IsFiniteMeasure (volume.restrict U)]
    (hU : MeasurableSet U) (u : ℕ → H1Function U) (f : ℕ → C(closure U, ℝ))
    (F : C(closure U, ℝ)) (hf : Tendsto f atTop (𝓝 F))
    (hu : ∀ n, (u n).toFun =ᵐ[volume.restrict U] pairingClosedMapExtension (f n))
    (M : ℝ) (hM : ∀ n, ‖(u n).gradToHilbertVectorL2‖ ≤ M) :
    ∃ (v : H1Function U) (σ : ℕ → ℕ), StrictMono σ ∧
      v.toFun = pairingClosedMapExtension F ∧
        ∀ L : HilbertVectorL2 U →L[ℝ] ℝ,
          Tendsto (fun n => L (u (σ n)).gradToHilbertVectorL2) atTop
            (𝓝 (L v.gradToHilbertVectorL2)) := by
  obtain ⟨G, σ, hσ, hg⟩ := exists_pairing_hilbert_weakSubsequence
    (fun n => (u n).gradToHilbertVectorL2) M hM
  let A : C(closure U, ℝ) →L[ℝ] ScalarL2 U := pairingClosedMapToL2 hU
  have hfL (n : ℕ) : (u n).toScalarL2 = A (f n) := by
    apply Lp.ext
    exact (u n).coeFn_toScalarL2.trans ((hu n).trans (coeFn_pairingClosedMapToL2 hU (f n)).symm)
  have ht := (A.continuous.tendsto F).comp (hf.comp hσ.tendsto_atTop)
  have ht' : Tendsto (fun n => (u (σ n)).toScalarL2) atTop (𝓝 (A F)) := by
    simpa only [Function.comp_def, hfL] using ht
  have hG := pairing_weakGraph_closed (fun n => (u (σ n)).toScalarL2)
    (fun n => (u (σ n)).gradToHilbertVectorL2) (A F) G ht' hg
    (fun n => h1_pair_mem_h1GraphClosedSubmodule (u (σ n)))
  obtain ⟨w, hw₁, hw₂⟩ := (mem_h1GraphClosedSubmodule_iff_exists_h1Function _).1 hG
  have hw : w.toFun =ᵐ[volume.restrict U] pairingClosedMapExtension F := by
    apply w.coeFn_toScalarL2.symm.trans
    rw [hw₁]
    exact coeFn_pairingClosedMapToL2 hU F
  let v := pairing_replaceH1Value w (pairingClosedMapExtension F) hw
  refine ⟨v, σ, hσ, rfl, fun L => ?_⟩
  change Tendsto (fun n => L (u (σ n)).gradToHilbertVectorL2) atTop
    (𝓝 (L w.gradToHilbertVectorL2))
  rw [hw₂]
  exact hg L

end SpontaneousStochasticity.Pairing
