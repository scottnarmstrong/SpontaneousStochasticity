module

public import Homogenization.Sobolev.Foundations.H1Graph.Graph
import SpontaneousStochasticity.Flux.WeakCompactness

/-! # Weak subsequences in the spatial Sobolev graph -/

public section

namespace SpontaneousStochasticity.Energyform

open Filter Homogenization Set
open scoped Topology

/-- A bounded sequence in a real Hilbert space has a weakly convergent
subsequence. Its closed linear span is separable, regardless of the ambient
Hilbert space. -/
theorem exists_energyform_hilbert_weakSubsequence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : ℕ → H) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ (v : H) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ L : H →L[ℝ] ℝ, Tendsto (fun n => L (f (σ n))) atTop (𝓝 (L v)) := by
  let S := (Submodule.span ℝ (range f)).topologicalClosure
  let : CompleteSpace S := (Submodule.span ℝ (range f)).isClosed_topologicalClosure.completeSpace_coe
  let : TopologicalSpace.SeparableSpace S :=
    (((countable_range f).isSeparable.span (R := ℝ)).closure).separableSpace
  let g (n : ℕ) : S :=
    ⟨f n, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩
  obtain ⟨v, σ, hσ, h⟩ := Flux.exists_flux_weaklyConvergent_subsequence g M hM
  exact ⟨v, σ, hσ, fun L => h (L.comp S.subtypeL)⟩

/-- A bounded sequence of (H^1) pairs has a weakly converging subsequence
with limit still in the weak-gradient graph. -/
theorem exists_energyform_h1_weakSubsequence {d : ℕ} {U : Set (Vec d)}
    (f : ℕ → H1Function U) (C D : ℝ)
    (hC : ∀ n, ‖(f n).toScalarL2‖ ≤ C) (hD : ∀ n, ‖(f n).gradToHilbertVectorL2‖ ≤ D) :
    ∃ (v : H1Function U) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ L : (ScalarL2 U × HilbertVectorL2 U) →L[ℝ] ℝ,
        Tendsto (fun n => L ((f (σ n)).toScalarL2, (f (σ n)).gradToHilbertVectorL2))
          atTop (𝓝 (L (v.toScalarL2, v.gradToHilbertVectorL2))) := by
  let g (n : ℕ) := ((f n).toScalarL2, (f n).gradToHilbertVectorL2)
  -- Extract the scalar and vector subsequences separately because the
  -- product norm is the maximum norm.
  obtain ⟨a, σ, hσ, ha⟩ :=
    exists_energyform_hilbert_weakSubsequence (fun n => (f n).toScalarL2) C hC
  obtain ⟨b, τ, hτ, hb⟩ :=
    exists_energyform_hilbert_weakSubsequence (fun n => (f (σ n)).gradToHilbertVectorL2) D
      (fun n => hD (σ n))
  have hweak (L : (ScalarL2 U × HilbertVectorL2 U) →L[ℝ] ℝ) :
      Tendsto (fun n => L (g (σ (τ n)) : ScalarL2 U × HilbertVectorL2 U))
        atTop (𝓝 (L (a, b))) := by
    let L₁ := L.comp (ContinuousLinearMap.inl ℝ (ScalarL2 U) (HilbertVectorL2 U))
    let L₂ := L.comp (ContinuousLinearMap.inr ℝ (ScalarL2 U) (HilbertVectorL2 U))
    have hsplit (x : ScalarL2 U) (y : HilbertVectorL2 U) :
        L₁ x + L₂ y = L (x, y) := by
      change L (x, 0) + L (0, y) = L (x, y)
      rw [← map_add]
      simp
    have ht := ((ha L₁).comp hτ.tendsto_atTop).add (hb L₂)
    change Tendsto (fun n => L₁ (f (σ (τ n))).toScalarL2 +
        L₂ (f (σ (τ n))).gradToHilbertVectorL2) atTop (𝓝 (L₁ a + L₂ b)) at ht
    simpa only [hsplit] using ht
  have hz : (a, b) ∈ h1GraphClosedSubmodule (U := U) := by
    apply (mem_h1GraphClosedSubmodule_iff _).2
    intro i phi
    have ht := hweak (h1WeakConstraintCLM i phi)
    have hzero (n : ℕ) :
        h1WeakConstraintCLM i phi (g (σ (τ n)) : ScalarL2 U × HilbertVectorL2 U) = 0 :=
      (mem_h1GraphClosedSubmodule_iff _).1 (h1_pair_mem_h1GraphClosedSubmodule (f (σ (τ n)))) i phi
    simp only [hzero] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  obtain ⟨v, hva, hvb⟩ := (mem_h1GraphClosedSubmodule_iff_exists_h1Function _).1 hz
  refine ⟨v, σ ∘ τ, hσ.comp hτ, fun L => ?_⟩
  rw [hva, hvb]
  exact hweak L

end SpontaneousStochasticity.Energyform
