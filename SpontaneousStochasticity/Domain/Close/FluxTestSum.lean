module

public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Domain.Close.SkewLimit

/-! # Testing a localized flux against a Schwartz vector field -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Homogenization Interfaces.Domain LineDeriv MeasureTheory
open TemperedDistribution TopologicalSpace
open scoped Distributions ENNReal SchwartzMap ComplexInnerProductSpace

variable {d : ℕ}

/-- Summing the localized component characterizations gives the full
vector pairing on tests supported where the flux cutoff is one. -/
theorem domain_flux_pairing_schwartz_vector {θ : ℝ} {G : Opens (Vec d)}
    {κ : Vec d → Mat d} {u : Vec d → ℝ} {η ζ : 𝓓(G, ℝ)}
    (hηζ : tsupport (⇑η) ⊆ interior {x | ζ x = 1})
    {J : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hJ : isLocalizedDomainFlux θ κ u η J)
    (w : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (D : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hw : ∀ᵐ x ∂volume, w x = Complex.ofReal (ζ (WithLp.ofLp x) * u (WithLp.ofLp x)))
    (hD : ∀ j, besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) j 1) (Lp.toTemperedDistributionCLM ℂ volume 2 w)) = Lp.toTemperedDistributionCLM ℂ volume 2 (D j))
    (φ : Fin d → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hφ : ∀ (x : (EuclideanSpace ℝ (Fin d))) i, φ i x ≠ 0 → η (WithLp.ofLp x) = 1) :
    hasDomainFluxPairing θ κ u (⇑ζ) (fun x i => φ i x) (∑ i, J i (φ i)) := by
  have H (i : Fin d) :=
    domain_flux_pairing_representatives (hJ.2 ζ hηζ i (φ i)) w D hw hD
  choose b q hb hv using H
  let c (j : Fin d) : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) := ∑ i, b i j
  let p (j : Fin d) : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) := ∑ i, q i j
  refine ⟨w, D, c, p, hw, fun j => ⟨hD j, ?_, ?_⟩, ?_⟩
  · have hh := ae_all_iff.mpr (fun i => (hb i j).1)
    filter_upwards [hh, Lp.coeFn_fun_finsetSum (s := Finset.univ) (f := fun i => b i j)]
      with x hx hsum
    rw [show c j x = _ from hsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hx i, Finset.sum_eq_single i]
    · by_cases h : φ i x = 0
      · simp only [ite_true, h, mul_zero]
      · simp only [ite_true, hφ x i h, Complex.ofReal_one, one_mul]
    · intro k _ hki
      simp only [ite_eq_right hki, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  · have hB (i : Fin d) : besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (b i j)) = Lp.toTemperedDistributionCLM ℂ volume 2 (q i j) := (hb i j).2
    change besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (c j)) = Lp.toTemperedDistributionCLM ℂ volume 2 (p j)
    simp only [c, p, map_sum, hB]
  · simp only [hv, p, inner_sum]
    exact Finset.sum_comm

end SpontaneousStochasticity.Domain
