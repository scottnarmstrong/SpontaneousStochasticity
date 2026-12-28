module

public import Homogenization.Sobolev.H1.Definitions
public import Mathlib.Analysis.Distribution.Sobolev
public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Domain.CubeSubcritical
import SpontaneousStochasticity.Domain.CutoffBounds
import SpontaneousStochasticity.Domain.CutoffDerivative
import SpontaneousStochasticity.Domain.WeakGradientLimit
import SpontaneousStochasticity.Endpoint.FrozenMultiplier

/-! # Cutoff of the viscous gradients with their negative Sobolev bounds -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Function Homogenization LineDeriv MeasureTheory Set TemperedDistribution TopologicalSpace
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ}

/-- Cut off all viscous potentials on a cube carrying the uniform cell
bound. The L² derivatives are retained together with their weighted
representatives and the derivative of the limit. -/
theorem domain_cutoff_viscous_bessel_gradients {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    {G : Opens (Vec d)} {W : Set (Vec d)} (hW : IsOpenBoundedConvexDomain W)
    (hWG : W ⊆ (G : Set (Vec d))) (ζ : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (hζW : tsupport (⇑ζ) ⊆ W)
    (v : ℕ → ScalarL2 (G : Set (Vec d))) (u : ScalarL2 (G : Set (Vec d)))
    (hv : Tendsto v atTop (𝓝 u)) (w : ℕ → H1Function (G : Set (Vec d)))
    (hw : ∀ n, (w n).toScalarL2 = v n) (C R : ℝ)
    (hvR : ∀ n, ‖v n‖ ≤ R)
    (hcell : ∀ n i, HasSobolevNormLE (-θ) (W.indicator (fun x => (w n).grad x i)) C) :
    ∃ (U : ℕ → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (U₀ : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (g V : ℕ → Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (V₀ : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (D : ℝ),
      Tendsto U atTop (𝓝 U₀) ∧
      (∀ n, ∀ᵐ x ∂volume, U n x = Complex.ofReal (ζ (WithLp.ofLp x) * v n (WithLp.ofLp x))) ∧
      (∀ᵐ x ∂volume, U₀ x = Complex.ofReal (ζ (WithLp.ofLp x) * u (WithLp.ofLp x))) ∧
      (∀ i, besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistributionCLM ℂ volume 2 U₀)) = Lp.toTemperedDistributionCLM ℂ volume 2 (V₀ i)) ∧
      ∀ n i, lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistributionCLM ℂ volume 2 (U n)) = Lp.toTemperedDistributionCLM ℂ volume 2 (g n i) ∧
        (∀ᵐ x ∂volume, g n i x = Complex.ofReal
          (ζ (WithLp.ofLp x) * W.indicator (fun y => (w n).grad y i) (WithLp.ofLp x) +
            fderiv ℝ (⇑ζ) (WithLp.ofLp x) (basisVec i) * v n (WithLp.ofLp x))) ∧
        besselPotential _ ℂ (-θ) (Lp.toTemperedDistributionCLM ℂ volume 2 (g n i)) = Lp.toTemperedDistributionCLM ℂ volume 2 (V n i) ∧ ‖V n i‖ ≤ D := by
  obtain ⟨D, hD, hζ, hLip, hder⟩ := domain_cutoff_smooth_bounds ζ
  obtain ⟨K, hK, hmult⟩ :=
    Endpoint.exists_hasSobolevNormLE_multiplier (d := d) (θ := θ) (β := 1) hθ hθ₁ le_rfl
  obtain ⟨T, _, hT⟩ := domain_cutoff_l2 G.isOpen.measurableSet (⇑ζ)
    ζ.continuous (subset_closure.trans (hζW.trans hWG)) D hD hζ
  have hTi (i : Fin d) := domain_cutoff_l2 G.isOpen.measurableSet
    (fun x => fderiv ℝ (⇑ζ) x (basisVec i)) (hder i).2.1
    ((hder i).2.2.trans (hζW.trans hWG)) D hD (hder i).1
  choose T' hT'n hT' using hTi
  let Q := K * D * C + D * R
  have hp (n : ℕ) (i : Fin d) :
      ∃ (g V : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)), lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistributionCLM ℂ volume 2 (T (v n))) = Lp.toTemperedDistributionCLM ℂ volume 2 g ∧
        (∀ᵐ x ∂volume, g x = Complex.ofReal
          (ζ (WithLp.ofLp x) * W.indicator (fun y => (w n).grad y i) (WithLp.ofLp x) +
            fderiv ℝ (⇑ζ) (WithLp.ofLp x) (basisVec i) * v n (WithLp.ofLp x))) ∧
        besselPotential _ ℂ (-θ) (Lp.toTemperedDistributionCLM ℂ volume 2 g) = Lp.toTemperedDistributionCLM ℂ volume 2 V ∧ ‖V‖ ≤ Q := by
    obtain ⟨g₁, b₁, h₁, hb₁, hn₁⟩ :=
      (hmult (⇑ζ) D hD ζ.continuous hζ hLip _ C).2 (hcell n i)
    let g₂ := T' i (v n)
    have hz : besselPotential _ ℂ 0 (Lp.toTemperedDistributionCLM ℂ volume 2 g₂) = Lp.toTemperedDistributionCLM ℂ volume 2 g₂ := by rw [besselPotential_zero, ContinuousLinearMap.id_apply]
    obtain ⟨b₂, hb₂, hn₂⟩ := domain_lower_bessel_gradient (neg_nonpos.mpr hθ.le) hz
    have hprod := domain_cutoff_derivative hW hWG ζ hζW (w n) (v n) (hw n)
      (T (v n)) (hT (v n)) i g₁ g₂ h₁ (hT' i (v n))
    refine ⟨g₁ + g₂, b₁ + b₂, hprod, ?_, ?_, (norm_add_le _ _).trans ?_⟩
    · filter_upwards [h₁, hT' i (v n), Lp.coeFn_add g₁ g₂] with x hx hx' hsum
      rw [hsum, Pi.add_apply, hx, hx', Complex.ofReal_add]
    · change besselPotential _ ℂ (-θ) (Lp.toTemperedDistributionCLM ℂ volume 2 g₁) = Lp.toTemperedDistributionCLM ℂ volume 2 b₁ at hb₁
      change besselPotential _ ℂ (-θ) (Lp.toTemperedDistributionCLM ℂ volume 2 g₂) = Lp.toTemperedDistributionCLM ℂ volume 2 b₂ at hb₂
      rw [map_add, map_add, hb₁, hb₂, map_add]
    · have h₂ : ‖b₂‖ ≤ D * R := hn₂.trans (((T' i).le_opNorm _).trans
        (mul_le_mul (hT'n i) (hvR n) (norm_nonneg _) hD))
      exact add_le_add hn₁ h₂
  choose g V hg hgrepr hV hVn using hp
  have hVp (n : ℕ) (i : Fin d) : besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistributionCLM ℂ volume 2 (T (v n)))) = Lp.toTemperedDistributionCLM ℂ volume 2 (V n i) :=
    (congrArg (besselPotential _ ℂ (-θ)) (hg n i)).trans (hV n i)
  have hVsum (n : ℕ) : Real.sqrt (∑ i : Fin d, ‖V n i‖ ^ 2) ≤ Real.sqrt (∑ _ : Fin d, Q ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hVn n i) _)
  have hlim := (T.continuous.tendsto u).comp hv
  obtain ⟨V₀, hV₀, _⟩ := domain_gradient_bessel_limit (-θ) (fun i : Fin d => EuclideanSpace.single (𝕜 := ℝ) i 1)
    (fun n => T (v n)) (T u) hlim V hVp _ hVsum
  exact ⟨fun n => T (v n), T u, g, V, V₀, Q, hlim, fun n => hT (v n), hT u, hV₀,
    fun n i => ⟨hg n i, hgrepr n i, hV n i, hVn n i⟩⟩

end SpontaneousStochasticity.Domain
