module

public import SpontaneousStochasticity.Domain.Close.PhysicalPairing
import SpontaneousStochasticity.Domain.Close.WeakPairing
import SpontaneousStochasticity.Fractional.FrozenDuality

/-! # Limit of the viscosity-dependent skew flux on a compact test -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Homogenization Interfaces.Domain LineDeriv MeasureTheory
open Set TemperedDistribution TopologicalSpace
open scoped Distributions ENNReal SchwartzMap Topology ComplexInnerProductSpace

variable {d : ℕ}

/-- Weak negative-order convergence of the localized gradients and strong
positive-order convergence of the transposed tests give the skew flux
limit. The support condition permits the physical gradients to be used in
the approximating integrals. -/
theorem domain_tendsto_physical_skew_pairing {θ : ℝ} {G : Opens (Vec d)} {W : Set (Vec d)}
    (hWG : W ⊆ (G : Set (Vec d))) (ζ : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (hζW : tsupport (⇑ζ) ⊆ W)
    (w : ℕ → H1Function (G : Set (Vec d))) (v : ℕ → Vec d → ℝ)
    (κ : Vec d → Mat d) (ψ : ℕ → Vec d → Vec d)
    (hψ : ∀ n x, x ∉ interior {x | ζ x = 1} → ψ n x = 0)
    (U : ℕ → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (U₀ : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (hU : Tendsto U atTop (𝓝 U₀))
    (g V b q : ℕ → Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (V₀ q₀ : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (C : ℝ)
    (hg : ∀ n i, lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistributionCLM ℂ volume 2 (U n)) = Lp.toTemperedDistributionCLM ℂ volume 2 (g n i) ∧
      (∀ᵐ x ∂volume, g n i x = Complex.ofReal
        (ζ (WithLp.ofLp x) * W.indicator (fun y => (w n).grad y i) (WithLp.ofLp x) +
          fderiv ℝ (⇑ζ) (WithLp.ofLp x) (basisVec i) * v n (WithLp.ofLp x))) ∧
      besselPotential _ ℂ (-θ) (Lp.toTemperedDistributionCLM ℂ volume 2 (g n i)) = Lp.toTemperedDistributionCLM ℂ volume 2 (V n i) ∧ ‖V n i‖ ≤ C)
    (hV₀ : ∀ i, besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistributionCLM ℂ volume 2 U₀)) = Lp.toTemperedDistributionCLM ℂ volume 2 (V₀ i))
    (hb : ∀ n i, ∀ᵐ x ∂volume, b n i x =
      ∑ j, Complex.ofReal (κ (WithLp.ofLp x) j i) * Complex.ofReal (ψ n (WithLp.ofLp x) j))
    (hq : ∀ n i, besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (b n i)) = Lp.toTemperedDistributionCLM ℂ volume 2 (q n i))
    (hqlim : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (q₀ i))) :
    Tendsto (fun n => Complex.ofReal
      (∫ x in (G : Set (Vec d)), vecDot (matVecMul (κ x) ((w n).grad x)) (ψ n x)))
      atTop (𝓝 (∑ i, ⟪V₀ i, q₀ i⟫)) := by
  have he (n : ℕ) : (∑ i, ⟪V n i, q n i⟫) =
      Complex.ofReal (∫ x in (G : Set (Vec d)), vecDot (matVecMul (κ x) ((w n).grad x)) (ψ n x)) := by
    calc
      _ = ∑ i, ⟪g n i, b n i⟫ :=
        Finset.sum_congr rfl fun i _ =>
          (Fractional.inner_eq_inner_opposite_besselPotential θ (g n i) (b n i)
            (V n i) (q n i) (hg n i).2.2.1 (hq n i)).symm
      _ = _ := domain_physical_skew_inner hWG ζ hζW (w n) (v n) κ (ψ n) (hψ n)
        (g n) (b n) (fun i => (hg n i).2.1) (hb n)
  have ht := tendsto_finsetSum Finset.univ (fun i _ =>
    domain_tendsto_bessel_gradient_inner (-θ) (EuclideanSpace.single (𝕜 := ℝ) i 1) U U₀ hU (fun n => V n i) (V₀ i)
      (fun n => (congrArg (besselPotential _ ℂ (-θ)) (hg n i).1).trans (hg n i).2.2.1) (hV₀ i)
      C (fun n => (hg n i).2.2.2) (fun n => q n i) (q₀ i) (hqlim i))
  exact ht.congr he

/-- The limit Bessel representatives from the viscous construction are the
same L² classes as the representatives used in the Sobolev flux pairing. -/
theorem domain_flux_pairing_representatives {θ : ℝ} {κ : Vec d → Mat d} {u ζ : Vec d → ℝ}
    {ψ : (EuclideanSpace ℝ (Fin d)) → Fin d → ℂ} {a : ℂ} (ha : hasDomainFluxPairing θ κ u ζ ψ a)
    (w : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (D : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hw : ∀ᵐ x ∂volume, w x = Complex.ofReal (ζ (WithLp.ofLp x) * u (WithLp.ofLp x)))
    (hD : ∀ i, besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistributionCLM ℂ volume 2 w)) = Lp.toTemperedDistributionCLM ℂ volume 2 (D i)) :
    ∃ b p : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), (∀ i, (∀ᵐ x ∂volume, b i x =
      ∑ k, Complex.ofReal (κ (WithLp.ofLp x) k i) * ψ x k) ∧
      besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (b i)) = Lp.toTemperedDistributionCLM ℂ volume 2 (p i)) ∧ a = ∑ i, ⟪D i, p i⟫ := by
  obtain ⟨w', D', b, p, hw', h, ha'⟩ := ha
  have he : w' = w := Lp.ext (EventuallyEq.trans hw' (EventuallyEq.symm hw))
  subst w'
  have hinj : Function.Injective ((Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) 2)).toLinearMap :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  have heD : D' = D := funext fun i => hinj ((h i).1.symm.trans (hD i))
  subst D'
  exact ⟨b, p, fun i => (h i).2, ha'⟩

end SpontaneousStochasticity.Domain
