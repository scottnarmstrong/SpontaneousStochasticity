module

public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Domain.Close.BesselTest
import SpontaneousStochasticity.Endpoint.NegativeMultiplier
import SpontaneousStochasticity.Endpoint.PositiveMultiplier

/-! # The subcritical flux represented by a Bessel potential -/

public section

namespace SpontaneousStochasticity.Domain

open Homogenization Interfaces.Domain LineDeriv MeasureTheory TemperedDistribution
open scoped Distributions ENNReal SchwartzMap ComplexInnerProductSpace

variable {d : ℕ}

private theorem domain_bessel_fin_sum (s : ℝ) (b c : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (h : ∀ i, besselPotential _ ℂ s (Lp.toTemperedDistributionCLM ℂ volume 2 (b i)) = Lp.toTemperedDistributionCLM ℂ volume 2 (c i)) :
    besselPotential _ ℂ s (Lp.toTemperedDistributionCLM ℂ volume 2 (∑ i, b i)) = Lp.toTemperedDistributionCLM ℂ volume 2 (∑ i, c i) := by
  simp only [map_sum, h]

private theorem domain_flux_multiplier {θ β : ℝ} (hθ : 0 < θ) (hθβ : θ < β) (hβ : β ≤ 1)
    (A : (EuclideanSpace ℝ (Fin d)) → Mat d) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ x i j, ‖A x i j‖ ≤ M)
    (hAH : ∀ x y i j, ‖A y i j - A x i j‖ ≤ M * ‖y - x‖ ^ β) :
    ∃ T : Fin d → Fin d → ((Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) →L[ℂ] (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)), ∀ i j (p q : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)), besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 p) = Lp.toTemperedDistributionCLM ℂ volume 2 q →
      ∃ (g : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)), (∀ᵐ x ∂volume, g x = A x i j • p x) ∧
        besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 g) = Lp.toTemperedDistributionCLM ℂ volume 2 (T i j q) := by
  obtain ⟨_, _, hlin⟩ := Endpoint.exists_positive_bessel_multiplier_clm (E := (EuclideanSpace ℝ (Fin d))) hθ hθβ hβ
  obtain ⟨_, _, hprod⟩ := Endpoint.exists_positive_bessel_multiplier (E := (EuclideanSpace ℝ (Fin d))) hθ hθβ hβ
  have hex (i j : Fin d) := hlin (fun x => A x i j) M hM (fun x => hA x i j)
    (fun x y => hAH x y i j)
  choose T _ hT _ using hex
  refine ⟨T, fun i j p q hp => ?_⟩
  obtain ⟨g, z, hg, hz, _⟩ := hprod (fun x => A x i j) M hM
    (fun x => hA x i j) (fun x y => hAH x y i j) p q hp
  exact ⟨g, hg, (hT i j p q g z hp hg hz).symm ▸ hz⟩

/-- Pair the localized gradient with the transposed coefficient times
an arbitrary vector of positive-order Bessel representatives. -/
theorem domain_flux_pairing_from_multiplier {θ β : ℝ} (hθ : 0 < θ) (hθβ : θ < β) (hβ : β ≤ 1)
    (κ : Vec d → Mat d) (A : (EuclideanSpace ℝ (Fin d)) → Mat d) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ x i j, ‖A x i j‖ ≤ M)
    (hAH : ∀ x y i j, ‖A y i j - A x i j‖ ≤ M * ‖y - x‖ ^ β)
    (u ζ : Vec d → ℝ) (w : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (D : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hw : ∀ᵐ x ∂volume, w x = Complex.ofReal (ζ (WithLp.ofLp x) * u (WithLp.ofLp x)))
    (hD : ∀ j, besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) j 1) (Lp.toTemperedDistributionCLM ℂ volume 2 w)) = Lp.toTemperedDistributionCLM ℂ volume 2 (D j))
    (ψ : (EuclideanSpace ℝ (Fin d)) → Fin d → ℂ) (p q : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hp : ∀ i, ∀ᵐ x ∂volume, p i x = ψ x i)
    (hq : ∀ i, besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (p i)) = Lp.toTemperedDistributionCLM ℂ volume 2 (q i))
    (hψ : ∀ x i j, ψ x i ≠ 0 → A x i j = κ (WithLp.ofLp x) i j) :
    ∃ value, hasDomainFluxPairing θ κ u ζ ψ value := by
  obtain ⟨T, hT⟩ := domain_flux_multiplier hθ hθβ hβ A M hM hA hAH
  choose g hg hB using fun i j => hT i j (p i) (q i) (hq i)
  let b (j : Fin d) : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) := ∑ i, g i j
  let c (j : Fin d) : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) := ∑ i, T i j (q i)
  refine ⟨∑ j, ⟪D j, c j⟫, w, D, b, c, hw, fun j => ⟨hD j, ?_, ?_⟩, rfl⟩
  · have H := ae_all_iff.mpr (fun i => (hg i j).and (hp i))
    filter_upwards [H, Lp.coeFn_fun_finsetSum (s := Finset.univ) (f := fun i => g i j)] with x hx hx'
    rw [show b j x = _ from hx']
    apply Finset.sum_congr rfl
    intro i _
    rw [(hx i).1, (hx i).2, Complex.real_smul]
    by_cases h0 : ψ x i = 0
    · simp only [h0, mul_zero]
    · rw [hψ x i j h0]
  · exact domain_bessel_fin_sum θ (fun i => g i j) (fun i => T i j (q i)) (fun i => hB i j)

/-- Construct the localized product at one chosen primitive cutoff. Its
distributional representatives act by Sobolev duality on every Schwartz test. -/
theorem domain_flux_at_fixed_cutoff {θ β : ℝ} (hθ : 0 < θ) (hθβ : θ < β) (hβ : β ≤ 1)
    {G : TopologicalSpace.Opens (Vec d)} (η ζ : 𝓓(G, ℝ))
    (κ : Vec d → Mat d) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ (x : (EuclideanSpace ℝ (Fin d))) i j, ‖η (WithLp.ofLp x) * κ (WithLp.ofLp x) i j‖ ≤ M)
    (hAH : ∀ (x y : (EuclideanSpace ℝ (Fin d))) i j, ‖η (WithLp.ofLp y) * κ (WithLp.ofLp y) i j -
      η (WithLp.ofLp x) * κ (WithLp.ofLp x) i j‖ ≤ M * ‖y - x‖ ^ β)
    (u : Vec d → ℝ) (w : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (D : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hw : ∀ᵐ x ∂volume, w x = Complex.ofReal (ζ (WithLp.ofLp x) * u (WithLp.ofLp x)))
    (hD : ∀ j, besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) j 1) (Lp.toTemperedDistributionCLM ℂ volume 2 w)) = Lp.toTemperedDistributionCLM ℂ volume 2 (D j)) :
    ∃ J : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ), (∀ i, ∃ v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), besselPotential _ ℂ (-θ) (J i) = Lp.toTemperedDistributionCLM ℂ volume 2 v) ∧
      ∀ (i : Fin d) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        hasDomainFluxPairing θ κ u (⇑ζ)
          (fun x j => if j = i then Complex.ofReal (η (WithLp.ofLp x)) * φ x else 0)
          (J i φ) := by
  let A (x : (EuclideanSpace ℝ (Fin d))) : Mat d := fun i j => η (WithLp.ofLp x) * κ (WithLp.ofLp x) i j
  obtain ⟨T, hT⟩ := domain_flux_multiplier hθ hθβ hβ A M hM hA hAH
  let z (i : Fin d) : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) := ∑ j, ContinuousLinearMap.adjoint (T i j) (D j)
  let v (i : Fin d) := Complex.conjCLE.toContinuousLinearMap.compLp (z i)
  let J (i : Fin d) := besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (v i))
  refine ⟨J, fun i => ⟨v i, (besselPotential_neg_apply_eq_iff θ (J i) _).mpr rfl⟩, ?_⟩
  intro i φ
  let p := φ.toLp 2 volume
  let q := (SchwartzMap.fourierMultiplierCLM ℂ
    (fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (θ / 2))) φ).toLp 2 volume
  have hpq : besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 p) = Lp.toTemperedDistributionCLM ℂ volume 2 q := domain_bessel_schwartz_toLp θ φ
  choose g hg hG using fun j => hT i j p q hpq
  refine ⟨w, D, g, fun j => T i j q, hw, fun j => ⟨hD j, ?_, hG j⟩, ?_⟩
  · filter_upwards [hg j, φ.coeFn_toLp 2 volume] with x hx hφ
    rw [hx, hφ, Complex.real_smul, Finset.sum_eq_single i]
    · simp only [ite_true, A, Complex.ofReal_mul]
      ring
    · intro k _ hki
      simp only [ite_eq_right hki, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  · change besselPotential _ ℂ θ (Lp.toTemperedDistribution (v i)) φ = _
    rw [show v i = Complex.conjCLE.toContinuousLinearMap.compLp (z i) from rfl,
      domain_bessel_conj_lp_eval]
    change ⟪z i, q⟫ = _
    simp only [z, sum_inner, ContinuousLinearMap.adjoint_inner_left]

end SpontaneousStochasticity.Domain
