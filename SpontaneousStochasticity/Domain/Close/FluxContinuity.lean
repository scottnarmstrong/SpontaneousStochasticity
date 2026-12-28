module

public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Domain.Close.BesselTest
import SpontaneousStochasticity.Domain.Close.FluxLocality
import SpontaneousStochasticity.Domain.Close.SkewLimit
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Endpoint.NegativeMultiplier
import SpontaneousStochasticity.Endpoint.PositiveMultiplier

/-! # Continuity of the localized flux on its Sobolev tests -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Function Homogenization Interfaces.Domain LineDeriv MeasureTheory
open Set TemperedDistribution TopologicalSpace
open scoped ComplexInnerProductSpace Distributions ENNReal SchwartzMap Topology

variable {d : ℕ}

/-- A bounded Hölder scalar acts as a continuous linear multiplier on
positive Bessel representatives, with a matching unweighted density. -/
theorem domain_bessel_test_multiplier {θ β : ℝ} (hθ : 0 < θ) (hθβ : θ < β) (hβ : β ≤ 1)
    (b : (EuclideanSpace ℝ (Fin d)) → ℝ) (M : ℝ) (hM : 0 ≤ M) (hB : ∀ x, ‖b x‖ ≤ M)
    (hH : ∀ x y, ‖b y - b x‖ ≤ M * ‖y - x‖ ^ β) :
    ∃ T : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) →L[ℂ] (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), ∀ (u v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)), besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 u) = Lp.toTemperedDistributionCLM ℂ volume 2 v →
      ∃ w : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), (∀ᵐ x ∂volume, w x = b x • u x) ∧ besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 w) = Lp.toTemperedDistributionCLM ℂ volume 2 (T v) := by
  obtain ⟨_, _, hlin⟩ := Endpoint.exists_positive_bessel_multiplier_clm (E := (EuclideanSpace ℝ (Fin d))) hθ hθβ hβ
  obtain ⟨_, _, hprod⟩ := Endpoint.exists_positive_bessel_multiplier (E := (EuclideanSpace ℝ (Fin d))) hθ hθβ hβ
  obtain ⟨T, _, hT, _⟩ := hlin b M hM hB hH
  refine ⟨T, fun u v huv => ?_⟩
  obtain ⟨w, q, hw, hq, _⟩ := hprod b M hM hB hH u v huv
  exact ⟨w, hw, (hT u v w q huv hw hq).symm ▸ hq⟩

/-- On compact tests in the region where the localized flux cutoff is one,
convergence of the positive Sobolev representatives implies convergence
of flux pairings. Their limit uses the same transposed stream product. -/
theorem domain_localized_flux_pairings_tendsto {gamma θ : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
    (hθ : 0 < θ) (hθg : θ < gamma) {G : Opens (Vec d)}
    (η ζ : 𝓓(G, ℝ)) (hηζ : tsupport (⇑η) ⊆ interior {x | ζ x = 1})
    (u : Vec d → ℝ) (J : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (hJ : isLocalizedDomainFlux θ (anchoredStream hg s) u η J)
    (w : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (D : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hw : ∀ᵐ x ∂volume, w x = Complex.ofReal (ζ (WithLp.ofLp x) * u (WithLp.ofLp x)))
    (hD : ∀ j, besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) j 1) (Lp.toTemperedDistributionCLM ℂ volume 2 w)) = Lp.toTemperedDistributionCLM ℂ volume 2 (D j))
    (φ : ℕ → Fin d → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (p q : ℕ → Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hpφ : ∀ n i, (p n i : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] φ n i)
    (hp : ∀ n i, besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (p n i)) = Lp.toTemperedDistributionCLM ℂ volume 2 (q n i))
    (p₀ q₀ : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (hlim : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (q₀ i)))
    (hp₀ : ∀ i, besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (p₀ i)) = Lp.toTemperedDistributionCLM ℂ volume 2 (q₀ i))
    (ψ : (EuclideanSpace ℝ (Fin d)) → Fin d → ℂ) (hψ : ∀ i, ∀ᵐ x ∂volume, p₀ i x = ψ x i)
    (hψη : ∀ x i, ψ x i ≠ 0 → η (WithLp.ofLp x) = 1) :
    ∃ a : ℂ, hasDomainFluxPairing θ (anchoredStream hg s) u (⇑ζ) ψ a ∧
      Tendsto (fun n => ∑ i, J i (φ n i)) atTop (𝓝 a) := by
  let κ := anchoredStream hg s
  obtain ⟨β, hβθ, hβg⟩ := exists_between hθg
  have hβ : β ≤ 1 := by linarith only [hg.2, hβg]
  obtain ⟨M, hM, hA, hAH⟩ := domain_cutoff_stream_holder_components hg s (hθ.trans hβθ) hβg η
  let A (i j : Fin d) (x : (EuclideanSpace ℝ (Fin d))) := η (WithLp.ofLp x) * κ (WithLp.ofLp x) i j
  have hT (i j : Fin d) := domain_bessel_test_multiplier hθ hβθ hβ (A i j) M hM
    (fun x => hA x i j) (fun x y => hAH x y i j)
  choose T hT using hT
  let a := ∑ i, ∑ j, ⟪D j, T i j (q₀ i)⟫
  choose b₀ hb₀ hB₀ using fun i j => hT i j (p₀ i) (q₀ i) (hp₀ i)
  refine ⟨a, ?_, ?_⟩
  · let b (j : Fin d) := ∑ i, b₀ i j
    let V (j : Fin d) := ∑ i, T i j (q₀ i)
    refine ⟨w, D, b, V, hw, fun j => ⟨hD j, ?_, ?_⟩, ?_⟩
    · have h := ae_all_iff.mpr (fun i => (hb₀ i j).and (hψ i))
      filter_upwards [h, Lp.coeFn_fun_finsetSum (s := Finset.univ) (f := fun i => b₀ i j)]
        with x hx hsum
      rw [show b j x = _ from hsum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hx i).1, (hx i).2, Complex.real_smul]
      by_cases h : ψ x i = 0
      · simp only [h, mul_zero]
      · simp only [A, hψη x i h, one_mul, κ]
    · change besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (b j)) = Lp.toTemperedDistributionCLM ℂ volume 2 (V j)
      simp only [b, V, map_sum, hB₀]
    · simp only [a, V, inner_sum]
      exact Finset.sum_comm
  · have H : Tendsto (fun n => ∑ i, ∑ j, ⟪D j, T i j (q n i)⟫) atTop (𝓝 a) :=
      tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
        tendsto_const_nhds.inner (((T i j).continuous.tendsto _).comp (hlim i))))
    apply H.congr
    intro n
    apply Finset.sum_congr rfl
    intro i _
    choose b hb hB using fun j => hT i j (p n i) (q n i) (hp n i)
    have hpair : hasDomainFluxPairing θ κ u (⇑ζ)
        (fun x j => if j = i then Complex.ofReal (η (WithLp.ofLp x)) * φ n i x else 0)
          (∑ j, ⟪D j, T i j (q n i)⟫) := by
      refine ⟨w, D, b, fun j => T i j (q n i), hw, fun j => ⟨hD j, ?_, hB j⟩, rfl⟩
      filter_upwards [hb j, hpφ n i] with x hx hpx
      rw [hx, hpx, Complex.real_smul, Finset.sum_eq_single i]
      · simp only [ite_true, A, Complex.ofReal_mul]
        ring
      · intro k _ hki
        simp only [ite_eq_right hki, mul_zero]
      · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
    exact domain_flux_pairing_value_eq hpair (hJ.2 ζ hηζ i (φ n i))

end SpontaneousStochasticity.Domain
