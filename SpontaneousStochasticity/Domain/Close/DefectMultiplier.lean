module

public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Domain.Close.FluxLocality
import SpontaneousStochasticity.Endpoint.NegativeMultiplier
import SpontaneousStochasticity.Endpoint.PositiveMultiplier

/-! # The test field in the local energy balance -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Function Homogenization MeasureTheory TemperedDistribution TopologicalSpace
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ}

/-- Multiplication by the transpose of the anchored stream times the
gradient of a smooth cutoff acts continuously on positive Bessel
representatives. The multiplier is chosen before the potential. -/
theorem domain_defect_test_multiplier {gamma θ : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (s : OmegaReg d gamma) (hθ : 0 < θ) (hθg : θ < gamma)
    {G : Opens (Vec d)} (χ : 𝓓(G, ℝ)) :
    let κ := anchoredStream hg s
    ∃ T : Fin d → ((Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) →L[ℂ] (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)), ∀ (u v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)), besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 u) = Lp.toTemperedDistributionCLM ℂ volume 2 v →
      ∀ i, ∃ b : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume),
        (∀ᵐ x ∂volume, b x = ∑ j, Complex.ofReal
          (κ (WithLp.ofLp x) j i * fderiv ℝ (⇑χ) (WithLp.ofLp x) (basisVec j)) * u x) ∧
        besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 b) = Lp.toTemperedDistributionCLM ℂ volume 2 (T i v) := by
  intro κ
  obtain ⟨β, hβθ, hβg⟩ := exists_between hθg
  have hβ : β ≤ 1 := by linarith only [hg.2, hβg]
  let η (j : Fin d) : 𝓓(G, ℝ) :=
    ⟨fun x => fderiv ℝ (⇑χ) x (basisVec j),
      (χ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const,
      χ.hasCompactSupport.fderiv_apply ℝ (basisVec j),
      (tsupport_fderiv_apply_subset ℝ _).trans χ.tsupport_subset⟩
  have hM (j : Fin d) := domain_cutoff_stream_holder_components hg s (hθ.trans hβθ) hβg (η j)
  choose M hM hA hAH using hM
  let c (j i : Fin d) (x : (EuclideanSpace ℝ (Fin d))) := η j (WithLp.ofLp x) * κ (WithLp.ofLp x) j i
  obtain ⟨_, _, hlin⟩ := Endpoint.exists_positive_bessel_multiplier_clm (E := (EuclideanSpace ℝ (Fin d))) hθ hβθ hβ
  obtain ⟨_, _, hprod⟩ := Endpoint.exists_positive_bessel_multiplier (E := (EuclideanSpace ℝ (Fin d))) hθ hβθ hβ
  have ht (j i : Fin d) :=
    hlin (c j i) (M j) (hM j) (fun x => hA j x j i) (fun x y => hAH j x y j i)
  choose S _ hS _ using ht
  let T (i : Fin d) := ∑ j, S j i
  refine ⟨T, fun u v huv i => ?_⟩
  have hb (j : Fin d) := hprod (c j i) (M j) (hM j)
    (fun x => hA j x j i) (fun x y => hAH j x y j i) u v huv
  choose b q hb hq _ using hb
  have hsq (j : Fin d) : S j i v = q j := hS j i u v (b j) (q j) huv (hb j) (hq j)
  refine ⟨∑ j, b j, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hb, Lp.coeFn_fun_finsetSum (s := Finset.univ) (f := b)] with x hx hsum
    rw [hsum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hx j, Complex.real_smul]
    change Complex.ofReal (fderiv ℝ (⇑χ) (WithLp.ofLp x) (basisVec j) * κ (WithLp.ofLp x) j i) *
      u x = _
    rw [mul_comm (fderiv ℝ (⇑χ) _ _) (κ _ _ _)]
  · have hq' (j : Fin d) : besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (b j)) = Lp.toTemperedDistributionCLM ℂ volume 2 (q j) := hq j
    simp only [map_sum, hq', T, sum_apply, hsq]

end SpontaneousStochasticity.Domain
