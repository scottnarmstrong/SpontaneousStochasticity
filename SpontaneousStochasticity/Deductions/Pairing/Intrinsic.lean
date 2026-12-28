module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
public import SpontaneousStochasticity.Deductions.Pairing.Orders
import SpontaneousStochasticity.Endpoint.PositiveMultiplier
import SpontaneousStochasticity.Endpoint.NegativeMultiplier
import SpontaneousStochasticity.Domain.Close.PotentialBounds
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Domain.CutoffBounds
import SpontaneousStochasticity.Yaglom.Current.Pairing

/-! # The intrinsic local dissipation of Lemma 10.9 -/

public section

namespace SpontaneousStochasticity.Deductions.Pairing

open CurrentResults Domain Homogenization Interfaces.Domain MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology
open Set TemperedDistribution LineDeriv Filter
open scoped SchwartzMap ComplexInnerProductSpace
variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}

/-- The transpose stream multiplied by the window gradient acts on positive orders. -/
private theorem windowMultiplier (hstream : StreamBounds) {gamma θ : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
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
  have hM (j : Fin d) := holder hstream hg s (hθ.trans hβθ) hβg (η j)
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

/-- The cutoff estimate implies localized Sobolev membership for each graph element. -/
theorem localizedBound {L : Vec d → PathLaw d} (h : CutoffBounds γ L)
    (hG : isScalarGeneratorDomainSet G)
    (u v : ScalarL2 (G : Set (Vec d))) (hu : HasPathGeneratorValue L G u v)
    (r : ℝ) (hr : r < 1 - γ / 2) (ζ : 𝓓(G, ℝ)) :
    ∃ C, HasSobolevNormLE r (fun x => ζ x * u x) C := by
  obtain ⟨C, _, hc⟩ := h r hr 1 one_pos
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  obtain ⟨R, hR⟩ := (ζ.hasCompactSupport.image e.continuous).isBounded.subset_ball 0
  obtain ⟨A, hA⟩ := ζ.hasCompactSupport.exists_bound_of_continuous ζ.continuous
  let b := fun x i => fderiv ℝ (⇑ζ) x (basisVec i)
  have hc' : Continuous b := continuous_pi fun i =>
    (ζ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hb : HasCompactSupport (e ∘ b) := by
    refine ζ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) ?_
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra ht
    apply hx
    simp [b, fderiv_of_notMem_tsupport ℝ ht]
    rfl
  obtain ⟨B, hB⟩ := hb.exists_bound_of_continuous (e.continuous.comp hc')
  refine ⟨_, hc G hG u v hu (max 1 R) (le_max_left _ _) ζ ?_ A B hA hB⟩
  intro x hx
  have hh := hR (mem_image_of_mem e hx)
  rw [Metric.mem_ball, dist_zero_right] at hh
  exact hh.trans_le (le_max_right _ _)

/-- Lemma 10.9(iii). Testing the current against the potential times the window
gradient determines a unique local dissipation. -/
theorem intrinsic (hstream : StreamBounds) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (s : OmegaReg d γ) (u v : ScalarL2 (G : Set (Vec d)))
    (hsob : ∀ r : ℝ, r < 1 - γ / 2 → ∀ ζ : 𝓓(G, ℝ),
      ∃ C, HasSobolevNormLE r (fun x => ζ x * u x) C)
    (χ : 𝓓(G, ℝ)) :
    ∃! D : ℝ, IsLocalDissipation γ (anchoredStream hg s) u v χ D := by
  let κ := anchoredStream hg s
  let θ := 3 * γ / 4
  have hθ₁ : γ / 2 < θ := by dsimp [θ]; linarith [hg.1]
  have hθ₂ : θ < γ := by dsimp [θ]; linarith [hg.1]
  have hθ := (half_pos hg.1).trans hθ₁
  obtain ⟨ζ, hχζ⟩ := domain_exists_supported_cutoff G χ.hasCompactSupport χ.tsupport_subset
  obtain ⟨_, U₀, V₀, hU₀, hV₀, _⟩ := gradientBound u hsob θ hθ₁ ζ
  obtain ⟨_, U, P, hU, hP, _⟩ := hsob θ (by linarith [hg.2]) ζ
  have he : U = U₀ := Lp.ext (Filter.EventuallyEq.trans hU (Filter.EventuallyEq.symm hU₀))
  subst U
  obtain ⟨T, hT⟩ := windowMultiplier hstream hg s hθ hθ₂ χ
  choose b₀ hb₀ hB₀ using fun i => hT U₀ P hP i
  let ψ (v : Vec d → ℝ) (x : Vec d) (i : Fin d) := v x * fderiv ℝ (⇑χ) x (basisVec i)
  have hb_repr (p : Vec d → ℝ) (y z : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (i : Fin d)
      (hy : ∀ᵐ x ∂volume, y x = Complex.ofReal (ζ (WithLp.ofLp x) * p (WithLp.ofLp x)))
      (hz : ∀ᵐ x ∂volume, z x = ∑ j, Complex.ofReal
        (κ (WithLp.ofLp x) j i * fderiv ℝ (⇑χ) (WithLp.ofLp x) (basisVec j)) * y x) :
      ∀ᵐ x ∂volume, z x =
        ∑ j, Complex.ofReal (κ (WithLp.ofLp x) j i) * Complex.ofReal (ψ p (WithLp.ofLp x) j) := by
    filter_upwards [hy, hz] with x hx hx'
    rw [hx', hx]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : WithLp.ofLp x ∈ tsupport (⇑χ)
    · have hζ : ζ (WithLp.ofLp x) = 1 := interior_subset (s := {x | ζ x = 1}) (hχζ h)
      simp only [hζ, one_mul, ψ, Complex.ofReal_mul]
      ring
    · simp only [ψ, fderiv_of_notMem_tsupport ℝ h, zero_apply, mul_zero, Complex.ofReal_zero, zero_mul]
  let a := ∑ i, ⟪V₀ i, T i P⟫
  have hpair : hasDomainFluxPairing θ κ (⇑u) (⇑ζ)
      (fun x i => Complex.ofReal (ψ (⇑u) (WithLp.ofLp x) i)) a :=
    ⟨U₀, V₀, b₀, fun i => T i P, hU₀,
      fun i => ⟨hV₀ i, hb_repr (⇑u) U₀ (b₀ i) i hU₀ (hb₀ i), hB₀ i⟩, rfl⟩
  have source : IntegrableOn (fun x => χ x * u x * v x) (G : Set (Vec d)) := by
    obtain ⟨B, hB⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.continuous
    simpa only [IntegrableOn, mul_assoc, Pi.mul_apply] using
      ((Lp.memLp u).integrable_mul (Lp.memLp v)).bdd_mul
        χ.continuous.aestronglyMeasurable (.of_forall hB)
  have hsupp (x : Vec d) (hx : x ∉ tsupport (⇑χ)) : windowGrad χ (⇑u) x = 0 := by
    funext i
    change u x * fderiv ℝ (⇑χ) x (basisVec i) = 0
    rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply, mul_zero]
  let D := -(∫ x in (G : Set (Vec d)), χ x * u x * v x) - a.re
  have hD : IsLocalDissipation γ κ u v χ D :=
    ⟨source, a.re, ⟨θ, ζ, hθ₁, hθ₂, hχζ, hsupp, a, hpair, rfl⟩, rfl⟩
  have hcur : IsCurrentPair γ κ u (tsupport (⇑χ)) (windowGrad χ (⇑u)) a.re :=
    ⟨θ, ζ, hθ₁, hθ₂, hχζ, hsupp, a, hpair, rfl⟩
  refine ⟨D, hD, ?_⟩
  rintro D' ⟨_, b, hb, rfl⟩
  rw [isCurrentPair_unique_proof γ κ u _ χ.hasCompactSupport _ b a.re hb hcur]

end SpontaneousStochasticity.Deductions.Pairing
