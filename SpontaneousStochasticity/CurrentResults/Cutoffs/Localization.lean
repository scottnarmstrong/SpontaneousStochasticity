module

public import SpontaneousStochasticity.Interfaces.Domain
public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
public import Homogenization.Sobolev.H1.Definitions
import SpontaneousStochasticity.CurrentResults.Cutoffs.Geometry
import SpontaneousStochasticity.Domain.Close.PotentialBounds
import SpontaneousStochasticity.Domain.CubeSubcritical
import SpontaneousStochasticity.Domain.CutoffDerivative
import SpontaneousStochasticity.Domain.WeakGradientLimit
import SpontaneousStochasticity.Endpoint.FrozenMultiplier

/-! # Uniform Sobolev bounds after multiplication and passage to a strong limit -/

public section

namespace SpontaneousStochasticity.CurrentResults.Cutoffs

open Filter Function Homogenization LineDeriv MeasureTheory Set TemperedDistribution TopologicalSpace
open scoped Distributions SchwartzMap Topology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp ℂ 2 (volume : Measure E)
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "J" => besselPotential E ℂ

private theorem combine_bounds {M R K : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (u : L²) (hu : ‖u‖ ≤ M * R) (V : Fin d → L²)
    (hV : Real.sqrt (∑ i, ‖V i‖ ^ 2) ≤ Real.sqrt (∑ _ : Fin d, (K * M * R + M * R) ^ 2)) :
    ‖u‖ + Real.sqrt (∑ i, ‖V i‖ ^ 2) ≤ (1 + Real.sqrt d * (K + 1)) * M * R := by
  refine (add_le_add hu hV).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  ring

/-- If the values and the restricted gradients have a common bound R in
L² and H⁻ᶿ respectively, the localized limit has H¹⁻ᶿ norm bounded by a
constant times R times the sum of the two cutoff bounds. -/
theorem localization_limit {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Opens (Vec d)} {W : Set (Vec d)},
      IsOpenBoundedConvexDomain W → W ⊆ (G : Set (Vec d)) →
      ∀ ζ : 𝓓(G, ℝ), tsupport (⇑ζ) ⊆ W →
      ∀ A B : ℝ, (∀ x, |ζ x| ≤ A) →
      (∀ x, ‖HilbertVec.ofVec (fun i => fderiv ℝ (⇑ζ) x (basisVec i))‖ ≤ B) →
      ∀ (v : ℕ → ScalarL2 (G : Set (Vec d))) (u : ScalarL2 (G : Set (Vec d))),
        Tendsto v atTop (𝓝 u) → ∀ w : ℕ → H1Function (G : Set (Vec d)),
        (∀ n, (w n).toScalarL2 = v n) → ∀ R : ℝ, (∀ n, ‖v n‖ ≤ R) →
        (∀ n i, HasSobolevNormLE (-θ) (W.indicator (fun x => (w n).grad x i)) R) →
        HasSobolevNormLE (1 - θ) (fun x => ζ x * u x) (C * (A + B) * R) := by
  obtain ⟨K, hK, hmult⟩ :=
    Endpoint.exists_hasSobolevNormLE_multiplier (d := d) hθ hθ' le_rfl
  refine ⟨1 + Real.sqrt d * (K + 1), by positivity, ?_⟩
  intro G W hW hWG ζ hζW A B hA hB v u hv w hw R hR hc
  let M := A + B
  have ha := (abs_nonneg _).trans (hA 0)
  have hb := (norm_nonneg _).trans (hB 0)
  have hM : 0 ≤ M := add_nonneg ha hb
  have hz (x) : ‖ζ x‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact (hA x).trans (le_add_of_nonneg_right hb)
  have hg (x) : ‖HilbertVec.ofVec (fun i => fderiv ℝ (⇑ζ) x (basisVec i))‖ ≤ M :=
    (hB x).trans (le_add_of_nonneg_left ha)
  have hd (i : Fin d) (x) : ‖fderiv ℝ (⇑ζ) x (basisVec i)‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact (HilbertVec.abs_apply_le_norm _ i).trans (hg x)
  obtain ⟨T, hTn, hT⟩ := Domain.domain_cutoff_l2 G.isOpen.measurableSet (⇑ζ)
    ζ.continuous (subset_closure.trans ζ.tsupport_subset) M hM hz
  have hTi (i : Fin d) := Domain.domain_cutoff_l2 G.isOpen.measurableSet
    (fun x => fderiv ℝ (⇑ζ) x (basisVec i))
    ((ζ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    (subset_closure.trans ((tsupport_fderiv_apply_subset ℝ (basisVec i)).trans ζ.tsupport_subset))
    M hM (hd i)
  choose T' hT'n hT' using hTi
  let e (i : Fin d) : E := EuclideanSpace.single (𝕜 := ℝ) i 1
  let Q := K * M * R + M * R
  have hp (n : ℕ) (i : Fin d) :
      ∃ V : L², J (-θ) (lineDerivOp (e i) (ι₂ (T (v n)))) = ι₂ V ∧ ‖V‖ ≤ Q := by
    obtain ⟨g₁, b₁, h₁, hb₁, hn₁⟩ :=
      (hmult (⇑ζ) M hM ζ.continuous hz (cutoff_lipschitz ζ hg) _ R).2 (hc n i)
    let g₂ := T' i (v n)
    have hzero : J 0 (ι₂ g₂) = ι₂ g₂ := by rw [besselPotential_zero, ContinuousLinearMap.id_apply]
    obtain ⟨b₂, hb₂, hn₂⟩ := Domain.domain_lower_bessel_gradient (neg_nonpos.mpr hθ.le) hzero
    let z : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
      ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, Set.subset_univ _⟩
    have hprod := Domain.domain_cutoff_derivative hW hWG z hζW (w n) (v n) (hw n)
      (T (v n)) (hT (v n)) i g₁ g₂ h₁ (hT' i (v n))
    refine ⟨b₁ + b₂, ?_, (norm_add_le _ _).trans (add_le_add hn₁ ?_)⟩
    · change lineDerivOp (e i) (ι₂ (T (v n))) = ι₂ (g₁ + g₂) at hprod
      change J (-θ) (ι₂ g₁) = ι₂ b₁ at hb₁
      change J (-θ) (ι₂ g₂) = ι₂ b₂ at hb₂
      rw [hprod, map_add, map_add, hb₁, hb₂, map_add]
    · exact hn₂.trans (((T' i).le_opNorm _).trans
        (mul_le_mul (hT'n i) (hR n) (norm_nonneg _) hM))
  choose V hV hVn using hp
  have hsum (n : ℕ) : Real.sqrt (∑ i, ‖V n i‖ ^ 2) ≤ Real.sqrt (∑ _ : Fin d, Q ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hVn n i) _)
  obtain ⟨D, hD, hDn⟩ := Domain.domain_gradient_bessel_limit (-θ) e
    (fun n => T (v n)) (T u) ((T.continuous.tendsto u).comp hv) V hV _ hsum
  obtain ⟨U, hU, hUn⟩ := Domain.domain_potential_bessel_le hθ.le (T u) D hD
  have hu : ‖u‖ ≤ R := le_of_tendsto hv.norm (.of_forall hR)
  have hn := (T.le_opNorm u).trans (mul_le_mul hTn hu (norm_nonneg _) hM)
  exact ⟨T u, U, hT u, hU, hUn.trans
    (combine_bounds hM ((norm_nonneg _).trans hu) hK _ hn D hDn)⟩

end SpontaneousStochasticity.CurrentResults.Cutoffs
