module

public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.UniformRates.Continuity.Bound
import SpontaneousStochasticity.UniformRates.Continuity.Intervals
import SpontaneousStochasticity.UniformRates.Continuity.Loads
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Uniform Hölder estimate for the zero-discount equation -/

public section

namespace SpontaneousStochasticity.UniformRates.Continuity

open Homogenization MeasureTheory Resolvent Set Pairing Filter Topology
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal Matrix.Norms.Elementwise

private theorem chooseExponent {θ : ℝ} (hθ : θ < 1) :
    ∃ α ∈ Ioo (0 : ℝ) 1, max θ (1 / 8) < (1 / 8 : ℝ) ^ α := by
  have ht : Tendsto (fun α : ℝ => (1 / 8 : ℝ) ^ α) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuousAt_const_rpow (b := 0) (by norm_num : (1 / 8 : ℝ) ≠ 0)
      ).continuousWithinAt (s := Ioi 0) |>.tendsto
  have hi : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  exact (hi.and
    (ht.eventually (eventually_gt_nhds (max_lt hθ (by norm_num))))).exists

/-- Lemma 3.6 at zero discount, with the exponent and constant chosen
before the center, viscosity, coefficients and loads. -/
theorem holderEstimate (osc : oscillationStmt) {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∀ (ν₀ B L : ℝ), 0 < ν₀ → 0 < L →
      ∃ α C : ℝ, α ∈ Ioo (0 : ℝ) 1 ∧ 0 < C ∧
      ∀ (z : Vec d) (ν : ℝ), ν₀ ≤ ν →
        let Q := openCube z L
        let μ := volume.restrict Q
        ∀ k : CoeffField d, MemLp k ∞ μ →
          (∀ᵐ x ∂μ, matTranspose (k x) = -k x) →
          (∃ c : Mat d, matTranspose c = -c ∧ ∀ᵐ x ∂μ, ‖k x - c‖ ≤ B) →
        ∀ (f : ScalarL2 Q) (G : HilbertVectorL2 Q), MemLp f ∞ μ → MemLp G ∞ μ →
        ∀ u : ZeroTraceSobolev Q, solvesDirichlet ν k f G u →
          ∃ v : C(closure Q, ℝ), (∀ x : closure Q, x.1 ∉ Q → v x = 0) ∧
            toL2 u =ᵐ[μ] pairingClosedMapExtension v ∧
            (⨆ x : closure Q, ENNReal.ofReal |v x|) +
              pairingHolderSeminormOn (closure Q) α (pairingClosedMapExtension v) ≤
                ENNReal.ofReal C * (eLpNorm f ∞ μ + eLpNorm G ∞ μ) := by
  intro ν₀ B L hν₀ hL
  obtain ⟨D, hD, hinit⟩ := initialBound hd hL
  obtain ⟨θ, C, hθ, hC, hstep⟩ := osc d hd (ν₀⁻¹ * |B|) (by positivity)
  obtain ⟨α, hα, hq⟩ := chooseExponent hθ.2
  let q := (1 / 8 : ℝ) ^ α
  have hgap : 0 < q - θ := sub_pos.mpr ((le_max_left _ _).trans_lt hq)
  let K := 2 * D + C * L / (q - θ)
  have hK : 2 * D ≤ K := le_add_of_nonneg_right (by positivity)
  have hK' : 0 < K := by unfold K; positivity
  have hKC : C * L ≤ (q - θ) * K := by
    unfold K
    rw [mul_add, mul_div_cancel₀ _ hgap.ne']
    exact le_add_of_nonneg_left (by positivity)
  let T := ν₀⁻¹ * ((d + 1 : ℝ) * L + 1)
  have hT : 0 < T := by unfold T; positivity
  refine ⟨α, (D + K * (32 / L) ^ α) * T, hα, by positivity, ?_⟩
  rintro z ν hν Q μ k hk hs ⟨c, hc, hb⟩ f G hf hG u hu
  obtain ⟨k', G', hk', hs', hG', hu'⟩ := normalize hL hν₀ hν k hk hs hc hb f G hf hG u hu
  let A := T * (lpNorm f ∞ μ + lpNorm G ∞ μ)
  have hA : 0 ≤ A := mul_nonneg hT.le (add_nonneg lpNorm_nonneg lpNorm_nonneg)
  have hw := hinit z k' hk' (hs'.mono fun _ h => h.1) G' A hA hG' u hu'
  have step := hstep z L hL k' hk' hs' G' A hA hG' u hu'
  have hi := geometricIntervals hL hθ.1 hC hD hA
    ((le_max_right θ _).trans hq.le) hK hKC hw step
  obtain ⟨v, hz, he, hv⟩ := representative hL hα.1 hA hD hK hw
    (fun _ hy => indicator_of_notMem hy _) hi
  refine ⟨v, hz, ?_, hv.trans_eq ?_⟩
  · filter_upwards [ae_restrict_mem (killed_openCube_domain z L).isOpen.measurableSet,
      he] with y hy hy'
    exact (indicator_of_mem hy (fun x => toL2 u x)).symm.trans hy'
  · unfold A
    rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add lpNorm_nonneg lpNorm_nonneg, ofReal_lpNorm hf, ofReal_lpNorm hG]

end SpontaneousStochasticity.UniformRates.Continuity
