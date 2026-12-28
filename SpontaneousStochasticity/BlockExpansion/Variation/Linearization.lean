module

public import SpontaneousStochasticity.BlockExpansion.Variation.Data

/-! # Moment estimates for the linearization of the projected difference -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.Variation

open MeasureTheory Homogenization Grad Pairing Interfaces.Common Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

open Compare

variable {β W L B U S C K : ℝ} {ζ : Vec d → ℝ} {b : Expansion hP}

theorem q_bound (h : Data b β ζ W L B U S) (hc : 0 ≤ C) (hp : ProjectionEstimate d 64 C) :
    Moment P 64 (C * shellCost S * width b) (⇑b.q) := by
  rw [mul_assoc]
  apply signed_moment
  refine projected hP hc hp (forcing b) h.value ?_
  filter_upwards [forcing_eq b] with ω he
  rw [he]
  have hv := H_mul b ω b.e
  have hn : ‖HilbertVec.ofVec b.e‖ = 1 := b.unit
  rwa [← ofReal_norm (HilbertVec.ofVec b.e), hn, ENNReal.ofReal_one, mul_one] at hv

theorem q_difference (h : Data b β ζ W L B U S) (hc : 0 ≤ C)
    (hp : ProjectionEstimate d 24 C) {x : Vec d} (hx : x ∈ b.Q 4) :
    Moment P 24 (C * (shiftCost d * shellCost S) * Real.sqrt γ)
      (fun ω => shellRealization b.q ω x - b.q ω) := by
  unfold Moment
  rw [eLpNorm_congr_ae (q_diff_eq b x), mul_assoc, mul_assoc (shiftCost d)]
  apply signed_moment
  refine projected hP hc hp _
    ((h.deriv.lower (by norm_num : (24 : ℝ) ≤ 64)).scale
      (show 0 ≤ shiftCost d by unfold shiftCost; positivity)) ?_
  filter_upwards [shift_forcing b x, forcing_eq b, h.deriv.finite (by norm_num),
    Lp.coeFn_sub (comparisonPullback hP x (forcing b)) (forcing b)] with ω hx' h0 ht he
  rw [he, Pi.sub_apply, hx', h0]
  have hv := H_difference b ω hx ht
  rw [sub_matVecMul, show ∀ v w : Vec d, HilbertVec.ofVec (v-w) =
    HilbertVec.ofVec v - HilbertVec.ofVec w from (HilbertVec.ofVecL d).map_sub] at hv
  exact hv

noncomputable abbrev fluxCost (d : ℕ) (L W : ℝ) :=
  L * (defectCost L * (volumeCost d * W)) + L * ((1 + defectCost L * defectCost L) * W)

theorem flux_bound (h : Data b β ζ W L B U S) (hL : 0 < L) (hW : 0 < W) :
    ∃ X, Bound P 12 (fluxCost d L W * Real.sqrt γ) X ∧
      ∀ᵐ ω ∂P.toMeasure, ‖b.J ζ b.dw ω‖ₑ ≤ X ω := by
  obtain ⟨M, D, hd, _, hD, he⟩ := h.estimates
  have hd' := enormBound (by unfold defectCost; positivity) hD
  have hD₀ := hd'.raise (show defectCost L * Real.sqrt γ ≤ defectCost L from
    mul_le_of_le_one_right (by unfold defectCost; positivity) (Real.sqrt_le_one.mpr h.small))
  have hs := h.size.raise (mul_le_of_le_one_right hW.le (width_le b h.positive h.small))
  have ht := (hd'.mul (hs.scale (volumeCost_pos d).le)
    (by norm_num [Real.holderTriple_iff] : (48 : ℝ).HolderTriple 16 12)).scale hL.le
  have h₂ := (Bound.const (P := P) (by norm_num : (0 : ℝ) < 24) zero_le_one).add
    (hD₀.mul hD₀ (by norm_num [Real.holderTriple_iff] : (48 : ℝ).HolderTriple 48 24))
    (by norm_num)
  have hl := (h₂.mul h.load (by norm_num [Real.holderTriple_iff] :
    (24 : ℝ).HolderTriple 24 12)).scale hL.le
  have ha := ht.add hl (by norm_num)
  refine ⟨_, ha.raise (le_of_eq (by unfold fluxCost; ring)), ?_⟩
  filter_upwards [he, h.equation, continuous_load b, h.load.finite (by norm_num)] with ω he hw hc hf
  rw [Real.enorm_eq_ofReal (hd ω).2, ENNReal.ofReal_one]
  exact flux_le b hL.le (hd ω).2 h.beta hc hf hw he

theorem product_bound (h : Data b β ζ W L B U S) (hζ : IsKernel ζ)
    (hW : 0 < W) (hU : 0 < U) (hS : 0 < S) :
    ∃ X, Bound P 12 (shellCost S * (W+U) * Real.sqrt γ) X ∧
      ∀ᵐ ω ∂P.toMeasure, ‖HilbertVec.ofVec
          (matVecMul (b.H ω 0) (smooth ζ b.m (b.dv ω) 0).toVec) -
        HilbertVec.ofVec (matVecMul (b.H ω 0) b.e)‖ₑ ≤ X ω := by
  have hw := enormBound (by unfold width; positivity) h.smooth_w
  have hu := (enormBound (by positivity) h.smooth_u).raise
    (mul_le_mul_of_nonneg_left (sqrt_le_width b h.positive) hU.le)
  have ht := (h.value.lower (by norm_num : (24 : ℝ) ≤ 64)).mul
    (hw.add hu (by norm_num)) (by norm_num [Real.holderTriple_iff] :
      (24 : ℝ).HolderTriple 24 12)
  have hc : shellCost S * width b * (W * width b + U * width b) ≤
      shellCost S * (W+U) * Real.sqrt γ := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (width_sq b h.positive)
      (show 0 ≤ shellCost S * (W+U) by unfold shellCost; positivity))
    ring
  refine ⟨_, ht.raise hc, ?_⟩
  filter_upwards [smooth_dw b hζ] with ω he
  let v := smooth ζ b.m (b.dv ω) 0
  have hj := H_mul b ω (v.toVec - b.e)
  have hsub (x y : Vec d) : HilbertVec.ofVec (x-y) = HilbertVec.ofVec x - HilbertVec.ofVec y :=
    (HilbertVec.ofVecL d).map_sub _ _
  rw [show matVecMul (b.H ω 0) (v.toVec - b.e) = matVecMul (b.H ω 0) v.toVec -
    matVecMul (b.H ω 0) b.e from Matrix.mulVec_sub _ _ _, hsub, hsub, HilbertVec.ofVec_toVec] at hj
  refine hj.trans (mul_le_mul_right ?_ _)
  rw [show v - HilbertVec.ofVec b.e = _ from he]
  exact enorm_add_le _ _

noncomputable abbrev errorCost (d : ℕ) (W L B U S K : ℝ) :=
  fluxCost d L W + (K * (shellCost S * B) + shellCost S * (W + U))

theorem input_bound (h : Data b β ζ W L B U S) (hζ : IsKernel ζ)
    (hW : 0 < W) (hL : 0 < L) (hU : 0 < U) (hS : 0 < S) (hK : 0 < K)
    (hk : ∀ ω, Solves (coeff b.ν (b.m+b.h) b.adj ω) (b.Q 5) (b.v ω) (b.dv ω) 0 →
      initial b β b.v b.dv ω < ∞ →
      ‖b.newFlux ζ b.dv ω - HilbertVec.ofVec
          (matVecMul (b.H ω 0) (smooth ζ b.m (b.dv ω) 0).toVec)‖ₑ ≤
        ENNReal.ofReal K * (gauge b ω * initial b β b.v b.dv ω)) :
    ∃ X, Bound P 12 (errorCost d W L B U S K * Real.sqrt γ) X ∧
      ∀ᵐ ω ∂P.toMeasure, ‖b.J ζ b.dw ω + orientation b.adj •
        (b.newFlux ζ b.dv ω - HilbertVec.ofVec (matVecMul (b.H ω 0) b.e))‖ₑ ≤ X ω := by
  obtain ⟨X, hx, hx'⟩ := flux_bound h hL hW
  obtain ⟨Y, hy, hy'⟩ := product_bound h hζ hW hU hS
  have hz := ((h.deriv.lower (by norm_num : (24 : ℝ) ≤ 64)).mul
    (h.top.lower (by norm_num : (24 : ℝ) ≤ 32))
    (by norm_num [Real.holderTriple_iff] : (24 : ℝ).HolderTriple 24 12)).scale hK.le
  have ht := hx.add (hz.add hy (by norm_num)) (by norm_num)
  refine ⟨_, ht.raise (le_of_eq (by unfold errorCost; ring)), ?_⟩
  filter_upwards [hx', hy', pinned_solves b.top (b.m+5), h.top.finite (by norm_num)]
    with ω h₁ h₂ hv hf
  refine (enorm_add_le _ _).trans (add_le_add h₁ ?_)
  rw [← ofReal_norm, norm_smul, sign_norm, one_mul, ofReal_norm]
  refine le_trans ?_ (add_le_add (hk ω hv hf) h₂)
  simp only [← edist_eq_enorm_sub]
  exact edist_triangle _ _ _

/-- Subtract the signed projected forcing, apply the order twelve operator
bound, and transport the resulting estimate to every spatial point. -/
theorem error_moment (h : Data b β ζ W L B U S) (hc : 0 ≤ C) (hp : ProjectionEstimate d 12 C)
    {A : ℝ} (ha : ∃ X, Bound P 12 A X ∧
      ∀ᵐ ω ∂P.toMeasure, ‖b.J ζ b.dw ω + orientation b.adj •
        (b.newFlux ζ b.dv ω - HilbertVec.ofVec (matVecMul (b.H ω 0) b.e))‖ₑ ≤ X ω)
    (x : Vec d) :
    Moment P 12 (C * A) (fun ω => smooth ζ b.m (b.dw ω) x - shellRealization b.q ω x) := by
  obtain ⟨X, hx, hl⟩ := ha
  obtain ⟨F, hf, he⟩ := h.identity
  let G := F - orientation b.adj • forcing b
  have hg : Moment P 12 (C * A) (⇑(comparisonProjection P G)) := by
    refine projected hP hc hp G hx ?_
    filter_upwards [hl, hf, forcing_eq b, Lp.coeFn_sub F (orientation b.adj • forcing b),
      Lp.coeFn_smul (orientation b.adj) (forcing b)] with ω hi hF hq hs ht
    dsimp only [G]
    rw [hs, Pi.sub_apply, ht, Pi.smul_apply, hq, hF, add_sub_assoc, ← smul_sub]
    exact hi
  let f := fun ω => smooth ζ b.m (b.dw ω) 0 - b.q ω
  have hf' : Moment P 12 (C*A) f := by
    unfold Moment
    rw [eLpNorm_congr_ae (error_eq b F he), eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg]
    exact hg
  have ht : (fun ω => smooth ζ b.m (b.dw ω) x - shellRealization b.q ω x) =
      f ∘ ShellField.translateSequence x := funext fun ω => error_translation b ω x
  rw [ht]
  exact (eLpNorm_comp_measurePreserving (mem hf').aestronglyMeasurable
    (Shell.measurePreserving_translate hP x)).trans_le hf'

end SpontaneousStochasticity.BlockExpansion.Variation
